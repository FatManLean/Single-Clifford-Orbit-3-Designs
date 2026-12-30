// SPDX-License-Identifier: Apache-2.0
// Two independent channels. Value in fixed point, marked derivative via radial FFT.
#include <cmath>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
#include <cassert>
#include <array>
#include <cfenv>
using namespace std;
using I=int64_t; using W=__int128;
struct Pair{I r,i;};
struct Z{double r,i;};
Z operator+(Z a,Z b){return {a.r+b.r,a.i+b.i};}
Z operator-(Z a,Z b){return {a.r-b.r,a.i-b.i};}
Z operator*(Z a,Z b){return {a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r};}
Z bar(Z a){return {a.r,-a.i};}
constexpr I D=I(1)<<60; constexpr int N=16384;
Z rot[N],kernel[N];int rev[N];
Z unit(Pair x){return {double(x.r)*0x1p-60,double(x.i)*0x1p-60};}
void fft(Z* a){
    for(int k=1;k<N;k*=2)
        for(int l=0;l<N;l+=2*k){
            Z* b=a+l;
            #pragma omp simd
            for(int j=0;j<k;j++){
                Z t=rot[k+j]*b[k+j],s=b[j];b[j]=s+t;b[k+j]=s-t;
            }
        }
}
void convolve(Z* a){
    fft(a);
    for(int j=0;j<N;j++)a[j]=a[j]*kernel[j];
    for(int k=N/2;k;k/=2)
        for(int l=0;l<N;l+=2*k){
            Z* b=a+l;
            #pragma omp simd
            for(int j=0;j<k;j++){
                Z s=b[j],t=b[k+j];b[j]=s+t;b[k+j]=bar(rot[k+j])*(s-t);
            }
        }
}
I cut(W x,int k=60){return I((x+(W(1)<<(k-1)))>>k);}
int main(){
    assert(fegetround()==FE_TONEAREST);
    ios::sync_with_stdio(false);
    int p,h,n;cin>>p>>h>>n;
    assert(7<=p && p<=5550 && n==(p+5)/6);
    vector<int> id(p),a(h),weight(h),inv(p);
    for(int i=0;i<p;i++){
        cin>>id[i];assert(id[i]>=0&&id[i]<h);a[id[i]]=i;++weight[id[i]];
        if(i){int v=1;while(v<p&&i*v%p!=1)v++;assert(v<p);inv[i]=v;}
    }
    vector<array<int,6>> ratios(n);
    for(auto& r:ratios){
        int s;cin>>s;int t=p-1-s;
        r={s,t,inv[s],t*inv[s]%p,inv[t],s*inv[t]%p};
    }
    vector<Pair> ep(p),rad(N),z(h);
    for(auto ptr:{&ep,&rad,&z})for(auto &v:*ptr)cin>>v.r>>v.i;
    assert(cin);
    vector<Z> chirp(p),state(p);
    for(int i=0;i<p;i++){
        chirp[i]=unit(ep[(i*i%p)*inv[2]%p]);state[i]=unit(z[id[i]]);
    }
    for(int k=1;k<N;k*=2)for(int j=0;j<k;j++)rot[k+j]=unit(rad[j*(N/(2*k))]);
    for(int i=0;i<N;i++)rev[i]=rev[i/2]/2+(i%2)*(N/2);
    for(int i=1-p;i<p;i++)kernel[rev[(N+i)%N]]=bar(chirp[abs(i)]);
    fft(kernel);
    for(auto& e:kernel){e.r/=N;e.i/=N;}
    vector<int> perm(p*p);
    for(int i=0;i<p;i++)for(int j=0;j<p;j++)perm[i*p+j]=i*j%p;
    vector<I> f(p*p);
    #pragma omp parallel for schedule(dynamic)
    for(int l=0;l<h;l++){
        int shift=a[l],d=shift*inv[2]%p;
        vector<Pair> b(p/2+1);
        for(int j=0;j<=p/2;j++){
            auto u=z[id[(j+p-d)%p]],v=z[id[(j+d)%p]];
            b[j]={cut(W(u.r)*v.r+W(u.i)*v.i),cut(W(u.i)*v.r-W(u.r)*v.i)};
        }
        for(int k=0;k<p;k++){
            W s=0;
            for(int j=1;j<=p/2;j++){
                auto t=ep[perm[k*p+j]];
                s+=W(b[j].r)*t.r-W(b[j].i)*t.i;
            }
            f[shift*p+k]=b[0].r+cut(s,59);
        }
    }
    for(int i=1;i<p;i++){
        int t=a[id[i]];
        if(t==i)continue;
        int b=i*inv[t]%p;
        for(int j=0;j<p;j++)f[i*p+j]=f[t*p+perm[b*p+j]];
    }
    for(auto x:f)assert(abs(x)<D+D/100);
    vector<vector<I>> out(n,vector<I>(1+2*h));
    #pragma omp parallel for schedule(dynamic)
    for(int r=0;r<n;r++){
        vector<Z> grad(h);W val=0;
        alignas(64) Z v[N];
        for(int l=0;l<h;l++){
            int t=a[l],m=weight[l];
            const I* F[6];const int* B[6];
            for(int j=0;j<6;j++){
                int k=ratios[r][j];F[j]=f.data()+perm[k*p+t]*p;B[j]=perm.data()+k*p;
            }
            fill(v,v+N,Z{0,0});
            for(int j=0;j<p;j++){
                W x=0;
                for(int k=0;k<6;k+=2)x+=W(F[k][B[k][j]])*F[k+1][B[k+1][j]];
                I w=cut(x);
                val+=m*W(cut(W(w)*f[t*p+j]));
                double y=double(w)*0x1p-60;
                v[rev[j]]={y*chirp[j].r,y*chirp[j].i};
            }
            convolve(v);
            int d=t*inv[2]%p;
            for(int i=0;i<p;i++){
                int k=i+d;if(k>=p)k-=p;
                Z y=bar(v[rev[k]]*chirp[k])*state[(i+t)%p];
                grad[id[i]]=grad[id[i]]+Z{2*m*y.r,2*m*y.i};
            }
        }
        out[r][0]=cut(val,5);
        for(int i=0;i<h;i++){
            for(int b=0;b<2;b++){
                double y=b?grad[i].i:grad[i].r;
                assert(isfinite(y)&&abs(y)<512);
                out[r][1+i+b*h]=llround(y*0x1p40);
            }
        }
        if(r%100==0){
            #pragma omp critical
            cerr<<"completed row "<<r<<endl;
        }
    }
    for(auto& row:out)cout.write(reinterpret_cast<char*>(row.data()),row.size()*sizeof(I));
}
