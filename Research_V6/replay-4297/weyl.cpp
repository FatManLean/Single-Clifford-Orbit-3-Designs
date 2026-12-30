// Integer evaluation of the Weyl sums and their first derivatives.
// C++20 signed shifts round down. Use through replay.py.
// Sizes and all error bounds are discussed in the companion paper.
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std;
using I=int64_t;
using W=__int128_t;
struct C{I r,i;};
struct CW{W r,i;};
constexpr I S=I(1)<<60;
int N=16,lg=4;
static inline void check(bool ok){if(!ok) abort();}
template<int b> inline I rnd(W v){return I((v+(W(1)<<(b-1)))>>b);}
inline C mul(C a,C b,int bits){
    W t=W(1)<<(bits-1);
    return {I((W(a.r)*b.r-W(a.i)*b.i+t)>>bits),I((W(a.r)*b.i+W(a.i)*b.r+t)>>bits)};
}
inline C conjz(C a){return {a.r,-a.i};}
int p,h;
vector<C> ep,rn;
C chirp[4298],kernel[16384];
int rev[16384];
C tw[16384];
void setup(){
    for(int i=0;i<N;i++) rev[i]=(rev[i/2]>>1)|((i&1)<<(lg-1));
    for(int m=1;m<N;m*=2) for(int j=0;j<m;j++)tw[m+j]=rn[(N/(2*m))*j];
    for(int i=0;i<p;i++)chirp[i]=ep[((i*i%p)*((p+1)/2))%p];
    // Zero-padded kernel at lags -(p-1),...,p-1. Positive transform.
    for(int k=0;k<N;k++){
        W rr=0,ii=0;
        for(int l=1-p;l<p;l++){
            C a=conjz(chirp[abs(l)]),b=rn[(k*(N+l))&(N-1)];
            rr+=rnd<60>(W(a.r)*b.r-W(a.i)*b.i);
            ii+=rnd<60>(W(a.r)*b.i+W(a.i)*b.r);
        }
        W lim=W(512)<<60;
        check(rr>-lim && rr<lim && ii>-lim && ii<lim);
        kernel[k]={rnd<9>(rr),rnd<9>(ii)};
        C v=kernel[k];
        check(W(v.r)*v.r+W(v.i)*v.i <= (W(510)*510<<102));
    }
}
// Forward radix-two, unscaled, in Q57, input already in bit-reversed order.
// Inverse uses a divide by 2 after every stage and keeps Q48.
inline void dft(C *d){
    for(int m=1;m<N;m*=2) for(int k=0;k<N;k+=2*m)
        for(int j=0;j<m;j++){
            C a=d[k+j],b=mul(d[k+j+m],tw[m+j],60);
            d[k+j]={a.r+b.r,a.i+b.i};
            d[k+j+m]={a.r-b.r,a.i-b.i};
        }
    for(int k=0;k<N;k++)d[k]=mul(d[k],kernel[k],60);
    // Inverse decimation in frequency yields bit-reversed output.
    for(int m=N/2;m>=1;m/=2) for(int k=0;k<N;k+=2*m)
        for(int j=0;j<m;j++){
            C a=d[k+j],b=d[k+j+m];
            C t={a.r-b.r,a.i-b.i};
            d[k+j]={ (a.r+b.r+1)>>1,(a.i+b.i+1)>>1 };
            d[k+j+m]=mul(t,conjz(tw[m+j]),61);
        }
}
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int n,steps;
    if(!(cin>>p>>h>>n>>steps))return 1;
    check(p==4297&&h>0&&h<=p&&n==p/6+1&&steps>0);
    vector<int> id(p),shift(h),wt(h),inv(p);
    for(int i=0;i<p;i++){
        cin>>id[i];check(id[i]>=0&&id[i]<h);
        shift[id[i]]=i;wt[id[i]]++;
    }
    for(int i=0;i<h;i++)check(wt[i]>0&&wt[i]<=4);
    for(int i=1;i<p;i++){
        inv[i]=1;
        while(inv[i]<p && i*inv[i]%p!=1)inv[i]++;
        check(inv[i]<p);
    }
    vector<array<int,6>> labels(n);
    for(auto &a:labels){
        int s; cin>>s;check(s>=1&&s<=p-2);
        int t=p-1-s;
        a={s,t,inv[s],t*inv[s]%p,inv[t],s*inv[t]%p};
    }
    while(N<2*p-1){N*=2;lg++;}
    ep.resize(p);rn.resize(N);
    for(auto *pool:{&ep,&rn})for(auto &v:*pool){cin>>v.r>>v.i;check(abs(v.r)<=S&&abs(v.i)<=S);}
    setup();
    vector<int> perm(p*p);
    for(int i=0;i<p;i++)for(int j=0;j<p;j++)perm[i*p+j]=i*j%p;
    while(steps--){
        vector<C> z(p),shared(h);
        for(C &v:shared){cin>>v.r>>v.i;check(abs(v.r)<=S/2&&abs(v.i)<=S/2);}
        for(int i=0;i<p;i++)z[i]=shared[id[i]];
        check(bool(cin));
        vector<I> f(p*p);
        #pragma omp parallel for schedule(dynamic)
        for(int a:shift){
            vector<C> pair(p);
            for(int i=0;i<p;i++){
                C e=z[i],v=z[(i+a)%p];
                pair[(i+a*((p+1)/2))%p]=mul(e,conjz(v),57);
            }
            // f(a,b) is real for even z. Midpoints t and -t pair.
            for(int b=0;b<p;b++){
                W dot=W(pair[0].r)*S;
                W inner=0;
                for(int k=1;k<=(p-1)/2;k++){
                    C v=pair[k],u=ep[perm[b*p+k]];
                    inner+=W(v.r)*u.r-W(v.i)*u.i;
                }
                f[a*p+b]=rnd<63>(dot+2*inner);
            }
        }
        for(int a:shift) for(int b=0;b<p;b++) if(a||b) check(4*W(abs(f[a*p+b]))<S);
        for(int i=1;i<p;i++){
            int a=shift[id[i]];
            if(a!=i){
                int r=i*inv[a]%p;
                for(int b=0;b<p;b++)f[i*p+b]=f[a*p+perm[r*p+b]];
            }
        }
        vector<vector<I>> result(n,vector<I>(1+2*h));
        #pragma omp parallel for schedule(dynamic)
        for(int row=0;row<n;row++){
            auto labels6=labels[row];
            vector<CW> grad(h);
            W value=0;
            alignas(64) C buf[16384];
            for(int ci=0;ci<h;ci++){
                int a=shift[ci],ar[6];const int* br[6];
                for(int j=0;j<6;j++){
                    int t=labels6[j]; ar[j]=((a*t)%p)*p; br[j]=perm.data()+t*p;
                }
                W part=0;
                fill(buf,buf+N,C{0,0});
                for(int b=0;b<p;b++){
                    W tot=0;
                    for(int j=0;j<6;j+=2)
                        tot+=W(f[ar[j]+br[j][b]])*f[ar[j+1]+br[j+1][b]];
                    I g=rnd<60>(tot);
                    part+=W(g)*f[a*p+b];
                    buf[rev[b]]=mul(C{g,0},chirp[b],63);
                }
                value+=wt[ci]*W(rnd<65>(part));
                if(steps>0) continue;
                dft(buf);
                int half=(a*((p+1)/2))%p;
                for(int i=0;i<p;i++){
                    int j=i+half; if(j>=p) j-=p;
                    int k=i+a; if(k>=p) k-=p;
                    C v=mul(buf[rev[j]],chirp[j],60),u=z[k];
                    auto &x=grad[id[i]];
                    x.r+=wt[ci]*(W(v.r)*u.r+W(v.i)*u.i);
                    x.i+=wt[ci]*(W(v.r)*u.i-W(v.i)*u.r);
                }
            }
            if(row%60==0){
                #pragma omp critical
                cerr<<"row "<<row<<" in case "<<steps<<endl;
            }
            // value = 3 times uncentered sum at scale 2^55.
            // grad = half its untripled shared gradient in Q108.
            // Shifting by 59 emits the full gradient in Q48.
            check(value>-(W(1)<<62)&&value<(W(1)<<62));
            result[row][0]=I(value);
            for(int i=0;i<h;i++){result[row][1+i]=rnd<59>(grad[i].r);result[row][1+h+i]=rnd<59>(grad[i].i);}
        }
        for(auto &line:result){
              cout<<line[0];
              if(!steps)for(int j=1;j<=2*h;j++) cout<<" "<<line[j];
              cout<<'\n';
        }
        cout.flush();
        cerr<<"evaluated, remaining "<<steps<<endl; 
    }
}
