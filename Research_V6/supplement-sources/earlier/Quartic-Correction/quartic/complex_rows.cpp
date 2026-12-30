// GMP calculation of real line polynomials at complex dyadic centers.
// Input: p, h, m, coordinates[2h], active[m], tests[m-1].
// Coordinates are the real then imaginary parts indexed by increasing x^4.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
const Z D=Z(1)<<57, O=Z(1)<<118;
const int WIDTH=32;

struct Packed {
    Z code, sum;
    Packed(const vector<Z>& a) {
        vector<unsigned char> buf(a.size()*WIDTH);
        for (size_t i=0; i<a.size(); ++i) {
            sum+=a[i];
            Z t=O+a[i];
            if(t<0 || t>=2*O) throw 1;
            mpz_export(buf.data()+WIDTH*i,nullptr,-1,1,0,0,t.get_mpz_t());
        }
        mpz_import(code.get_mpz_t(),buf.size(),-1,1,0,0,buf.data());
    }
};

vector<Z> conv(const Packed& a,const Packed& b,int p) {
    Z offset=O*(a.sum+b.sum+p*O), product=a.code*b.code;
    vector<unsigned char> buf(2*p*WIDTH);
    mpz_export(buf.data(),nullptr,-1,1,0,0,product.get_mpz_t());
    vector<Z> out(p);
    for(int i=0;i<p;++i) {
        const auto *ptr=buf.data()+i*WIDTH;
        Z lo,hi;
        mpz_import(lo.get_mpz_t(),WIDTH,-1,1,0,0,ptr);
        mpz_import(hi.get_mpz_t(),WIDTH,-1,1,0,0,ptr+p*WIDTH);
        out[i]=lo+hi-offset;
    }
    return out;
}

int main(){
    int p,h,m;
    if(!(cin>>p>>h>>m) || p<5 || p>1023 || m!=p/6+2 || h<1 || h>p) return 1;
    vector<int> fourth(p);
    for(int i=0;i<p;++i) fourth[i]=((i*i%p)*(i*i%p))%p;
    auto vals=fourth;
    sort(vals.begin(),vals.end());
    vals.erase(unique(vals.begin(),vals.end()),vals.end());
    if(int(vals.size())!=h) return 2;
    vector<int> idx(p),shift(h),weight(h),active(m);
    for(int i=0;i<p;++i){
        idx[i]=lower_bound(vals.begin(),vals.end(),fourth[i])-vals.begin();
        shift[idx[i]]=i; weight[idx[i]]++;
    }
    vector<Z> x(2*h);
    for(auto &v:x) if(!(cin>>v) || abs(v)>=D) return 3;
    // A leading -1 requests all 2h derivatives.
    if(!(cin>>active[0])) return 4;
    if(active[0]==-1){
        active.resize(2*h);
        for(int k=0;k<2*h;++k) active[k]=k;
    }else{
        for(int k=1;k<m;++k) if(!(cin>>active[k])) return 4;
        for(int i:active) if(i<0 || i>=2*h) return 4;
    }
    for(int r=0;r<m-1;++r) {
        int s; if(!(cin>>s) || s<=0 || s>=p-1) return 5;
        int u[]={1,s,p-1-s};
        vector<Z> grad(2*h);
        for(int v=0;v<h;++v){
            int b[3];
            vector<Packed> re,im,both;
            for(int k=0;k<3;++k){
                b[k]=(u[k]*shift[v])%p;
                vector<Z> A(p),B(p),S(p);
                for(int i=0;i<p;++i){
                    int j=(i+b[k])%p, t=u[k]*(2*i+b[k])%p;
                    int l=idx[i],q=idx[j];
                    A[t]=x[l]*x[q]+x[l+h]*x[q+h];
                    B[t]=x[l+h]*x[q]-x[l]*x[q+h];
                    S[t]=A[t]+B[t];
                }
                re.emplace_back(A); im.emplace_back(B); both.emplace_back(S);
            }
            vector<Z> g(2*h);
            for(int k=0;k<3;++k){
                int l=(k+1)%3,q=(k+2)%3;
                auto P=conv(re[l],re[q],p), Q=conv(im[l],im[q],p), S=conv(both[l],both[q],p);
                for(int i=0;i<p;++i){
                    int j=(i+b[k])%p, t=(p-u[k]*(2*i+b[k])%p)%p;
                    int a=idx[i],d=idx[j];
                    Z R=P[t]-Q[t], I=S[t]-P[t]-Q[t];
                    // Derivatives of Re((x_a+i*y_a)(x_d-i*y_d)(R+i*I)).
                    g[a]+=x[d]*R+x[d+h]*I;
                    g[a+h]+=x[d+h]*R-x[d]*I;
                    g[d]+=x[a]*R-x[a+h]*I;
                    g[d+h]+=x[a+h]*R+x[a]*I;
                }
            }
            for(int k=0;k<2*h;++k) grad[k]+=weight[v]*g[k];
        }
        Z euler=0;
        for(int k=0;k<2*h;++k) euler+=x[k]*grad[k];
        if(euler%6!=0) return 6;
        cout<< (p+2)*(euler/6)-3*D*D*D*D*D*D;
        for(int k:active) cout<<" "<<(p+2)*grad[k];
        cout<<"\n";
    }
}
