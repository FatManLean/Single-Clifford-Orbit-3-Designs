// Exact cyclic convolution for the fixed 2^57 scale, p <= 523.
// Input: p, m, x[p], active[m], representatives[m-1], all as decimal integers.
// Output: D^6 F_s then m entries of D^5 J_s on each line.
#include <gmpxx.h>
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
using Z=mpz_class;
int main(){
    int p,m;
    if(!(cin>>p>>m) || p<5 || p>523 || m!=p/6+2) return 1;
    const Z D=Z(1)<<57,O=D*D;
    vector<Z> x(p);
    vector<int> col(m);
    for(auto &v:x) if(!(cin>>v) || abs(v)>=D) return 2;
    for(auto &i:col) if(!(cin>>i) || i<0 || i>=p) return 3;
    auto mod=[p](int x){int y=x%p;return y<0? y+p:y;};
    // Bytes little endian. 4pD^4 < 2^256. No carries between digits.
    vector<unsigned char> in(32*p),out(64*p);
    for(int r=0;r<m-1;++r){
        int s; if(!(cin>>s) || s<=0 || s>=p-1) return 4;
        int u[]={1,s,p-1-s},b[3];
        vector<Z> g(m);
        Z value=0;
        for(int a=0;a<=p/2;++a){
            int mult=(a==0?1:2);
            Z pack[3],sum[3];
            for(int k=0;k<3;++k){
                b[k]=u[k]*a%p;
                fill(in.begin(),in.end(),0);
                for(int i=0;i<p;++i){
                    int t=u[k]*(2*i+b[k])%p;
                    Z v=x[i]*x[(i+b[k])%p];
                    sum[k]+=v; v+=O;
                    mpz_export(in.data()+32*t,nullptr,-1,1,0,0,v.get_mpz_t());
                }
                mpz_import(pack[k].get_mpz_t(),in.size(),-1,1,0,0,in.data());
            }
            for(int k=0;k<3;++k){
                int j=(k+1)%3,l=(k+2)%3;
                Z poly=pack[j]*pack[l],offset=O*(sum[j]+sum[l]+p*O);
                fill(out.begin(),out.end(),0);
                mpz_export(out.data(),nullptr,-1,1,0,0,poly.get_mpz_t());
                auto complement=[&](int t)->Z{
                    const unsigned char* ptr=out.data()+32*mod(-t);
                    Z v,w;
                    mpz_import(v.get_mpz_t(),32,-1,1,0,0,ptr);
                    mpz_import(w.get_mpz_t(),32,-1,1,0,0,ptr+32*p);
                    return v+w-offset;
                };
                if(k==0) for(int i=0;i<p;++i)
                    value+=mult*x[i]*x[(i+b[k])%p]*complement(2*i+b[k]);
                for(int t=0;t<m;++t){
                    int i=col[t];
                    g[t]+=mult*(x[(i+b[k])%p]*complement(u[k]*(2*i+b[k]))
                         +x[mod(i-b[k])]*complement(u[k]*(2*i-b[k])));
                }
            }
        }
        cout<< (p+2)*value-3*O*O*O;
        for(auto &v:g)cout<<" "<<(p+2)*v;
        cout<<"\n";
    }
}
