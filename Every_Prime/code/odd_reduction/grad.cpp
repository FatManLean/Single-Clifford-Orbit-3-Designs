// Exact integer gradient for a sextic line test, before centering or factor p.
// Input coordinates are small signed integers. See check.py for overflow proof.
#include <cstdint>
#include <vector>
using I = __int128;
using L = int64_t;
struct Z {L a,b;};
struct Big {I a,b;};
inline Z prod(Z x,Z y){return {x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a};}
inline Big triple(Z x,Z y){return {I(x.a)*y.a-I(x.b)*y.b,I(x.a)*y.b+I(x.b)*y.a};}
inline void add(Big &g,Z h,Big w){
    g.a+=w.a*h.a-w.b*h.b;
    g.b-=w.a*h.b+w.b*h.a;
}
extern "C" void gradient(int p,int n,const L *slist,const L *u,uint64_t *out){
    std::vector<Z> z(p),pairs(p*p);
    for(int i=0;i<p;i++) z[i]={u[i],u[p+i]};
    for(int i=0;i<p;i++)for(int j=0;j<p;j++)pairs[i*p+j]=prod(z[i],z[j]);
    #pragma omp parallel for schedule(static)
    for(int row=0;row<n;row++){
        int s=slist[row],t=p-1-s,U=(1+s+s*s)%p,ti=1;
        while(t*ti%p!=1) ti++;
        std::vector<Big> g(p,Big{0,0});
        for(int a=0;a<p;a++){
            int b=a*s%p,c=a*t%p;
            for(int i=0;i<p;i++){
                int ip=(i+a)%p;
                int k=((p-(a*U+i)%p)*ti)%p;
                int step=(p-s*ti%p)%p;
                for(int j=0;j<p;j++){
                    int jp=j+b;if(jp>=p)jp-=p;
                    int kp=k+c;if(kp>=p)kp-=p;
                    Big w=triple(pairs[ip*p+jp],z[kp]); w.b=-w.b;
                    add(g[i],pairs[j*p+k],w);
                    add(g[j],pairs[i*p+k],w);
                    add(g[k],pairs[i*p+j],w);
                    k+=step;if(k>=p)k-=p;
                }
            }
        }
        // A <-> B pairs give equal real derivatives.
        for(int j=0;j<2*p;j++){
            I val=2*(j<p?g[j].a:g[j-p].b);
            int q=2*(2*p*row+j);
            out[q]=uint64_t(val);out[q+1]=uint64_t((unsigned __int128)val>>64);
        }
    }
}
// Uncentered real Hessian for a sharper bound on even quadratic terms.
// Mark a pair of positions in the six factors. Add its transpose after the loop.
extern "C" void hessian(int p,int n,const L *slist,const L *u,uint64_t *out){
    int d=2*p;
    std::vector<Z> z(d),pairs(d*d);
    for(int i=0;i<p;i++){z[i]={u[i],u[p+i]};z[i+p]={u[i],-u[p+i]};}
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)pairs[i*d+j]=prod(z[i],z[j]);
    #pragma omp parallel for schedule(static)
    for(int row=0;row<n;row++){
        int s=slist[row],t=p-1-s,U=(1+s+s*s)%p,ti=1;
        while(t*ti%p!=1)ti++;
        std::vector<I> H(d*d,0);
        for(int a=0;a<p;a++)for(int i=0;i<p;i++)for(int j=0;j<p;j++){
            int k=((p-(a*U+i+s*j)%p)*ti)%p;
            int idx[6]={i,j,k,p+(i+a)%p,p+(j+a*s)%p,p+(k+a*t)%p};
            for(int r=0;r<5;r++)for(int h=r+1;h<6;h++){
                int w[4],l=0;
                for(int f=0;f<6;f++)if(f!=r&&f!=h)w[l++]=idx[f];
                Big v=triple(pairs[w[0]*d+w[1]],pairs[w[2]*d+w[3]]);
                int c=idx[r]%p,e=idx[h]%p,sr=r<3?1:-1,sh=h<3?1:-1;
                H[c*d+e]+=v.a; H[c*d+e+p]-=sh*v.b;
                H[(c+p)*d+e]-=sr*v.b;H[(c+p)*d+e+p]-=(sr*sh)*v.a;
            }
        }
        for(int i=0;i<d;i++)for(int j=0;j<d;j++){
            I val=H[i*d+j]+H[j*d+i];int q=2*(row*d*d+i*d+j);
            out[q]=uint64_t(val);out[q+1]=uint64_t((unsigned __int128)val>>64);
        }
    }
}
