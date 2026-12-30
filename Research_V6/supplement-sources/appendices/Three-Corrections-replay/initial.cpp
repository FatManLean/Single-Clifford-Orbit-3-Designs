// Horizontal differential in the normalized fourth-power frequency classes.
#include <iostream>
#include <vector>
#include <cstdint>
using namespace std;
using I=int64_t; using W=__int128_t;
struct C{I a,b;};
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int p,n,h; cin>>p>>n>>h;
    vector<int> rows(n),q(h);
    for(int& r:rows)cin>>r;
    for(int& r:q)cin>>r;
    vector<C> root(p),cube(p);
    vector<int> inv(p),num(p);
    for(auto& z:root)cin>>z.a>>z.b;
    for(int i=1;i<p;i++){
        int u=(i*i%p)*i%p;
        cube[u].a+=root[i].a;cube[u].b+=root[i].b;
        num[u]++;
        inv[i]=1;
        while((i*inv[i])%p!=1)inv[i]++;
    }
    vector<C> tab(p*h);
    for(int i=0;i<p;i++)for(int j=0;j<h;j++)tab[i*h+j]=cube[i*q[j]%p];
    for(int s:rows){
        vector<W> a(h),b(h);
        int vs=p-s*(1+s)%p;
        for(int t=1;t<p-1;t++){
            int vi=inv[vs*(p-t*(t+1)%p)%p];
            int k=((s+2+(2*s+1)*t)%p)*inv[6]%p;
            int d=(((k*k)%p*k)%p*vi)%p;
            if(!k){
                for(int j=0;j<h;j++)a[j]+=W(num[q[j]*vi%p])<<60;
            } else {
                C* r=tab.data()+d*h;
                for(int j=0;j<h;j++){a[j]+=r[j].a; b[j]+=r[j].b;}
            }
        }
        for(W t:a)cout<<I(12*t/p)<<' ';
        for(W t:b)cout<<I(-12*t/p)<<' ';
        cout<<'\n';
    }
}
