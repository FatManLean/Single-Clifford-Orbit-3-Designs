// Integer table for the initial quartic differential. Input roots in Q60.
#include <cstdint>
#include <vector>
#include <iostream>
using namespace std;
using W=__int128_t;
using I=int64_t;
int main(){
    int p,n,h;
    cin>>p>>n>>h;
    vector<int> id(p),s(n),tab(p);
    for(auto& t:id)cin>>t;
    for(auto& t:s)cin>>t;
    vector<I> a(p),b(p);
    for(int i=0;i<p;i++){
       cin>>a[i]>>b[i];
       tab[(6*i)%p]=i;
    }
    for(int t:s){
        vector<W> re(h),im(h);
        int v=(p-(t*(1+t))%p)*3%p*((p+1)/2)%p;
        for(int i=1;i<p;i++){
            int w=i*v%p;
            for(int j=1;j<p;j++){
                int k=(2*p-i-j)%p;
                if(!k)continue;
                int l=id[(w*j%p)*k%p];
                if(l<0)continue;
                int m=tab[(i+t*j+(p-t-1)*k)%p];
                re[l]+=a[m];im[l]+=b[m];
            }
        }
        for(auto& x:re)cout<<I((6*x)/p)<<' ';
        for(auto& x:im)cout<<I((-6*x)/p)<<' ';
        cout<<'\n';
    }
}
