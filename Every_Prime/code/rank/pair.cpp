#include <bits/stdc++.h>
using namespace std;
using I=long long;
int main(int argc,char**argv){
 int ctr=0,exc=0,left=0;
 for(int p=73;p<atoi(argv[1]);p+=24){
 bool isp=true;for(int i=2;i*i<=p;i++)if(p%i==0){isp=false;break;}
 if(!isp)continue;ctr++;
 I a=(p-1)/12,A=3*a/2,B=A;
 vector<int> f(p),inv(p);f[0]=1;for(int i=1;i<p;i++)f[i]=I(f[i-1])*i%p;
 inv[p-1]=p-1;for(int i=p-1;i>0;i--)inv[i-1]=I(inv[i])*i%p;
 auto pair_entry=[&](I l,I k){
 I d=p-1-l-4*a*k,E=0,D=0;
 for(I q : {p-1-3*l/2,(p-1)/2-3*l/2})if(q>=0&&q<=d){
 I t=I(f[d])*inv[q]%p*inv[d-q]%p;if(q&1)t=-t;
 E+=t;D+=t*q;
 }
 return make_pair(E%p*d%p*(3*l+1)%p*(3*l+2)%p,D%p);
 };
 for(I j=0;j<3*a/2;j++){
 auto [x,y]=pair_entry(2*j,0);
 auto [z,t]=pair_entry((j<a/2?2*j+2*a:2*j-a),1);
 if((x*t-y*z)%p==0){if(j<a/2)B=min(B,a+j);else A=min(A,j);}
 }
 if(min(A,B)<3*a/2)exc++;
 if(A+B<=2*a){cout<<p<<" "<<A<<" "<<B<<endl;left++;}
 }
 cerr<<ctr<<" "<<exc<<" "<<left<<endl;
}
