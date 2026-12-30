#include <cstdio>
#include <vector>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){
 int lim=atoi(argv[1]);vector<bool> prime(lim+1,true);
 for(int k=2;k*k<=lim;k++)if(prime[k]) for(int j=k*k;j<=lim;j+=k)prime[j]=false;
 long long count=0,exception=0,remain=0;
 for(long long p=73;p<=lim;p+=24)if(prime[p]){
 count++;
 long long a=(p-1)/12,u=1,v=1,h=3*a/2,A=h,B=h;
 int n=0;
 for(long long j=0;j<h;j++){
 long long N=(6*j+1)*(16*j+5)%p,D=2*(3*j+1)*(j<a/2?-(8*j+1):(16*j+11))%p;
 if((u*D-v*N)%p==0){if(j<a/2)B=min(B,a+j);else A=min(A,j);n++;}
 u=u*((6*j+2)*(6*j+4)%p)%p;v=v*((6*j+1)*(6*j+5)%p)%p;
 }
 if(n)exception++;
 if(A+B<=2*a){remain++;printf("%lld %lld %lld %lld %d\n",p,a,A,B,n);fflush(stdout);}
 }
 fprintf(stderr,"TOTAL %lld OLD %lld REMAIN %lld\n",count,exception,remain);
}
