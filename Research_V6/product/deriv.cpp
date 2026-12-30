// Floating diagnostic only. FFTW's real transform uses the negative sign.
#include <complex>
#include <vector>
#include <omp.h>
using namespace std;
using C=complex<double>;
extern "C" {
void *fftw_plan_dft_r2c_1d(int,double*,C*,unsigned);
void fftw_execute_dft_r2c(void*,double*,C*);
void fftw_destroy_plan(void*);
void jac(int p,int n,int na,int nh,int nt,int* shifts,int* group,int* mul,const double *F,const C *z,C *out){
 vector<double> buf(p);vector<C> d(p);
 auto plan=fftw_plan_dft_r2c_1d(p,buf.data(),d.data(),66);
 #pragma omp parallel num_threads(nt)
 {
 vector<C> b(p),v(p);
 vector<double> m(p);
 vector<int> t(6*p);
 #pragma omp for schedule(dynamic)
 for(int i=0;i<n;i++){
  for(int k=0;k<6;k++)for(int j=0;j<p;j++)t[k*p+j]=int((long long)mul[6*i+k]*j%p);
  fill(b.begin(),b.end(),C{});
  for(int l=0;l<na;l++){
   int u=shifts[l],a=u*((p+1)/2)%p;
   const double *f[6];
   for(int k=0;k<6;k++)f[k]=F+(long long)p*t[k*p+u];
   for(int j=0;j<p;j++)m[j]=f[0][t[j]]*f[1][t[p+j]]+f[2][t[2*p+j]]*f[3][t[3*p+j]]+f[4][t[4*p+j]]*f[5][t[5*p+j]];
   fftw_execute_dft_r2c(plan,m.data(),v.data());
   for(int j=1;j<=p/2;j++){v[p-j]=v[j];v[j]=conj(v[j]);}
   double fac=u?1.:1./nh;
   for(int j=0;j<p;j++) b[j]+=fac*v[(j+a)%p]*conj(z[(j+u)%p]);
  }
  for(int j=0;j<p;j++){
   C y=0;
   for(int k=0;k<nh;k++)y+=b[(group[k]*j)%p];
   out[(long long)i*p+j]=2.*y;
  }
 }
 }
 fftw_destroy_plan(plan);
}
}
