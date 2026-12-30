/* Numerical search only. A cache-local batch of punctured Weyl lines.
   Row j is periodic of period h with two consecutive copies. */
#include <omp.h>
#include <stdlib.h>
void sums(int p,int n,const int *u,const int *v,const double *a,double *out,int threads){
    int h=(p-1)/2;
    #pragma omp parallel for num_threads(threads) schedule(static)
    for(int j=0;j<=p;j++){
        const double *x=a+(size_t)j*2*h;
        for(int k=0;k<n;k++){
            const double *y=x+u[k], *z=x+v[k]; double s=0;
            #pragma omp simd reduction(+:s)
            for(int i=0;i<h;i++)s+=x[i]*y[i]*z[i];
            out[(size_t)j*n+k]=s;
        }
    }
}
