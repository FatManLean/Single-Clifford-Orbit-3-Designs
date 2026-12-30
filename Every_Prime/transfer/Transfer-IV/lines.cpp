// SPDX-License-Identifier: Apache-2.0
#include <vector>
#include <algorithm>
extern "C" void values(int p,int n,int *u,int *v,double *x,double *out){
    int h=p/2;
    #pragma omp parallel for num_threads(8)
    for(int i=0;i<=p;i++){
        std::vector<double>a(2*h);
        for(int j=0;j<h;j++)a[j]=a[j+h]=x[i*h+j];
        for(int k=0;k<n;k++){
            double t=0;
            #pragma omp simd reduction(+:t)
            for(int j=0;j<h;j++)t+=a[j]*a[j+u[k]]*a[j+v[k]];
            out[i*n+k]=t;
        }
    }
}
