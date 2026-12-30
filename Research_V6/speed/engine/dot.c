/* Exact scaled sums of products. Python proves max(C row one-norm)*2^60<2^127.
   Store the signed result as a low unsigned limb and a signed high limb. */
#include <stdint.h>
#include <stddef.h>
void product(int n,int threads,const int64_t *C,const int64_t *J,uint64_t *out){
    #pragma omp parallel for num_threads(threads) schedule(static)
    for(int i=0;i<n;i++){
        for(int j=0;j<n;j++){
            __int128 total=0;
            const int64_t *x=C+(size_t)i*n,*y=J+(size_t)j*n;
            for(int k=0;k<n;k++)total+=(__int128)x[k]*y[k];
            size_t a=2*((size_t)i*n+j);
            out[a]=(uint64_t)total;
            out[a+1]=(uint64_t)(((__uint128_t)total)>>64);
        }
    }
}
