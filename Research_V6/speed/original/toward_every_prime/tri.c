/* out[k] = sum_d sum_i Re( H[d,i] H[d,i+sg_k] H[d,i+tg_k] ), indices mod m; H given as real and imaginary planes. */
#include <stdlib.h>
#include <string.h>
#include <omp.h>
void tri(long m, const double *Hr, const double *Hi, int n, const long *sg, const long *tg, double *out) {
    for (int k = 0; k < n; k++) out[k] = 0;
    #pragma omp parallel
    {
        double *acc = calloc(n, sizeof(double));
        double *Rr = aligned_alloc(64, ((2*m*8 + 63)/64)*64), *Ri = aligned_alloc(64, ((2*m*8 + 63)/64)*64);
        #pragma omp for schedule(dynamic, 8)
        for (long d = 0; d < m; d++) {
            memcpy(Rr, Hr + d*m, m*8); memcpy(Rr + m, Hr + d*m, m*8);
            memcpy(Ri, Hi + d*m, m*8); memcpy(Ri + m, Hi + d*m, m*8);
            for (int k = 0; k < n; k++) {
                const double *br = Rr + sg[k], *bi = Ri + sg[k], *cr = Rr + tg[k], *ci = Ri + tg[k];
                double s = 0;
                #pragma omp simd reduction(+:s)
                for (long i = 0; i < m; i++) {
                    double xr = Rr[i]*br[i] - Ri[i]*bi[i], xi = Rr[i]*bi[i] + Ri[i]*br[i];
                    s += xr*cr[i] - xi*ci[i];
                }
                acc[k] += s;
            }
        }
        #pragma omp critical
        for (int k = 0; k < n; k++) out[k] += acc[k];
        free(acc); free(Rr); free(Ri);
    }
}
