/* out[d][i] = sum_r u_r ( H[d][i+sg_r] H[d][i+tg_r] + H[d][i-sg_r] H[d][i+tg_r-sg_r] + H[d][i-tg_r] H[d][i+sg_r-tg_r] ),
   indices mod m; complex H as real and imaginary planes, row-major m x m.  The weighted M matrix of the line-test gradient. */
#include <stdlib.h>
#include <string.h>
#include <omp.h>
void wgrad(long m, const double *Hr, const double *Hi, int n, const long *sg, const long *tg, const double *u, double *Or, double *Oi) {
    #pragma omp parallel
    {
        double *Rr = aligned_alloc(64, ((3*m*8 + 63)/64)*64), *Ri = aligned_alloc(64, ((3*m*8 + 63)/64)*64);
        #pragma omp for schedule(dynamic, 4)
        for (long d = 0; d < m; d++) {
            for (int c = 0; c < 3; c++) { memcpy(Rr + c*m, Hr + d*m, m*8); memcpy(Ri + c*m, Hi + d*m, m*8); }
            const double *br = Rr + m, *bi = Ri + m;            /* br[k] = H[d][k mod m] for -m <= k < 2m */
            double *orow = Or + d*m, *oirow = Oi + d*m;
            memset(orow, 0, m*8); memset(oirow, 0, m*8);
            for (int k = 0; k < n; k++) {
                long s = sg[k], t = tg[k]; double w = u[k];
                long sh[3][2] = {{s, t}, {-s, t - s}, {-t, s - t}};
                for (int e = 0; e < 3; e++) {
                    long a = sh[e][0], b = sh[e][1];
                    if (a <= -m) a += m; if (a >= m) a -= m; if (b <= -m) b += m; if (b >= m) b -= m;
                    const double *xr = br + a, *xi = bi + a, *yr = br + b, *yi = bi + b;
                    #pragma omp simd
                    for (long i = 0; i < m; i++) {
                        orow[i] += w*(xr[i]*yr[i] - xi[i]*yi[i]); oirow[i] += w*(xr[i]*yi[i] + xi[i]*yr[i]);
                    }
                }
            }
        }
        free(Rr); free(Ri);
    }
}
