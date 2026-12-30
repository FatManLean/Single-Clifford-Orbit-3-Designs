/* Exact line-test sums S_s mod a 62-bit prime q = 1 (mod lcm(4p, L)), L = 2^k >= 2p-1.
   Same output as exactS/exactS2.  DFTs of length p by Bluestein with Montgomery NTTs of length L.
   input: p q w I rootL L nclasses s_1..s_n, then p lines "re im".  output: one residue per class. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef __uint128_t u128;
static u64 q, qinv, R2;
static inline u64 mred(u128 t) { u64 m = (u64)t * qinv; u128 u = (t + (u128)m * q) >> 64; return u >= q ? (u64)(u - q) : (u64)u; }
static inline u64 mm(u64 a, u64 b) { return mred((u128)a * b); }
static inline u64 tom(u64 a) { return mm(a % q, R2); }
static inline u64 fromm(u64 a) { return mred(a); }
static inline u64 ad(u64 a, u64 b) { u64 c = a + b; return c >= q ? c - q : c; }
static inline u64 sb(u64 a, u64 b) { return a >= b ? a - b : a + q - b; }
static u64 pw_m(u64 a, u64 e) { u64 r = tom(1); while (e) { if (e & 1) r = mm(r, a); a = mm(a, a); e >>= 1; } return r; }
static void ntt(u64 *a, long L, const u64 *tw) {  /* tw[k] = root^k for k < L/2, Montgomery form */
    for (long i = 1, j = 0; i < L; i++) { long bit = L >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit; if (i < j) { u64 t = a[i]; a[i] = a[j]; a[j] = t; } }
    for (long len = 2; len <= L; len <<= 1) {
        long step = L / len;
        for (long i = 0; i < L; i += len)
            for (long k = 0; k < len / 2; k++) {
                u64 u = a[i + k], v = mm(a[i + k + len / 2], tw[k * step]);
                a[i + k] = ad(u, v); a[i + k + len / 2] = sb(u, v);
            }
    }
}
int main(void) {
    long long p; unsigned long long Q, W, I, RL; long L; int n;
    if (scanf("%lld %llu %llu %llu %llu %ld %d", &p, &Q, &W, &I, &RL, &L, &n) != 7) return 1;
    q = Q; qinv = 1; for (int i = 0; i < 6; i++) qinv *= 2 - q * qinv; qinv = -qinv;
    R2 = (u64)(((u128)1 << 64) % q); R2 = (u64)(((u128)R2 * R2) % q);
    long long *S = malloc(n * sizeof *S); for (int k = 0; k < n; k++) if (scanf("%lld", &S[k]) != 1) return 1;
    u64 *X = malloc(p * 8), *Xc = malloc(p * 8); u64 Im = tom(I);
    for (long long j = 0; j < p; j++) {
        long long re, im; if (scanf("%lld %lld", &re, &im) != 2) return 1;
        u64 r = tom((u64)(re % (long long)q + (long long)q)), m = mm(tom((u64)(im % (long long)q + (long long)q)), Im);
        X[j] = ad(r, m); Xc[j] = sb(r, m);
    }
    u64 wm = tom(W), h = (p + 1) / 2, z = pw_m(wm, h);              /* z = w^(1/2) */
    u64 *zp = malloc(p * 8), *zinv = malloc(p * 8), *tw = malloc(L / 2 * 8), *itw = malloc(L / 2 * 8);
    for (long long d = 0; d < p; d++) { zp[d] = pw_m(z, (u64)(d * d % p)); zinv[d] = pw_m(z, (u64)((p - d * d % p) % p)); }
    u64 rl = tom(RL), irl = pw_m(rl, (u64)L - 1);
    tw[0] = tom(1); itw[0] = tom(1);
    for (long k = 1; k < L / 2; k++) { tw[k] = mm(tw[k-1], rl); itw[k] = mm(itw[k-1], irl); }
    u64 *Bf = calloc(L, 8), *A = malloc(L * 8);
    for (long long d = 0; d < p; d++) { Bf[d] = zinv[d]; if (d) Bf[L - d] = zinv[d]; }
    ntt(Bf, L, tw);
    u64 Linv = pw_m(tom((u64)L), q - 2);
    u64 *wpow = malloc(p * 8); wpow[0] = tom(1); for (long long k = 1; k < p; k++) wpow[k] = mm(wpow[k-1], wm);
    u64 *F = malloc((size_t)p * p * 8);
    for (long long a = 0; a < p; a++) {
        for (long i = 0; i < L; i++) A[i] = 0;
        for (long long x = 0; x < p; x++) A[x] = mm(mm(Xc[(x + a) % p], X[x]), zp[x]);
        ntt(A, L, tw);
        for (long i = 0; i < L; i++) A[i] = mm(A[i], Bf[i]);
        ntt(A, L, itw);
        for (long long b = 0; b < p; b++) F[a * p + b] = mm(mm(mm(A[b], Linv), zp[b]), wpow[(a * b % p) * h % p]);
    }
    for (int k = 0; k < n; k++) {
        long long s = S[k], t = ((-1 - s) % p + p) % p; u128 acc = 0;
        for (long long a = 0; a < p; a++) {
            long long sa = s * a % p, ta = t * a % p; const u64 *Fa = F + a * p, *Fs = F + sa * p, *Ft = F + ta * p;
            long long sb_ = 0, tb = 0;
            for (long long b = 0; b < p; b++) {
                acc += mm(mm(Fa[b], Fs[sb_]), Ft[tb]);
                sb_ += s; if (sb_ >= p) sb_ -= p; tb += t; if (tb >= p) tb -= p;
            }
        }
        printf("%llu\n", (unsigned long long)fromm((u64)(acc % q)));
    }
    return 0;
}
