/* Exact Jacobian numerators mod a 62-bit prime q = 1 (mod lcm(4p, L)).  For integer center X (x = X / 2^K) and
   each class s, Bx(y) = dV/dx_y = sum_{a,b} M(a,b) w^{ab/2} w^{by} conj X(y+a),
   M(u) = F(su)F(tu) + F(s^-1 u)F(t s^-1 u) + F(t^-1 u)F(s t^-1 u),  F(a,b) = w^{ab/2} sum_x conj X(x+a) X(x) w^{bx}.
   conj is formal (I -> -I), exactly as in exactS3.c.  DFTs of length p by Bluestein with Montgomery NTTs.
   input: p q w I rootL L n s_1..s_n npos y_1..y_npos, then p lines "re im".  output: n*npos residues (row-major). */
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
static long long inv_p(long long a, long long p) { long long r = 1, e = p - 2; a %= p; if (a < 0) a += p; while (e) { if (e & 1) r = r * a % p; a = a * a % p; e >>= 1; } return r; }
/* forward: DIF, natural order in -> bit-reversed out;  inverse: DIT, bit-reversed in -> natural out.
   T[h + k] = (root of order 2h)^k for k < h, one contiguous block per stage. */
static void ntt_dif(u64 *a, long L, const u64 *T) {
    for (long len = L; len >= 2; len >>= 1) {
        long h = len >> 1; const u64 *w = T + h;
        for (long i = 0; i < L; i += len)
            for (long k = 0; k < h; k++) {
                u64 u = a[i + k], v = a[i + k + h];
                a[i + k] = ad(u, v); a[i + k + h] = mm(sb(u, v), w[k]);
            }
    }
}
static void ntt_dit(u64 *a, long L, const u64 *T) {
    for (long len = 2; len <= L; len <<= 1) {
        long h = len >> 1; const u64 *w = T + h;
        for (long i = 0; i < L; i += len)
            for (long k = 0; k < h; k++) {
                u64 u = a[i + k], v = mm(a[i + k + h], w[k]);
                a[i + k] = ad(u, v); a[i + k + h] = sb(u, v);
            }
    }
}
static long long P; static long Lg; static u64 *zp, *Bf, *TF, *TI, *A, Linv;
static void dft(const u64 *v, u64 *out) {          /* out[y] = sum_b v[b] w^{by}, y < P */
    for (long i = 0; i < Lg; i++) A[i] = 0;
    for (long long x = 0; x < P; x++) A[x] = mm(v[x], zp[x]);
    ntt_dif(A, Lg, TF);
    for (long i = 0; i < Lg; i++) A[i] = mm(A[i], Bf[i]);
    ntt_dit(A, Lg, TI);
    for (long long y = 0; y < P; y++) out[y] = mm(mm(A[y], Linv), zp[y]);
}
int main(void) {
    long long p; unsigned long long Q, W, I, RL; long L; int n, np;
    if (scanf("%lld %llu %llu %llu %llu %ld %d", &p, &Q, &W, &I, &RL, &L, &n) != 7) return 1;
    P = p; Lg = L;
    q = Q; qinv = 1; for (int i = 0; i < 6; i++) qinv *= 2 - q * qinv; qinv = -qinv;
    R2 = (u64)(((u128)1 << 64) % q); R2 = (u64)(((u128)R2 * R2) % q);
    long long *S = malloc(n * sizeof *S); for (int k = 0; k < n; k++) if (scanf("%lld", &S[k]) != 1) return 1;
    if (scanf("%d", &np) != 1) return 1;
    long long *Y = malloc(np * sizeof *Y); for (int k = 0; k < np; k++) if (scanf("%lld", &Y[k]) != 1) return 1;
    u64 *X = malloc(p * 8), *Xc = malloc(p * 8); u64 Im = tom(I);
    for (long long j = 0; j < p; j++) {
        long long re, im; if (scanf("%lld %lld", &re, &im) != 2) return 1;
        u64 r = tom((u64)(re % (long long)q + (long long)q)), m = mm(tom((u64)(im % (long long)q + (long long)q)), Im);
        X[j] = ad(r, m); Xc[j] = sb(r, m);
    }
    u64 wm = tom(W), h = (p + 1) / 2, z = pw_m(wm, h);
    zp = malloc(p * 8); u64 *zinv = malloc(p * 8); TF = malloc(L * 8); TI = malloc(L * 8);
    for (long long d = 0; d < p; d++) { zp[d] = pw_m(z, (u64)(d * d % p)); zinv[d] = pw_m(z, (u64)((p - d * d % p) % p)); }
    u64 rl = tom(RL), irl = pw_m(rl, (u64)L - 1);
    for (long h = 1; h < L; h <<= 1) {                 /* root of order 2h = rl^(L/(2h)) */
        u64 r = pw_m(rl, (u64)(L / (2 * h))), ri = pw_m(irl, (u64)(L / (2 * h)));
        TF[h] = tom(1); TI[h] = tom(1);
        for (long k = 1; k < h; k++) { TF[h + k] = mm(TF[h + k - 1], r); TI[h + k] = mm(TI[h + k - 1], ri); }
    }
    Bf = calloc(L, 8); A = malloc(L * 8);
    for (long long d = 0; d < p; d++) { Bf[d] = zinv[d]; if (d) Bf[L - d] = zinv[d]; }
    ntt_dif(Bf, L, TF);
    Linv = pw_m(tom((u64)L), q - 2);
    u64 *wh = malloc(p * 8); for (long long k = 0; k < p; k++) wh[k] = pw_m(wm, (u64)(k * h % p));   /* w^{k/2} */
    u64 *F = malloc((size_t)p * p * 8), *v = malloc(p * 8), *out = malloc(p * 8);
    for (long long a = 0; a < p; a++) {                         /* F table */
        for (long long x = 0; x < p; x++) v[x] = mm(Xc[(x + a) % p], X[x]);
        dft(v, out);
        for (long long b = 0; b < p; b++) F[a * p + b] = mm(out[b], wh[a * b % p]);
    }
    u64 *Mrow = malloc(p * 8), *acc = malloc(np * 8);
    for (int k = 0; k < n; k++) {
        long long s = S[k], t = ((-1 - s) % p + p) % p, si = inv_p(s, p), ti = inv_p(t, p);
        long long m1[3] = {s, si, ti}, m2[3] = {t, t * si % p, s * ti % p};
        for (int c = 0; c < np; c++) acc[c] = 0;
        for (long long a = 0; a < p; a++) {
            for (long long b = 0; b < p; b++) Mrow[b] = 0;
            for (int e = 0; e < 3; e++) {
                long long a1 = m1[e] * a % p, a2 = m2[e] * a % p; const u64 *F1 = F + a1 * p, *F2 = F + a2 * p;
                long long b1 = 0, b2 = 0;
                for (long long b = 0; b < p; b++) {
                    Mrow[b] = ad(Mrow[b], mm(F1[b1], F2[b2]));
                    b1 += m1[e]; if (b1 >= p) b1 -= p; b2 += m2[e]; if (b2 >= p) b2 -= p;
                }
            }
            for (long long b = 0; b < p; b++) Mrow[b] = mm(Mrow[b], wh[a * b % p]);
            dft(Mrow, out);
            for (int c = 0; c < np; c++) acc[c] = ad(acc[c], mm(out[Y[c]], Xc[(Y[c] + a) % p]));
        }
        for (int c = 0; c < np; c++) printf("%llu\n", (unsigned long long)fromm(acc[c]));
    }
    return 0;
}
