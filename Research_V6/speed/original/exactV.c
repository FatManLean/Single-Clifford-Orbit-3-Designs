/* Exact test sums AND Jacobian numerators mod one prime q < 2^50, q = 1 (mod lcm(4p, L)), vectorized with AVX-512 IFMA.
   Same quantities as exactS3.c (test sums) and exactJ.c (Bx), for integer center X; conj is formal (I -> -I).
   Field elements are kept reduced in [0, q).  Data in Montgomery form (R = 2^52); fixed constants (twiddles, chirps)
   plain, multiplied by Shoup's method.  The transforms are cache-blocked (see dif, dit);
   inside them values stay in [0, 2q) (Harvey's lazy butterflies, 4q < 2^52), and every value read out of a transform is
   reduced to [0, q) by the Shoup product that follows it.  Eight rows a are transformed at once, one per vector lane.
   Layout: H[d][i] = F(g^i, g^(i+d)), stored transposed as Ht[i][d], so F(m u) for u = (g^i, g^(i+d)) is Ht[i + log m][d].
   input: p q w I rootL L n s_1..s_n npos y_1..y_npos, then p lines "re im".
   output: n test-sum residues, then n*npos Bx residues (row-major).
   The derivative pass needs the length-p DFT of each row only at the npos output positions.  They lie in a cyclic window
   y0, y0+1, ..., y0+wd-1 (y0 follows the largest gap between consecutive positions), so its Bluestein convolution has
   length Lw = the least power of two >= p + wd - 1 (Lw <= L, a divisor of L, same moduli and roots).  Same residues.
   With npos = 0 only the test sums are computed (the derivative pass is skipped). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
#include <sys/mman.h>
typedef uint64_t u64; typedef __uint128_t u128;
#define M52 ((1ULL << 52) - 1)
static u64 q, qneg;
static __m512i VQ, VQNEG, VONE, VMASK, V2Q;
static inline u64 mulp(u64 a, u64 b) { return (u64)((u128)a * b % q); }
static u64 powp(u64 a, u64 e) { u64 r = 1 % q; a %= q; while (e) { if (e & 1) r = mulp(r, a); a = mulp(a, a); e >>= 1; } return r; }
static inline u64 mont(u64 a, u64 b) {            /* a, b < q: returns a b 2^-52 mod q in [0, q) */
    u128 t = (u128)a * b; u64 m = ((u64)t * qneg) & M52;
    u64 r = (u64)((t + (u128)m * q) >> 52); return r >= q ? r - q : r;
}
static u64 R2;
static inline u64 tom(u64 a) { return mont(a % q, R2); }
static inline u64 fromm(u64 a) { return mont(a, 1); }
static inline u64 addm(u64 a, u64 b) { u64 s = a + b; return s >= q ? s - q : s; }
static inline __m512i bc(u64 x) { return _mm512_set1_epi64((long long)x); }
static inline __m512i vred(__m512i x) { return _mm512_min_epu64(x, _mm512_sub_epi64(x, VQ)); }   /* x < 2q -> [0, q) */
static inline __m512i vadd(__m512i a, __m512i b) { return vred(_mm512_add_epi64(a, b)); }
static inline __m512i vsub(__m512i a, __m512i b) { return vred(_mm512_add_epi64(a, _mm512_sub_epi64(VQ, b))); }
static inline __m512i vmont(__m512i a, __m512i b) {
    __m512i z = _mm512_setzero_si512();
    __m512i lo = _mm512_madd52lo_epu64(z, a, b), hi = _mm512_madd52hi_epu64(z, a, b);
    __m512i m = _mm512_madd52lo_epu64(z, lo, VQNEG);
    __m512i t = _mm512_madd52hi_epu64(hi, m, VQ);
    t = _mm512_mask_add_epi64(t, _mm512_test_epi64_mask(lo, lo), t, VONE);
    return vred(t);
}
static inline __m512i vshoup(__m512i a, __m512i w, __m512i wp) {   /* a < 2^52, w < q constant, wp = floor(w 2^52 / q) */
    __m512i z = _mm512_setzero_si512();
    __m512i qh = _mm512_madd52hi_epu64(z, a, wp);
    __m512i r = _mm512_sub_epi64(_mm512_madd52lo_epu64(z, a, w), _mm512_madd52lo_epu64(z, qh, VQ));
    return vred(_mm512_and_si512(r, VMASK));
}
static inline __m512i vred2(__m512i x) { return _mm512_min_epu64(x, _mm512_sub_epi64(x, V2Q)); }   /* x < 4q -> [0, 2q) */
static inline __m512i vshoup2(__m512i a, __m512i w, __m512i wp) {  /* a < 2^52: a w mod q in [0, 2q) (Shoup, no final correction) */
    __m512i z = _mm512_setzero_si512();
    __m512i qh = _mm512_madd52hi_epu64(z, a, wp);
    __m512i r = _mm512_sub_epi64(_mm512_madd52lo_epu64(z, a, w), _mm512_madd52lo_epu64(z, qh, VQ));
    return _mm512_and_si512(r, VMASK);
}
static inline u64 sp(u64 w) { return (u64)(((u128)w << 52) / q); }
static long P, P1, P8, P18, Lg;
static u64 *TF, *TFp, *TI, *TIp, *Bf, *Bfp, *zp, *zpp, *cy, *cyp;
static __m512i *A;
#ifndef BLK
#define BLK 256
#endif
/* Radix-2 transforms, cache-blocked: stages whose butterflies span more than BLK vectors run over the whole array;
   the remaining stages run block by block (each block of BLK vectors stays in L1).  Same butterflies, same order of
   operations on each element, so the same residues. */
static inline void dif_stage(long len, long lo, long hi) {
    long h = len >> 1; const u64 *w = TF + h, *wp = TFp + h;
    for (long i = lo; i < hi; i += len)
        for (long k = 0; k < h; k++) {
            __m512i u = A[i + k], v = A[i + k + h];
            A[i + k] = vred2(_mm512_add_epi64(u, v)); A[i + k + h] = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(u, V2Q), v), bc(w[k]), bc(wp[k]));
        }
}
static inline void dit_stage(long len, long lo, long hi) {
    long h = len >> 1; const u64 *w = TI + h, *wp = TIp + h;
    for (long i = lo; i < hi; i += len)
        for (long k = 0; k < h; k++) {
            __m512i u = A[i + k], v = vshoup2(A[i + k + h], bc(w[k]), bc(wp[k]));
            A[i + k] = vred2(_mm512_add_epi64(u, v)); A[i + k + h] = vred2(_mm512_sub_epi64(_mm512_add_epi64(u, V2Q), v));
        }
}
/* two stages (len, len/2) in one pass over memory */
static inline void dif_stage2(long len, long lo, long hi) {
    long h = len >> 1, f = len >> 2; const u64 *w = TF + h, *wp = TFp + h, *v2 = TF + f, *v2p = TFp + f;
    for (long i = lo; i < hi; i += len)
        for (long k = 0; k < f; k++) {
            __m512i x0 = A[i + k], x1 = A[i + k + f], x2 = A[i + k + h], x3 = A[i + k + h + f];
            __m512i y0 = vred2(_mm512_add_epi64(x0, x2)), y2 = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(x0, V2Q), x2), bc(w[k]), bc(wp[k]));
            __m512i y1 = vred2(_mm512_add_epi64(x1, x3)), y3 = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(x1, V2Q), x3), bc(w[k + f]), bc(wp[k + f]));
            __m512i W = bc(v2[k]), Wp = bc(v2p[k]);
            A[i + k] = vred2(_mm512_add_epi64(y0, y1)); A[i + k + f] = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(y0, V2Q), y1), W, Wp);
            A[i + k + h] = vred2(_mm512_add_epi64(y2, y3)); A[i + k + h + f] = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(y2, V2Q), y3), W, Wp);
        }
}
static inline void dit_stage2(long len, long lo, long hi) {          /* stages len/2 then len, in one pass */
    long h = len >> 1, f = len >> 2; const u64 *w = TI + h, *wp = TIp + h, *v2 = TI + f, *v2p = TIp + f;
    for (long i = lo; i < hi; i += len)
        for (long k = 0; k < f; k++) {
            __m512i W = bc(v2[k]), Wp = bc(v2p[k]);
            __m512i x0 = A[i + k], x1 = vshoup2(A[i + k + f], W, Wp), x2 = A[i + k + h], x3 = vshoup2(A[i + k + h + f], W, Wp);
            __m512i y0 = vred2(_mm512_add_epi64(x0, x1)), y1 = vred2(_mm512_sub_epi64(_mm512_add_epi64(x0, V2Q), x1));
            __m512i y2 = vred2(_mm512_add_epi64(x2, x3)), y3 = vred2(_mm512_sub_epi64(_mm512_add_epi64(x2, V2Q), x3));
            y2 = vshoup2(y2, bc(w[k]), bc(wp[k])); y3 = vshoup2(y3, bc(w[k + f]), bc(wp[k + f]));
            A[i + k] = vred2(_mm512_add_epi64(y0, y2)); A[i + k + h] = vred2(_mm512_sub_epi64(_mm512_add_epi64(y0, V2Q), y2));
            A[i + k + f] = vred2(_mm512_add_epi64(y1, y3)); A[i + k + h + f] = vred2(_mm512_sub_epi64(_mm512_add_epi64(y1, V2Q), y3));
        }
}
/* stages 4 and 2 (forward) and 2 and 4 (inverse): the only twiddle besides 1 is the root of order 4 */
static inline void dif_last2(long lo, long hi) {
    __m512i W = bc(TF[3]), Wp = bc(TFp[3]);
    for (long i = lo; i < hi; i += 4) {
        __m512i x0 = A[i], x1 = A[i + 1], x2 = A[i + 2], x3 = A[i + 3];
        __m512i y0 = vred2(_mm512_add_epi64(x0, x2)), y2 = vred2(_mm512_sub_epi64(_mm512_add_epi64(x0, V2Q), x2));
        __m512i y1 = vred2(_mm512_add_epi64(x1, x3)), y3 = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(x1, V2Q), x3), W, Wp);
        A[i] = vred2(_mm512_add_epi64(y0, y1)); A[i + 1] = vred2(_mm512_sub_epi64(_mm512_add_epi64(y0, V2Q), y1));
        A[i + 2] = vred2(_mm512_add_epi64(y2, y3)); A[i + 3] = vred2(_mm512_sub_epi64(_mm512_add_epi64(y2, V2Q), y3));
    }
}
static inline void dit_first2(long lo, long hi) {
    __m512i W = bc(TI[3]), Wp = bc(TIp[3]);
    for (long i = lo; i < hi; i += 4) {
        __m512i x0 = A[i], x1 = A[i + 1], x2 = A[i + 2], x3 = A[i + 3];
        __m512i y0 = vred2(_mm512_add_epi64(x0, x1)), y1 = vred2(_mm512_sub_epi64(_mm512_add_epi64(x0, V2Q), x1));
        __m512i y2 = vred2(_mm512_add_epi64(x2, x3)), y3 = vshoup2(_mm512_sub_epi64(_mm512_add_epi64(x2, V2Q), x3), W, Wp);
        A[i] = vred2(_mm512_add_epi64(y0, y2)); A[i + 2] = vred2(_mm512_sub_epi64(_mm512_add_epi64(y0, V2Q), y2));
        A[i + 1] = vred2(_mm512_add_epi64(y1, y3)); A[i + 3] = vred2(_mm512_sub_epi64(_mm512_add_epi64(y1, V2Q), y3));
    }
}
/* cyclic convolution with the kernel Bf: the large stages run over the whole array (two at a time); the small stages of
   the forward transform, the pointwise product and the small stages of the inverse run block by block in L1 cache */
static void conv(void) {
    long len = Lg, big = 0;
    while (len > BLK) { len >>= 1; big++; }
    long l = Lg;
    for (long t = big; t >= 2; t -= 2, l >>= 2) dif_stage2(l, 0, Lg);
    if (big & 1) { dif_stage(l, 0, Lg); l >>= 1; }
    for (long b0 = 0; b0 < Lg; b0 += len) {
        long m = len;
        for (; m >= 16; m >>= 2) dif_stage2(m, b0, b0 + len);
        if (m == 8) { dif_stage(8, b0, b0 + len); m = 4; }
        if (m == 4) dif_last2(b0, b0 + len); else if (m == 2) dif_stage(2, b0, b0 + len);
        for (long i = b0; i < b0 + len; i++) A[i] = vshoup(A[i], bc(Bf[i]), bc(Bfp[i]));
        m = 2;
        if (len >= 4) { dit_first2(b0, b0 + len); m = 8; }
        int r = 0; for (long t = len / (m / 2); t > 1; t >>= 1) r++;                    /* stages left in the block */
        if (r & 1) { dit_stage(m, b0, b0 + len); m <<= 1; }
        for (; m < len; m <<= 2) dit_stage2(2 * m, b0, b0 + len);
    }
    l = 2 * len;
    if (big & 1) { dit_stage(l, 0, Lg); l <<= 1; }
    for (long t = big - (big & 1); t >= 2; t -= 2, l <<= 2) dit_stage2(2 * l, 0, Lg);
}
static void dif_plain(u64 *a) {
    for (long len = Lg; len >= 2; len >>= 1) { long h = len >> 1;
        for (long i = 0; i < Lg; i += len) for (long k = 0; k < h; k++) {
            u64 u = a[i + k], v = a[i + k + h]; a[i + k] = addm(u, v); a[i + k + h] = mulp(addm(u, q - v), TF[h + k]); } }
}
static inline u64 lane(__m512i v, int l) { u64 t[8]; _mm512_storeu_si512(t, v); return t[l]; }
static inline u64 hsum(__m512i v) { u64 t[8], s = 0; _mm512_storeu_si512(t, v); for (int l = 0; l < 8; l++) s = addm(s, t[l]); return s; }
int main(void) {
    long long p; unsigned long long Q, W, I, RL; long L; int n, np;
    if (scanf("%lld %llu %llu %llu %llu %ld %d", &p, &Q, &W, &I, &RL, &L, &n) != 7) return 1;
    q = Q; if (q >= (1ULL << 50)) { fprintf(stderr, "q too large\n"); return 2; }
    P = p; P1 = p - 1; Lg = L; P8 = (p + 7) / 8 * 8; P18 = (P1 + 7) / 8 * 8;
    u64 inv = q; for (int i = 0; i < 6; i++) inv *= 2 - q * inv; qneg = (0 - inv) & M52;
    R2 = powp(2, 104);
    VQ = bc(q); V2Q = bc(2 * q); VQNEG = bc(qneg); VONE = bc(1); VMASK = bc(M52);
    long long *S = malloc(n * sizeof *S); for (int k = 0; k < n; k++) if (scanf("%lld", &S[k]) != 1) return 1;
    if (scanf("%d", &np) != 1) return 1;
    long long *Y = malloc((np + 1) * sizeof *Y); for (int k = 0; k < np; k++) if (scanf("%lld", &Y[k]) != 1) return 1;
    u64 *X = malloc(p * 8), *Xc = malloc(p * 8); u64 Im = tom(I);
    for (long long j = 0; j < p; j++) {
        long long re, im; if (scanf("%lld %lld", &re, &im) != 2) return 1;
        u64 r = tom((u64)(re % (long long)q + (long long)q)), m = mont(tom((u64)(im % (long long)q + (long long)q)), Im);
        X[j] = addm(r, m); Xc[j] = addm(r, q - m);
    }
    /* multiplicative structure of F_p */
    long long g = 2;
    for (;; g++) { int ok = 1; long long e = 1; for (long long k = 1; k < p - 1; k++) { e = e * g % p; if (e == 1) { ok = 0; break; } } if (ok) break; }
    long *E = malloc(P1 * sizeof *E), *Lo = malloc(p * sizeof *Lo); { long long e = 1; for (long i = 0; i < P1; i++) { E[i] = (long)e; Lo[e] = i; e = e * g % p; } } Lo[0] = -1;
    /* constants */
    u64 w = W % q, h2 = (p + 1) / 2, z = powp(w, h2);
    zp = malloc(p * 8); zpp = malloc(p * 8); u64 *zinv = malloc(p * 8);
    for (long long d = 0; d < p; d++) { zp[d] = powp(z, d * d % p); zpp[d] = sp(zp[d]); zinv[d] = powp(z, (p - d * d % p) % p); }
    u64 rl = RL % q, irl = powp(rl, L - 1);
    TF = malloc(L * 8); TFp = malloc(L * 8); TI = malloc(L * 8); TIp = malloc(L * 8);
    for (long h = 1; h < L; h <<= 1) {
        u64 r = powp(rl, L / (2 * h)), ri = powp(irl, L / (2 * h)); TF[h] = 1; TI[h] = 1;
        for (long k = 1; k < h; k++) { TF[h + k] = mulp(TF[h + k - 1], r); TI[h + k] = mulp(TI[h + k - 1], ri); }
        for (long k = 0; k < h; k++) { TFp[h + k] = sp(TF[h + k]); TIp[h + k] = sp(TI[h + k]); }
    }
    Bf = calloc(L, 8); Bfp = malloc(L * 8);
    for (long long d = 0; d < p; d++) { Bf[d] = zinv[d]; if (d) Bf[L - d] = zinv[d]; }
    dif_plain(Bf); for (long i = 0; i < L; i++) Bfp[i] = sp(Bf[i]);
    u64 Linv = powp(L % q, q - 2); cy = malloc(p * 8); cyp = malloc(p * 8);
    for (long long y = 0; y < p; y++) { cy[y] = mulp(Linv, zp[y]); cyp[y] = sp(cy[y]); }
    u64 *wh = malloc(p * 8); for (long long k = 0; k < p; k++) wh[k] = tom(powp(w, k * h2 % p));     /* Montgomery */
    A = aligned_alloc(64, L * sizeof(__m512i));
    __m512i LANES = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0), VP = bc(p), VP1 = bc(P1);
    /* F table, 8 rows at a time */
    u64 *F = aligned_alloc(64, (size_t)p * P8 * 8); memset(F, 0, (size_t)p * P8 * 8);
    for (long a0 = 0; a0 < p; a0 += 8) {
        __m512i av = _mm512_add_epi64(bc(a0), LANES); __mmask8 valid = _mm512_cmplt_epu64_mask(av, VP);
        av = _mm512_mask_blend_epi64(valid, bc(0), av);
        __m512i idx = av;                                          /* (x + a) mod p */
        for (long x = 0; x < p; x++) {
            __m512i v = vmont(_mm512_i64gather_epi64(idx, (const void *)Xc, 8), bc(X[x]));
            A[x] = _mm512_maskz_mov_epi64(valid, vshoup(v, bc(zp[x]), bc(zpp[x])));
            idx = _mm512_add_epi64(idx, VONE); idx = _mm512_min_epu64(idx, _mm512_sub_epi64(idx, VP));
        }
        for (long x = p; x < Lg; x++) A[x] = _mm512_setzero_si512();
        conv();
        __m512i ab = _mm512_setzero_si512();                         /* a b mod p */
        for (long b = 0; b < p; b++) {
            __m512i o = vshoup(A[b], bc(cy[b]), bc(cyp[b]));
            o = vmont(o, _mm512_i64gather_epi64(ab, (const void *)wh, 8));
            u64 t[8]; _mm512_storeu_si512(t, o);
            for (int l = 0; l < 8; l++) if (a0 + l < p) F[(a0 + l) * P8 + b] = t[l];
            ab = _mm512_add_epi64(ab, av); ab = _mm512_min_epu64(ab, _mm512_sub_epi64(ab, VP));
        }
    }
    u64 f00 = F[0], *r0 = malloc(P1 * 8), *c0 = malloc(P1 * 8);
    for (long i = 0; i < P1; i++) { r0[i] = F[E[i]]; c0[i] = F[E[i] * P8]; }
    u64 *Ht = aligned_alloc(64, (size_t)P1 * P18 * 8); memset(Ht, 0, (size_t)P1 * P18 * 8);
    for (long i = 0; i < P1; i++) { const u64 *Fr = F + E[i] * P8; for (long d = 0; d < P1; d++) Ht[i * P18 + d] = Fr[E[(i + d) % P1]]; }
    /* per class */
    /* derivative pass: Bluestein over the window of output positions only */
    long y0 = np > 0 ? Y[0] : 0, wd = p, gapmax = 0;
    for (int c = 0; c < np; c++) { long nx = c + 1 < np ? Y[c + 1] : Y[0] + p, gp = nx - Y[c]; if (gp > gapmax) { gapmax = gp; y0 = nx % p; } }
    if (np > 0) wd = p - gapmax + 1;
    long Lw = 1; while (Lw < p + wd - 1) Lw <<= 1;
    if (Lw > L) { fprintf(stderr, "window\n"); return 3; }
    Lg = Lw; memset(Bf, 0, L * 8);
    for (long jj = -(p - 1); jj < wd; jj++) Bf[(jj + Lw) % Lw] = zinv[((y0 + jj) % p + p) % p];
    dif_plain(Bf); for (long i = 0; i < Lw; i++) Bfp[i] = sp(Bf[i]);
    u64 Lwinv = powp(Lw % q, q - 2);
    long *O = malloc((np + 1) * sizeof *O); u64 *cw = malloc((np + 1) * 8), *cwp = malloc((np + 1) * 8);
    for (int c = 0; c < np; c++) { O[c] = ((Y[c] - y0) % p + p) % p; cw[c] = mulp(Lwinv, zp[Y[c]]); cwp[c] = sp(cw[c]); }
    u64 *buf = aligned_alloc(64, 8 * P18 * 8); __m512i *acc = aligned_alloc(64, (np + 1) * sizeof(__m512i));
    u64 *bx = malloc((size_t)n * np * 8);
    for (int k = 0; k < n; k++) {
        long long s = S[k], t = ((-1 - s) % p + p) % p;
        long sg = Lo[s], tg = Lo[t];
        /* test sum */
        u64 tot = mont(mont(f00, f00), f00);
        for (long i = 0; i < P1; i++) {
            tot = addm(tot, mont(mont(r0[i], r0[(i + sg) % P1]), r0[(i + tg) % P1]));
            tot = addm(tot, mont(mont(c0[i], c0[(i + sg) % P1]), c0[(i + tg) % P1]));
        }
        __m512i vt = _mm512_setzero_si512();
        for (long i = 0; i < P1; i++) {
            const u64 *h0 = Ht + i * P18, *h1 = Ht + ((i + sg) % P1) * P18, *h2r = Ht + ((i + tg) % P1) * P18;
            for (long d = 0; d < P18; d += 8)
                vt = vadd(vt, vmont(vmont(_mm512_load_si512(h0 + d), _mm512_load_si512(h1 + d)), _mm512_load_si512(h2r + d)));
        }
        tot = addm(tot, hsum(vt));
        printf("%llu\n", (unsigned long long)fromm(tot));
        if (np == 0) continue;                                   /* test sums only */
        /* gradient: pairs (m1, m2) */
        long long si = powp(s, p - 2) % p, ti = 0; { long long r = 1, b = t, e = p - 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } ti = r; }
        { long long r = 1, b = s, e = p - 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } si = r; }
        long long m1[3] = {s, si, ti}, m2[3] = {t, t * si % p, s * ti % p};
        long s1[3], s2[3]; for (int e = 0; e < 3; e++) { s1[e] = Lo[m1[e]]; s2[e] = Lo[m2[e]]; }
        for (int c = 0; c < np; c++) acc[c] = _mm512_setzero_si512();
        /* row a = 0, lane 0 only */
        for (long b = 0; b < p; b++) {
            u64 mv = 0;
            for (int e = 0; e < 3; e++) mv = addm(mv, mont(F[m1[e] * b % p], F[m2[e] * b % p]));
            A[b] = _mm512_set_epi64(0, 0, 0, 0, 0, 0, 0, (long long)mulp(mv, zp[b]));
        }
        for (long x = p; x < Lg; x++) A[x] = _mm512_setzero_si512();
        conv();
        for (int c = 0; c < np; c++) {
            u64 o = lane(vshoup(A[O[c]], bc(cw[c]), bc(cwp[c])), 0);
            acc[c] = _mm512_mask_mov_epi64(acc[c], 1, bc(addm(lane(acc[c], 0), mont(o, Xc[Y[c]]))));
        }
        /* rows a = g^i, eight at a time */
        for (long i0 = 0; i0 < P1; i0 += 8) {
            __m512i iv = _mm512_add_epi64(bc(i0), LANES); __mmask8 valid = _mm512_cmplt_epu64_mask(iv, VP1);
            iv = _mm512_mask_blend_epi64(valid, bc(0), iv);
            u64 il[8], al[8]; _mm512_storeu_si512(il, iv);
            for (int l = 0; l < 8; l++) al[l] = E[il[l]];
            __m512i av = _mm512_loadu_si512(al);
            u64 mc0[8];
            for (int l = 0; l < 8; l++) {
                long i = il[l]; u64 *row = buf + l * P18; u64 cc = 0;
                /* row of M = sum of three products; the products are added before one Montgomery reduction:
                   (3 q^2 + 2^52 q) / 2^52 < 2q because q < 2^50 */
                const u64 *ha[3], *hb[3];
                for (int e = 0; e < 3; e++) {
                    ha[e] = Ht + ((i + s1[e]) % P1) * P18; hb[e] = Ht + ((i + s2[e]) % P1) * P18;
                    cc = addm(cc, mont(c0[(i + s1[e]) % P1], c0[(i + s2[e]) % P1]));
                }
                for (long d = 0; d < P18; d += 8) {
                    __m512i lo = _mm512_setzero_si512(), hi = lo;
                    for (int e = 0; e < 3; e++) {
                        __m512i x = _mm512_load_si512(ha[e] + d), y = _mm512_load_si512(hb[e] + d);
                        lo = _mm512_madd52lo_epu64(lo, x, y); hi = _mm512_madd52hi_epu64(hi, x, y);
                    }
                    __m512i m = _mm512_madd52lo_epu64(_mm512_setzero_si512(), lo, VQNEG);
                    lo = _mm512_madd52lo_epu64(lo, m, VQ);                         /* multiple of 2^52 */
                    hi = _mm512_add_epi64(_mm512_madd52hi_epu64(hi, m, VQ), _mm512_srli_epi64(lo, 52));
                    _mm512_store_si512(row + d, vred(hi));
                }
                mc0[l] = cc;
            }
            A[0] = _mm512_maskz_loadu_epi64(valid, mc0);                 /* b = 0: w^0 = 1, chirp 1 */
            __m512i rowoff = _mm512_mullo_epi64(LANES, bc(P18));
            __m512i ab = av;                                              /* a b mod p at b = 1 */
            for (long b = 1; b < p; b++) {
                __m512i dl = _mm512_sub_epi64(_mm512_add_epi64(bc(Lo[b]), VP1), iv);
                dl = _mm512_min_epu64(dl, _mm512_sub_epi64(dl, VP1));
                __m512i mv = _mm512_i64gather_epi64(_mm512_add_epi64(rowoff, dl), (const void *)buf, 8);
                mv = vmont(mv, _mm512_i64gather_epi64(ab, (const void *)wh, 8));
                A[b] = _mm512_maskz_mov_epi64(valid, vshoup(mv, bc(zp[b]), bc(zpp[b])));
                ab = _mm512_add_epi64(ab, av); ab = _mm512_min_epu64(ab, _mm512_sub_epi64(ab, VP));
            }
            for (long x = p; x < Lg; x++) A[x] = _mm512_setzero_si512();
            conv();
            for (int c = 0; c < np; c++) {
                long y = Y[c];
                __m512i o = vshoup(A[O[c]], bc(cw[c]), bc(cwp[c]));
                __m512i xi = _mm512_add_epi64(av, bc(y)); xi = _mm512_min_epu64(xi, _mm512_sub_epi64(xi, VP));
                acc[c] = vadd(acc[c], vmont(o, _mm512_i64gather_epi64(xi, (const void *)Xc, 8)));
            }
        }
        for (int c = 0; c < np; c++) bx[(size_t)k * np + c] = fromm(hsum(acc[c]));
    }
    for (size_t k = 0; k < (size_t)n * np; k++) printf("%llu\n", (unsigned long long)bx[k]);
    return 0;
}
