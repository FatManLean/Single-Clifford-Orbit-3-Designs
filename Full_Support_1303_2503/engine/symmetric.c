/* Even-center exact replay kernel. Adapted from FatManLean exactV.c (Apache 2.0).
   The IFMA transforms and initial table use the original arithmetic.
   Each derivative transform handles eight ratio classes and one shift.
   Output in binary: n values, then two n-by-npos derivative arrays, +I and -I.
   Requires the Python input checks and an even center. */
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
    for(long j=1;j<p;j++) if(X[j]!=X[p-j] || Xc[j]!=Xc[p-j]) return 7;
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
    __m512i LANES = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0), VP = bc(p);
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
    /* Half of the shifts suffice. Only one lift is needed for a real value. */
    const long h=P1/2;
    u64 *result=calloc(n+2*(size_t)n*np,8);
    long *ld=calloc(6*(n+8),sizeof(long));
    for(int k=0;k<n;k++) {
        long s=S[k],t=P1-s;
        long sg=Lo[s],tg=Lo[t];
        long *r=ld+6*k;
        r[0]=sg;r[1]=tg;r[2]=(P1-sg)%P1;r[3]=(tg+P1-sg)%P1;
        r[4]=(P1-tg)%P1;r[5]=(sg+P1-tg)%P1;
        u64 total=mont(mont(f00,f00),f00);
        for(long i=0;i<P1;i++) {
            total=addm(total,mont(mont(r0[i],r0[(i+sg)%P1]),r0[(i+tg)%P1]));
            total=addm(total,mont(mont(c0[i],c0[(i+sg)%P1]),c0[(i+tg)%P1]));
        }
        __m512i vt=bc(0);
        for(long i=0;i<h;i++){
            const u64 *x=Ht+i*P18,*y=Ht+((i+sg)%h)*P18,*z1=Ht+((i+tg)%h)*P18;
            for(long d=0;d<P18;d+=8)
                vt=vadd(vt,vmont(vmont(_mm512_load_si512(x+d),_mm512_load_si512(y+d)),_mm512_load_si512(z1+d)));
        }
        u64 partial=hsum(vt);
        result[k]=fromm(addm(total,addm(partial,partial)));
    }
    if(!np){return fwrite(result,8,n,stdout)==(size_t)n ? 0:9;}
    free(F);
    /* Use cyclic length N plus a small correction for the omitted lags, if cheaper. */
    long N=L,tail=0,T=1;
    long missing=2*p-1-L/2;
    while(T<2*missing-1) T*=2;
    if(T<=L/4){N=L/2;tail=missing;}
    u64 *normal=Bf,*normalp=Bfp,*extra=NULL,*extrap=NULL;
    __m512i *mainbuf=A,*tiny=NULL;
    Lg=N; memset(normal,0,L*8);
    for(long d=1-p+tail;d<p;d++)normal[(d+N)%N]=zinv[labs(d)];
    dif_plain(normal);
    u64 ninv=powp(N,q-2);
    for(long j=0;j<N;j++){normal[j]=mulp(normal[j],ninv);normalp[j]=sp(normal[j]);}
    if(tail){
        tiny=aligned_alloc(64,64*T);extra=calloc(T,8);extrap=calloc(T,8);
        for(long j=0;j<tail;j++) extra[j]=addm(zinv[p-1-j],q-zinv[N-p+1+j]);
        Lg=T;dif_plain(extra);
        u64 tinv=powp(T,q-2);
        for(long j=0;j<T;j++){extra[j]=mulp(extra[j],tinv);extrap[j]=sp(extra[j]);}
    }
    u64 *buf=aligned_alloc(64,8*P18*8);
    __m512i strides=_mm512_mullo_epi64(LANES,bc(P18));
    __m512i *ap=aligned_alloc(64,np*64),*am=aligned_alloc(64,np*64);
    /* Compute N_a(k)=sum_b M(a,b)w^(bk). For +I sample at k=±y+a/2,
       for -I at -k. With even X, M(-a,b)=M(a,-b). */
    for(int k=0;k<n;k+=8){
        memset(ap,0,np*64);memset(am,0,np*64);
        for(long i=-1;i<h;i++){
            long a=(i<0?0:E[i]),half=(a*h2)%p;
            if(i<0){
                for(int lane0=0;lane0<8;lane0++){
                    long *r=ld+6*(k+lane0);
                    for(long b=0;b<p;b++){
                        u64 val=0;
                        for(int j=0;j<6;j+=2)
                            val=addm(val,mont(b?r0[(Lo[b]+r[j])%P1]:f00,b?r0[(Lo[b]+r[j+1])%P1]:f00));
                        buf[lane0*P18+(b?Lo[b]:0)]=val;
                    }
                }
                A[0]=bc(addm(mont(f00,f00),addm(mont(f00,f00),mont(f00,f00))));
            } else {
                u64 zero[8];
                for(int l=0;l<8;l++){
                    const long *r=ld+6*(k+l);
                    const u64 *x[6];
                    for(int j=0;j<6;j++)x[j]=Ht+((i+r[j])%h)*P18;
                    u64 z0=0;
                    for(int j=0;j<6;j+=2)z0=addm(z0,mont(c0[(i+r[j])%h],c0[(i+r[j+1])%h]));
                    zero[l]=z0;
                    for(long d=0;d<P18;d+=8){
                        __m512i lo=bc(0),hi=lo;
                        for(int j=0;j<6;j+=2){
                            __m512i u=_mm512_load_si512(x[j]+d),v=_mm512_load_si512(x[j+1]+d);
                            lo=_mm512_madd52lo_epu64(lo,u,v);hi=_mm512_madd52hi_epu64(hi,u,v);
                        }
                        __m512i m=_mm512_madd52lo_epu64(bc(0),lo,VQNEG);
                        lo=_mm512_madd52lo_epu64(lo,m,VQ);
                        hi=_mm512_add_epi64(_mm512_madd52hi_epu64(hi,m,VQ),_mm512_srli_epi64(lo,52));
                        _mm512_store_si512(buf+l*P18+d,vred(hi));
                    }
                }
                A[0]=_mm512_loadu_si512(zero);
            }
            for(long b=1;b<p;b++){
                long d=Lo[b]-(i<0?0:i);if(d<0)d+=P1;
                __m512i u=_mm512_i64gather_epi64(strides,buf+d,8);
                A[b]=vshoup(u,bc(zp[b]),bc(zpp[b]));
            }
            if(tail){
                memcpy(tiny,A+p-tail,tail*64); memset(tiny+tail,0,(T-tail)*64);
                A=tiny;Lg=T;Bf=extra;Bfp=extrap;conv();
                A=mainbuf;
            }
            Lg=N;Bf=normal;Bfp=normalp;
            memset(A+p,0,(N-p)*64);conv();
            for(long j=0;j<tail;j++)
                A[j]=vred2(_mm512_add_epi64(A[j],tiny[tail-1+j]));
            for(int j=0;j<np;j++){
                long y=Y[j];
                __m512i plus=ap[j],minus=am[j];
                for(int side=0;side<1+(i>=0);side++){
                    long py=(side?p-y:y);
                    long index=py+half; if(index>=p)index-=p;
                    long neg=index?p-index:0;
                    long loc=py+a; if(loc>=p)loc-=p;
                    __m512i wv=bc(zp[index]),wp=bc(zpp[index]);
                    plus=vadd(plus,vmont(vshoup(A[index],wv,wp),bc(Xc[loc])));
                    minus=vadd(minus,vmont(vshoup(A[neg],wv,wp),bc(X[loc])));
                }
                ap[j]=plus;am[j]=minus;
            }
        }
        for(int j=0;j<np;j++){
            u64 a1[8],a2[8];
            _mm512_storeu_si512(a1,ap[j]);_mm512_storeu_si512(a2,am[j]);
            for(int l=0;l<8 && k+l<n;l++){
                size_t idx=n+(size_t)(k+l)*np+j;
                result[idx]=fromm(a1[l]);result[idx+(size_t)n*np]=fromm(a2[l]);
            }
        }
    }
    size_t num=n+2*(size_t)n*np;
    return fwrite(result,8,num,stdout)==num ? 0:9;
}
