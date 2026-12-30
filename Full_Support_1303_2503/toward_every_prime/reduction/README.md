# Toward every prime: reduction to one matrix inequality (numerical study)

**Not a proof.** Research notes of 23 December 2026, by Claude (Anthropic) for the FatManLean project, with the certified range updated on 29 December 2026. The [note](Reduction-Note.pdf) states the conditional theorem; this page collects the evidence and the scripts.

## Where things stand

**Main result (item 23).** A conditional theorem for every prime: if one inequality holds for every prime p ≡ 1 (mod 3) above the certified range (p ≥ 5023 now), at the quartic phase or (when p ≢ 1 mod 5) at the quintic phase, then every prime p ≥ 5 has a single-orbit 3-design. The inequality is the affine-invariant Kantorovich condition η·κ_aff ≤ ½. It is weaker than each earlier pair of hypotheses, needs no spectral gap of fixed size, and measures about c/√p in every class (c between 2.4 and 14.2). It is not proved. Item 23 also proves that every line test is a harmonic polynomial.

The earlier items give the two-hypothesis route and the structure behind it:

For p ≡ 7, 19 (mod 24) the Newton–Kantorovich route from the quartic phase now depends on two explicit inequalities. Both are checked numerically far beyond the certified range, and neither is proved. Proved: the step size η ≤ 0.472/√p (Part II, Theorem A), the Weil bound for the circulant part, and the reduction lemma of item 10. Item 20 replaces the curvature inequality by a second-moment quantity and weakens the spectral input to λ_min(WJJᵀW/36) ≥ 0.05; that weak spectral bound is the one genuinely open inequality, besides fixed-moment bookkeeping. Item 21 bounds the curvature quantity by its first and fourth central moments, so the curvature side needs no edge statement. Item 22 carries the route to the other classes: the quintic phase works for every p ≢ 1 (mod 5) and the quartic phase for p ≡ 61 (mod 120); p ≡ 1 (mod 120) is the one class where it fails; item 23 covers it. Also still needed for the route through the core: the moment conditions of item 10 for every p. Moments of order 2 suffice, and their limits now come from exact identities (item 19); the error terms are Deligne-type and are measured, not bounded.

- **(A) Spectral.** The needed statement is λ_min(J_cJ_cᵀ/36) ≥ 0.2 for the full n×n Gram matrix at the quartic phase. In floating point it is at least 0.2458 for all 476 primes of the class in [2539, 20000] (minimum at p = 4111, `gram_scan_all.jsonl`), 0.2558 at 30091 and 0.2547 at 100003; the limit is 0.2546. It now reduces to a one-sided inequality for one clean finite-field matrix (item 10):
  - Let g(y) = #{x : x(x−1)² = y} − 1, and let S = {T : x(x−1)² = 1/T has three roots}, the labels of the ordinary equations.
  - Let K_S be the matrix [κ(T/T′)] for T, T′ ∈ S, with κ(r) = (1/p) Σ_σ χ₂(σ) g(σ) g(σr), and let E multiply by χ₂(T).
  - **Core inequality:** λ_min(I + E·K_S) ≥ 0.22. In floating point it holds for all 725 primes of the class in [2539, 30000]; the minimum is 0.2474, at p = 4111 (`core_scan_all.jsonl`). At the first primes of the class after 10⁵, 2·10⁵, 5·10⁵ and 10⁶ it is 0.2547, 0.2550, 0.2546 and 0.2547 (`core_lanczos.jsonl`). The limit is 1 − √5/3 ≈ 0.2546, the edge of the Wachter law for densities 1/6 and 1/2. In these data the margin is at least 0.027.
  - Given the core inequality, a rigorous lemma plus six explicit moments gives λ_min(G) ≥ 0.205 at each of p = 1303, 2539 and 7759 (`reduction2.py`). A version for every p needs those moments for all p. They are fixed-length character sums of the kind Deligne's theorem handles, but that bookkeeping is not done here.
- **(B) Curvature.** The largest ‖D²F[z,z]‖ over unit horizontal z must stay below about 2.8√p within 2η of the quartic phase. The measured worst case at the quartic phase is about 60 at p ≤ 157 and 70 at p = 409, growing slowly. The isotropic row dominates it. The room is large: at p = 2539 the limit is about 143, and it grows like √p, while the isotropic row stays near 66 through p = 2539 (item 16). A weaker (A) can be traded for a stronger (B): if λ_min(G) ≥ λ, it is enough that κ ≤ 6.36√λ·√p.

Assuming (A) as λ_min ≥ 0.2 and (B) as κ ≤ 2.84√p, Proposition 2 of the full-support note (Kantorovich with η ≤ 0.472/√p from Theorem A) covers every p ≡ 7, 19 (mod 24) with p ≥ 2539. The certificates cover the smaller primes.

## Results

1. **Exact decomposition**, checked to 10⁻¹⁵. On the ordinary labels (all rows except the isotropic and repeated ones) the Gram model is G_S = (2/p)WWᵀ, with W[T, s] = g(s/T) for T ∈ S and s a nonzero square. It splits as G_S = C₁ + E·K_S.
   - C₁ is the circulant formed by the autocorrelation of g. Its multiplier |ĝ(χ)|²/p equals 1, except for χ of order 1, 2 or 3, where it is 1/p.
   - E multiplies by χ₂(T).
   - K_S is the compression of the convolution with κ.

   At p = 1303, λ_min of G_S is 0.2634 and λ_min of the true Gram matrix is 0.2632. On these rows the true Gram matrix equals the model plus an explicit term of rank 2 (item 10).
2. **A circulant model inverts G_S numerically.** Take J∞ = C₁. The inverse of C₁ is explicit by Woodbury, because only four characters are exceptional. The Neumann series for G_S⁻¹ around C₁ converges with ratio ρ = ‖C₁^(−1/2) E K_S C₁^(−1/2)‖. Measured: ρ = 0.846 at p = 1303, 0.849 at 2539, 0.849 at 7759 and 0.851 at 15031. Weil bounds prove λ_min(C₁ on S) ≥ 5/6 − O(1/√p); measured 0.817–0.830. Therefore ρ < 1 would follow from the two-sided bound ‖K_S‖ < 0.80 (measured 0.73–0.75), which is stronger than the one-sided core inequality used in item 10.
3. **Core constant** c(p) = λ_min(WWᵀ)/p, which is half of λ_min(G_S).
   - It lies between 0.1232 and 0.1372 for all 107 primes p ≡ 7, 19 (mod 24) between 2539 and 6000.
   - At larger primes it is 0.1290 (p = 10039), 0.1277 (20023), 0.1279 (30091), 0.1288 (40039) and 0.1270 (50023, with 8336 equations).
   - The limit is (√(5/12) − √(1/12))² = 0.1273. This is the edge of the Wachter law for two projections of densities 1/6 and 1/2.
4. **The multiplier is hypergeometric.**
   - By Hasse–Davenport, the multiplier of the twisted convolution is, up to complex conjugation, χ(16) G(χ²) G(χ³)² / (G(χ)² G(χ⁶)) (checked to 10⁻¹²). This reduces to a unimodular constant times G(χψ₃) G(χψ̄₃) / (G(χψ₆) G(χψ̄₆)), checked to 10⁻¹³ at p = 1303 and 2539 (`hd_check.py`).
   - This is rank 2 with parameters (1/3, 2/3; 1/6, 5/6). These parameters do not interlace on the unit circle, so by the interlacing criterion (Beukers–Heckman, Katz) the monodromy is infinite. There is no finite-cover shortcut.
   - The bottom eigenvectors are delocalized and uncorrelated with χ₂(U) and χ₃(V).
4b. **An involution and a random model.**
   - V = E·K is an exact involution on generic characters: its multiplier pairs χ with χχ₂ and m(χ)·m(χχ₂) = |m(χ)|² = 1.
   - So G_S ≈ 2·P_S Π₊ P_S, where Π₊ = (I + V)/2 is a projection of rank (p − 1)/2. Then λ_min(G_S) ≈ 2cos²θ, where θ is the largest principal angle between ℓ²(S) and the +1 eigenspace of V.
   - Replacing the Gauss-sum phases by independent uniform phases, with the same two exact symmetries (real kernel, involution), reproduces the spectrum (`randmodel.py`). λ_min is 0.250–0.268 against the true 0.264 at p = 2539, and 0.251–0.260 against 0.259 at p = 7759.
   - So (A) amounts to derandomizing a random-matrix edge. For truly independent phases, recent matrix-concentration results (Bandeira–Boedihardjo–van Handel) would likely give the free edge. No derandomization of that kind is known for deterministic Gauss-sum phases.
   - Rigorous part: the circulant C₁ equals I minus (1 − 1/p) times the projection onto the four exceptional characters. The Weil bound for character sums over S then gives λ_min(C₁ on S) ≥ 5/6 − (3√p + 5)/(2(p − 1)): 0.803 at p = 2539, against a measured 0.819.
5. **Curvature.**
   - Each row Hessian has full rank and a spectrum like a random matrix: top eigenvalue about 26 for ordinary rows and 40 for the repeated row (roughly constant in p), and 58–68 for the isotropic row (p = 61–409); median about 10. It is not low-rank plus small.
   - The worst-case κ is about 60 at p = 61–157, 65 at 229 and 70 at 409 (`curv_power.py`), dominated by the isotropic row. It grows slowly, consistent with log p, against the roughly 2√p that is needed.
   - Simple bounds overshoot. Per-row bounds give about 27√n, and the flattening bound ‖Σ_v H_v²‖^(1/2) is 74, 84, 93 and 109 at p = 61, 97, 157 and 229 and still growing. So (B), like (A), needs cancellation across rows, though with a factor √p of room.
6. **The quintic phase is a better starting point.**
   - σ_min ≈ 3.5–3.6 in every class mod 24 (p = 397, 409, 433, 439, 457 and 463). The quartic phase gives 1.0–1.2 for p ≡ 1, 2.6 for p ≡ 13, and 2.9–3.05 for p ≡ 7 and 19.
   - It is a single orbit whenever p ≢ 1 (mod 5).
   - At p = 409 its worst-case curvature is about 58 (`curv_power5.py`), against 70 for the quartic phase, and √p·η is 0.30–0.34.
   - With these measured constants the Newton–Kantorovich ratio κη/σ is about 5.3/√p from the quintic phase, which is below ½ for p ≳ 120. From the quartic phase it is about 6.4/√p for p ≡ 7, 19 (mod 24) and about 30/√p for p ≡ 1 (mod 24). So the quintic phase is the better starting point for any future proof.
   - Its Gram matrix is not a convolution on S (spread/rms ≈ 2.3, against 0 for the quartic phase), so the clean finite-field form exists only for the quartic phase with d = 1.
   - For p ≡ 13 and 1 (mod 24), the individual quartic-class Gram matrix G_c is not a twisted convolution either: the median spread/rms is 0.39–1.39 when grouping by the ratio and characters of order 2, 4 or 12 (`gram_dclass.py`). Only its average over the d classes has the clean structure. For those classes the quintic phase is the natural route when p ≢ 1 (mod 5).
7. **Exact families are exhausted.**
   - Newton's identities give Δ₄ = 4hΔ₃, Δ₅ quadratic in h, Δ₆ cubic in h and Δ₇ quartic in h. Only degrees 3, 4 and 5 lead to monomial Gauss sums.
   - An automated search of 27 structured families at five primes found a collapse only for the cubic and quintic phases with a point change at 0.
   - A second point change always breaks the collapse.
   - Character states (eigenvectors of scaling) have residuals that grow like p (`charstates.py`).
8. **The exact solution near the quartic phase** depends only on x⁴, as symmetry requires. Its spectrum is spread over many modes, with no closed form visible.
9. **Ruled out, with the reason:**
   - Random or smoothed starting points: a perturbation creates as much curvature as conditioning.
   - Borsuk–Ulam and Dold's theorem: they would need an exact averaging identity of small index.
   - Kempf–Ness and moment-map convexity: those moment maps are quadratic, but the design equations are sextic.
   - Restricted invertibility and Kadison–Singer: they select columns, and every row is needed.
   - The resultant-sign degree argument: it needs global control on an n-plane.
   - Continuation along the variety where all line tests are equal: it needs the absence of folds, which is the same spectral input.

10. **Rigorous reduction of (A) to the core inequality** (`reduction.py`, `reduction2.py`).
   - On the ordinary rows the true Gram matrix is G_O = A + Z, where A = I + E·K_S and Z has rank exactly 4 (residual about 2·10⁻¹⁵ at p = 1303 and 2539). Z combines the four exceptional characters (trivial, χ₂ and the two cubic characters) restricted to S and divided by √p, and a further term in the span of 1 and χ₂: entries −4/p outside the block where χ₂ = +1 on both labels, and −4/p² everywhere. Its nonzero eigenvalues are about −0.70, −0.17, −0.16 and +0.04, the same at both primes. This form was found and checked numerically (`zformula.py`, residual below 10⁻¹⁵); it is now proved in [Toward every prime](../../../Every_Prime/Every-Prime.pdf), Part K, Theorem 1. The argument does not need it: it only uses that Z has small rank.
   - Lemma. Let λ < a ≤ λ_min(A), f(x) = 1/(x − λ), and let q be the polynomial of degree 2k that matches f at a and matches f and f′ at nodes x₁, …, x_k > a. Then q − f = −f^(2k+1)(ξ)/(2k+1)! · (x − a) Π(x − x_i)², and f^(2k+1) < 0, so q ≥ f on [a, ∞). Hence Uᵀ(A − λ)⁻¹U ⪯ Uᵀq(A)U, which uses only the moments UᵀA^mU for m ≤ 2k. So λ_min(A − UUᵀ) ≥ λ as soon as λ_max(Uᵀq(A)U) < 1. The same bound on a Schur complement handles the isotropic and repeated rows as a border. Every choice of nodes is valid; they are optimized numerically.
   - Results, as lower bounds for λ_min(G) (true values 0.263, 0.262 and 0.258):

     | p | moments to order 2 | order 4 | order 6 | order 6, if only λ_min(A) ≥ 0.22 were known |
     | --- | --- | --- | --- | --- |
     | 1303 | 0.166 | 0.227 | 0.246 | 0.206 |
     | 2539 | 0.153 | 0.218 | 0.242 | 0.206 |
     | 7759 | 0.151 | 0.215 | 0.236 | 0.205 |
   - So in (A) everything except the core inequality is bookkeeping with explicit vectors.
   - [Reduction-Note.pdf](Reduction-Note.pdf) (4 pages) writes this up as a conditional theorem: the core inequality λ_min(I + E·K_S) ≥ 0.22, the curvature bound κ ≤ 2.84√p, and the moment conditions at a = 0.22 together imply a single-orbit 3-design for every prime p ≡ 7, 19 (mod 24).
11. **Higher-degree monomial phases are useless** (`highdeg.py`). For k = 7, 11, 13 and 17 with gcd(k, p − 1) = 1, at p = 37–79, the phase e(−j^k/p) does not collapse: the number of distinct line-test values is close to n. Its residual is also 10 to 100 times that of the quintic phase, with both signs. A complex point change at 0 does not help. Only degrees 3, 4 and 5 give useful starting points, matching the Newton-identity count in item 7.
12. **The fluctuations of c(p) look arithmetically random.** Over the 107 primes in [2539, 6000], the scaled deviation (c(p) − 0.1273)·n^(2/3) has no correlation beyond noise (|r| ≤ 0.13, noise level 0.19) with χ₃(2), χ₃(3), p mod 24, whether 2 is a square, or a/√p where p = a² + 3b². No hidden arithmetic structure shows up to exploit.
13. **Why the standard rigorous tools stop short of the core inequality.** The trace method bounds ‖K_S‖ by (tr (K_SᵀK_S)^m)^(1/2m) ≈ (n·M_2m)^(1/2m), with M_2m^(1/2m) → 0.745. The core inequality needs about 0.78, so n^(1/2m) ≤ 1.05, that is m of order 10 log p. That is about 80 at p = 10⁴. Each trace is a character sum in about 2m variables. The error term in Deligne's theorem carries a Betti number that grows exponentially in m, and at that m it swamps the main term. Character-sum methods meet the same kind of barrier elsewhere, for example for cliques in Paley graphs. A proof would need a new idea specific to this kernel, such as an exact algebraic identity for V = E·K on functions supported on S.
14. **The curvature column of the full-support note measured two directions only.** The κ column in Section 6 of [Full-Support-Certificates.pdf](../../Full-Support-Certificates.pdf) uses the Newton step and one coordinate (`check_large.py`). Power iteration over all unit horizontal z finds about 60–70 at p ≤ 409, four to five times larger (60 against 14.6 at p = 157). The worst-case ratio κ/σ is then about 20–25 for p ≡ 7, 19 (mod 24), not 4, and with κ ≈ 80 the Kantorovich ratio at p = 9973 would be about 0.1 rather than 0.018. The conclusions still hold (20–25 is below 55, and 0.1 below 0.5). Section 6 was corrected on 23 December 2026.

15. **Fast evaluation at large p** (`core_lanczos.py`, `core_scan.py`, `gram_large.py`, `gram_scan.py`).
   - The core matrix is applied by FFT in log coordinates, so λ_min(I + E·K_S) costs seconds at p = 10⁵ and 8 minutes at p = 10⁶. It agrees with the dense value at p = 7759.
   - The full Gram matrix is applied without forming J. G_O = A + Z uses the formula for Z, and the isotropic and repeated rows come from Part II's Gram identity G = LLᵀ, with ordinary rows represented by U = V = T. At p = 1303 and 2539 all three blocks agree with the closed-form Jacobian to 1.3·10⁻¹⁵ (`gram_large_check2539.jsonl`).
   - λ_min(G) ≥ 0.2458 for every prime of the class in [2539, 20000], never more than 0.005 below λ_min(A). It is 0.2558 at p = 30091 and 0.2547 at p = 100003, where the reduction with a = 0.22 still gives 0.2050 and 0.2047.
16. **The isotropic row's curvature does not grow** (`iso_curv.py`). The top eigenvalue of its Hessian on the horizontal space is 67.8 at p = 409, 65.7 at 439, 66.1 at 1303 and 65.7 at 2539. This row dominates the worst-case curvature at p ≤ 409. The variation of D²F over the Kantorovich ball was not measured.

17. **No clean form for p ≡ 13 (mod 24) either** (`diffstruct.py`). The difference of the two class Gram matrices, G₁ − G₂ on the ordinary rows, is not a twisted convolution ψ(T)ψ′(T′)h(T/T′) for any characters ψ, ψ′ of order dividing 12. The best fit leaves a relative spread of 0.72 at p = 157 and 0.97 at p = 1213. So the reduction of item 10 does not extend to that class as it stands.

18. **A free improvement for (B): down-weight the isotropic equation.** F and WF have the same zeros for W = diag(1, …, 1, β) with weight β on the isotropic row. The Newton step is unchanged, since (WJ)⁺WF = J⁺F. The curvature contributed by that row scales by β. At p = 1303, λ_min(WGW) is 0.2632, 0.2631, 0.2622 and 0.1787 for β = 1, 0.71, 0.5 and 0.35. So β = 1/2 costs almost nothing in (A) and halves the dominant curvature term. At p = 409 the worst-case curvature of WF found by power iteration (`curv_power_w.py`) is 47.7, against 70 for F; the isotropic row then contributes 33.9. Conjecture (B) can be posed for WF instead.

19. **The moment conditions worked out** (`mellin.py`, `ccheck.py`, `repcol.py`, `m1pieces.py`, `m2pieces.py`, `moments_fft.py`, `moments_k1.py`, `limit_check.py`, `reduction_k1_scan.py`; Section 5 of the note).
   - Order 2 suffices. With k = 1 the reduction gives λ_min(G) ≥ 0.119 at a = 0.22, so the curvature constant becomes 2.1 instead of 2.84 (with λ = 0.11). With the actual moments it gives λ_min(G) ≥ 0.1136 at all 218 primes of the class from 2539 to 10000 (`reduction_k1_scan.jsonl`).
   - Exact formulas, checked to 10⁻¹¹:
     - the Mellin transform of g is a Jacobi sum J(ρ, ρ²);
     - 1_S(T) = (1 + χ₂(4T − 27) + 2g(1/T))/6, which is the S₃ decomposition, so Σ_{T∈S} ρ(T) is explicit;
     - the kernel's multiplier is ĝ(χ₂ρ̄)ĝ(ρ)/p;
     - the isotropic coupling column is a combination of order-6 characters with coefficient J(χ₂, χ₃)/p;
     - the repeated column's Mellin transform is a sum of two Gauss-sum monomials.
   - Limits for the normalized order-6 characters e_k on S:
     - e*e → I;
     - e*Ae → I + (2/3)E₀₀ + (χ₃(2)/6)(E₂₄ + conj.);
     - e*A²e → (41/36)I + (5/3)E₀₀ + (χ₃(2)/3)(E₂₄ + conj.).

     Every main term comes from |ĝ|² = p, the Hasse–Davenport product formula, the involution, or the point counts Σg³ = p − 8 and Σg²χ₂(Δ) = p − 5. All agree with the data to 4–6 digits up to p = 3·10⁶. The repeated column's moments are measured: about (1/6, 1/6, 0.191).
   - What remains: the other pieces are sums over one or two characters of products of Jacobi sums. They decay like p^(−1/2), with measured constants of 4–16 in operator norm. With the limiting moments the reduction gives 0.1212. Perturbing the moments by 0.005 still gives about 0.09, but the measured errors are that small only near p = 3·10⁶. So a proof along these lines needs explicit Deligne constants close to the measured ones and a check of every prime below about 3·10⁶. Alternatively, state the core conjecture directly for λ_min(G), which is just as explicit; then no moment conditions are needed.

20. **The curvature conjecture can be replaced, and the spectral input weakened** (`flat.py`, `flat2.py`, `flat3.py`, `hball.py`, `hdump.py`; Section 6 of the note).
   - Apply Kantorovich to MF with M = q(G)^{1/2}, where G = JJᵀ and q is a polynomial with q(x) ≥ 1/x on [a, ∞). Then σ_min(MJ) ≥ 1 whenever λ_min(G) ≥ a, and the Newton step is unchanged. By operator Cauchy–Schwarz the worst-case curvature is at most S_q^{1/2} with S_q = ‖Σ q(G)_{vv′} H_v H_{v′}‖. That is a fixed-order moment quantity, not a supremum over directions.
   - With degree-6 Hermite majorants and the isotropic row weighted ½, the Kantorovich ratio η·S_q^{1/2} (needs ≤ ½) is:
     - at p = 103: 0.402, 0.408 and 0.420 for a = 0.22, 0.10 and 0.05 (in units of G/36);
     - at p = 223: 0.362, 0.367 and 0.377;
     - the exact q = 1/x gives 0.400 and 0.360.

     Without a preconditioner the second-moment bound fails (0.64 and 0.58). At p = 103 it varies by under 1% over the Kantorovich ball.
   - So the worst-case curvature conjecture can be dropped. What remains is one spectral inequality on the full Gram matrix: λ_min(WJJᵀW/36) ≥ 0.05, a fifth of its predicted limit 0.2546. The fixed-moment bookkeeping (S_q over the ball and η) is also still undone; item 21 reduces S_q to two fixed moments.
   - Even the weak bound resists. It concerns one eigenvalue among about p/6. Moment methods need polynomial degree about 0.75 log n to isolate it, and Deligne's error terms grow too fast at that degree. The level spacings of I + E·K_S are those of the Gaussian orthogonal ensemble (mean squared normalized spacing 1.27, the ensemble's value), so no hidden symmetry splits the matrix.

21. **The curvature side reduces to fixed moments** (`frobdev.py`, `frobdev2.py`, `frobdev2.jsonl`, `hgram.py`, `hgram.jsonl`, `hball2.py`; Section 6 of the note).
   - Let 𝒦 = Σ q(G)_{vv′} H_v H_{v′}, of size d = 2p − 2, with mean eigenvalue m = tr 𝒦/d and s₄ = (tr (𝒦 − m)⁴)^(1/4). Then ‖𝒦‖ ≤ m + s₄, and both are fixed-order moments.
   - The resulting bound on the Kantorovich ratio, η(m + s₄)^(1/2), is below ½ at every measured prime, with a = 0.22 and with the weak a = 0.05. Quartic phase, p ≡ 7, 19 (mod 24):

     | p | ratio, a = 0.22 | moment bound, a = 0.22 | moment bound, a = 0.05 | s₄/m |
     | --- | --- | --- | --- | --- |
     | 103 | 0.402 | 0.460 | 0.481 | 1.37 |
     | 223 | 0.363 | 0.434 | 0.452 | 1.09 |
     | 307 | 0.338 | 0.406 | 0.423 | 0.98 |
     | 439 | 0.335 | 0.404 | 0.423 | 0.90 |

   - The eigenvalues of 𝒦/m spread about 2.9/√p around 1, so s₄/m falls like p^(−1/4) and the bound tends to the mean term, about 0.29. The Frobenius norm is not enough: ‖𝒦 − m‖_F/m stays near 4.1.
   - Over the Kantorovich ball both move by at most 2%: at three random points at distance 2η, 0.460–0.462 against 0.458 at the centre (p = 103), and 0.443–0.445 against 0.442 for the quintic phase at p = 193 (`hball2.py`, `hball2.jsonl`).
   - The mean is a moment of G. On the ordinary rows tr(H_vH_{v′}) ≈ αp·δ + β·G_{vv′} + γ with β ≈ −51 and γ ≈ 1240, to relative error about 0.22/p (2.1·10⁻³ at p = 103, 5·10⁻⁴ at p = 439). The diagonal tends to 360p, 1080p and 720p on ordinary, isotropic and repeated rows. Fitted, not derived.

22. **Other residue classes** (`symcheck.py`, `hdump_deg.py`, `gramscan5.py`, `gramscan5.jsonl`, `gramscan4_c1.jsonl`, `gramscan4_c61.jsonl`, `gramscanpoly.py`; Section 8 of the note).
   - Why the quartic phase is weaker for p ≡ 1, 13 (mod 24): it is fixed by j ↦ −j, also by j ↦ ij when p ≡ 1 (mod 4), and also by x ↦ conj x(ζj) with ζ⁴ = −1 when p ≡ 1 (mod 8). The Jacobian vanishes on every direction these maps do not fix (checked to 3·10⁻¹⁵). So it acts on about p, p/2 and p/4 real dimensions against p/6 equations, and λ_min(G) drops from about 0.25 to about 0.15–0.19 and 0.03.
   - The quintic phase e(−j⁵/p), for p ≢ 1 (mod 5), has, among these maps, only the symmetry x ↦ conj x(−j). For all 100 primes p ≡ 1 (mod 3), p ≢ 1 (mod 5) in [157, 1993], λ_min(WGW/36) is between 0.290 and 0.359 and √p·η between 0.290 and 0.336, the same in all four classes mod 24. Ten more such primes from 2017 to 2797 (every fourth) give 0.323–0.348 and 0.307–0.322.
   - Its preconditioned ratio and moment bound (a = 0.22): 0.391 and 0.447 at p = 193, 0.392 and 0.469 at p = 229, 0.398 and 0.476 at p = 313, 0.366 and 0.439 at p = 433. With the weak a = 0.05 the moment bound is 0.472, 0.499, 0.4998 and 0.465, so at the threshold near p = 229–313 and below it at 433. So every p ≢ 1 (mod 5) is covered by the same route, given the weak spectral bound for the quintic Gram matrix.
   - p ≡ 61 (mod 120): the quartic phase, with λ_min between 0.149 and 0.173 for six primes up to 2341. The ratio with q = 1/x is 0.455 at p = 229 (also ≡ 13 mod 24) and 0.445 at p = 421; the moment bound (0.54) should pass from about p ≈ 1500. The spectral input must be near 0.1 here.
   - p ≡ 1 (mod 120) is the gap. The quintic phase has a large residual (√p·η = 11.8 at p = 241). The quartic phase has λ_min about 0.03 (0.027–0.039 at all eight such primes from 241 to 2521), and its preconditioned ratio stays near its mean, 0.8–0.9 (1.11 and 1.22 at p = 193 and 241); no preconditioner of this kind helps, since q = 1/x is optimal. Generic quintics e(−(j⁵ + aj³)/p) and monomials of degree 7–19 have good Gram matrices but √p·η between 2.7 and 4.1. For the two-hypothesis route this class needs the worst-case curvature bound (about 30/√p). Item 23 replaces both hypotheses by one weaker condition, which the quartic phase already meets here at p = 601.

23. **One inequality for every prime** (`kaff.py`, `kaff.jsonl`, `kaff_mf.py`, `kaff_mf.jsonl`, `hball3.py`, `hball3.jsonl`, `harmcheck.py`, `cliffinv.py`, `twistbase.py`, `cubicbase.py`; Section 9 of the note).
   - Let 𝒢 = WJJᵀW at a base point (the quartic or quintic phase; W halves the isotropic row) and κ_aff = sup ‖𝒢^(−1/2) W D²F(x)[z, z]‖ over unit horizontal z and x within 2η of the phase. If 𝒢 is invertible and η·κ_aff ≤ ½, then F has a zero within 2η of the phase. Proof: Proposition 2 of the full-support note applied to 𝒢^(−1/2)WF, whose Jacobian has all singular values 1 and whose Newton step is that of F.
   - **Theorem (conditional).** If η·κ_aff ≤ ½ for every prime p ≡ 1 (mod 3) with p ≥ 5023, at the quartic phase or (when p ≢ 1 mod 5) at the quintic phase, then every prime p ≥ 5 has a single-orbit 3-design. Primes p ≡ 2 (mod 3) are Theorem 1 of PhaseDesigns.pdf, and primes up to 5022 are the certificates. The threshold moves up as certificates are added.
   - This is weaker than every earlier pair of hypotheses: κ_aff ≤ S_q^(1/2) for every admissible q, and κ_aff ≤ κ_W/σ_min(WJ).
   - Measured at the centre by power iteration (√p·η·κ_aff in brackets):
     - quartic phase, p ≡ 7, 19 (mod 24): 0.274, 0.172, 0.148, 0.125 at p = 103, 223, 307, 439 (2.6–2.8);
     - quartic phase, p ≡ 13 (mod 24): 0.239, 0.196 at p = 229, 421 (3.6–4.0);
     - quartic phase, p ≡ 1 (mod 24): 0.802, 0.916, 0.627, 0.563, 0.486 at p = 193, 241, 337, 433, 601 (11.1–14.2). So it already passes at p = 601, which is ≡ 1 (mod 120), the class where no second-moment route works (item 22);
     - quintic phase: 0.314, 0.169, 0.173, 0.165, 0.122, 0.107 at p = 97, 193, 229, 313, 433, 577 (2.4–3.1).
   - At larger primes, with the same iteration done matrix-free (`kaff_mf.py`; it reproduces the values above at p = 103 and 193), quartic phase: 0.045 at p = 3463 (≡ 7 mod 24; 2.6), 0.198 at p = 3529 (≡ 1 mod 24; 11.8) and 0.173 at p = 4201 (≡ 1 mod 120; 11.2). Also 0.073 at p = 1303 (2.6), 0.114 at p = 1021 (≡ 13; 3.6) and 0.343 at p = 1009 (≡ 1 mod 24; 10.9). Here 6√λ_min·κ_aff is between 27.5 and 28.7 (`kaff_mf.jsonl`). All of these primes are now certified, so the ratio has not been measured at any prime the conjecture still concerns. Power iteration bounds κ_aff from below, not from above; at p = 103 a separate implementation with 24 starts found the same largest value, 10.082.
   - In every case with p ≥ 103, 6√λ_min·κ_aff is between 26.6 and 31.0: the worst affine curvature comes from the bottom eigenvalue, with a curvature of about 30 along its eigenvector. So the condition asks only λ_min(𝒢/36) ≳ (10√p·η)²/p, about 8/p, 10/p and 23/p in the three kinds of classes, against measured values near 0.25, 0.15–0.19 and 0.03.
   - Over the Kantorovich ball the ratio changes by at most 1.5% (three random points each at p = 103, the quintic p = 97 and p = 193).
   - **Proved: the line tests are harmonic.** Each F_v is Clifford invariant and has bidegree (3, 3). The Clifford group is a unitary 2-design, so the Fischer decomposition of V_s has no |x|² or |x|⁴ part. The constant part is the Haar average 3p/(p + 2): the identity and the two 3-cycles give p² pairs each in T_v and each transposition gives p. So F_v is harmonic, its horizontal Hessian at a unit vector has trace −36F_v, and ⟨D²F_v, D²F_w⟩ = ½Δ(∇F_v·∇F_w). Checked numerically to 10⁻¹⁰ (trace) and five digits (Bochner); each F_v is invariant under shifts, modulations, chirps, dilations and the Fourier transform to 10⁻¹⁴.
   - Ruled out as base points for the gap class: quartic phases twisted by multiplicative characters of order 2–16 (√p·η 4.7–14.8) and the cubic phase (zero Jacobian on the horizontal space).
   - Still open: the inequality itself. It concerns the bottom of the spectrum of 𝒢 at scale 1/p, so the moment barrier of item 20 applies to it too.

24. **The core kernel is an elliptic-curve Frobenius trace, and the bottom of the spectrum looks generic** (`kappa_ec.py`, `kappa_ec2.py`, `bottom_vec.py`; Section 7 of the note).
   - For r ≠ 1, p·κ(r) = −a_p(E_r) − 1 − χ₂(r), where E_r is the plane cubic w³ − w = r·z³ − z and a_p(E_r) = p + 1 − #E_r(F_p). It holds for every r ≠ 1 at p = 31, 37, 43, 61, 103, 223, 409 and 1009. A proof sketch is in the note; the full proof, with the diagonal value p·κ(1) = −2 − χ₂(3), is Part K, Theorem 2, of [Toward every prime](../../../Every_Prime/Every-Prime.pdf).
   - So the core inequality says: for every f supported on S, Σ χ₂(T) f(T) f(T′) a_p(E_{T/T′}) ≤ 0.78·p·‖f‖², up to rank-two terms and an O(1/p) diagonal.
   - The bottom eigenvector of I + E·K_S looks like a random vector: participation ratio 2.8–3.0 (3 for a Gaussian vector), equal weight on square and non-square labels, no correlation above noise with χ₂, χ₃, χ₆ or log T. The lowest spacings are of order n^(−2/3), as at a random-matrix edge. Checked at p = 2539, 2551, 4111 and 6007.
   - This was a direct attempt to prove the spectral bound behind Conjecture 14 (23 December 2026). It did not succeed. What it shows is that the needed bound is an edge statement for a matrix of elliptic-curve Frobenius traces restricted to a set, with no visible structure at the edge.

25. **Continued in [PhaseDesigns](../../../PhaseDesigns.pdf), Part III, and [Toward every prime](../../../Every_Prime/README.md) (29 December 2026, by ChatGPT, OpenAI).** Section 10 of the note lists what bears on the items above:
   - the average Ḡ of the class Gram matrices is positive definite for every p ≡ 1 (mod 3), so G itself is invertible for every p ≡ 7, 19 (mod 24);
   - λ_min(A) ≥ 0.22, with the repeated row included, implies λ_min(Ḡ) > 0.013 for p ≥ 4297 with no moment conditions (compare items 10 and 19);
   - several sufficient tests at a corrected state replace the condition at the phase;
   - for p ≡ 7, 19 (mod 24) an explicit correction without a matrix inverse has a linear error bounded at every p ≥ 5011;
   - Part K proves the formula for Z of item 10 and the kernel identity of item 24, and turns the remaining test at the corrected state into the core inequality, a six-column moment test and a fourth-power bound on the change in the derivative.
   - Part L proposes a proof that the spectrum of A follows the free compression law with edges 1 ± √5/3, the limit seen in item 24, and derives the moment conditions of item 10 for p ≥ 4·10¹⁴. Its geometric steps await specialist review, and it says nothing about the lowest eigenvalue.

   None of this proves the inequality of item 23 or the universal statement.

## Files

| File | Contents |
| --- | --- |
| `kcomp.py`, `neumann_c1.py`, `randmodel.py`, `blockcheck.py`, `neumann_large.jsonl` | The decomposition G_S = C₁ + E·K_S, the norm of K_S, the Neumann ratio ρ and the random-phase model |
| `coreineq.py`, `coreineq_fft.py`, `core_scan_2539_6000.jsonl` | The constant c(p), up to p = 50023 |
| `core_lanczos.py`, `core_scan.py`, `core_scan_all.jsonl`, `core_lanczos.jsonl` | The core inequality for every prime of the class to 30000, and up to 10⁶ |
| `gram_large.py`, `gram_scan.py`, `gram_large.jsonl`, `gram_scan_all.jsonl` | The full Gram matrix at large p without forming J |
| `iso_curv.py`, `iso_curv.jsonl`, `curv_power_w.py` | Curvature of the isotropic row; worst case with that row down-weighted |
| `hd_check.py` | The Gauss-sum multiplier, its hypergeometric form and the eigenvector structure |
| `curv.py`, `curv2.py`, `hessspec.py`, `curv_power.py` | Curvature: worst-case κ, row norms, flattening, Hessian spectra |
| `basejac.py`, `gram5.py`, `quintic_gram_struct.py`, `curv_power5.py`, `gram_dclass.py` | Quartic versus quintic starting points |
| `reduction.py`, `reduction2.py`, `reduction2.jsonl`, `resid.py`, `zformula.py`, `Reduction-Note.tex` | Rigorous reduction of (A) to the core inequality |
| `diffstruct.py` | Class difference for p ≡ 13 (mod 24) |
| `flat.py`, `flat2.py`, `flat3.py`, `hball.py`, `hdump.py` | The second-moment curvature bound with a polynomial preconditioner (item 20); `hdump.py` writes large `hd_<p>.npz` files that the others read |
| `frobdev.py`, `frobdev2.py`, `frobdev2.jsonl`, `hgram.py`, `hgram.jsonl`, `hball2.py`, `hball2.jsonl` | The fixed-moment bound for the curvature quantity and the Hessian Gram structure (item 21) |
| `kappa_ec.py`, `kappa_ec2.py`, `bottom_vec.py` | The kernel as an elliptic-curve Frobenius trace; structure of the bottom eigenvector (item 24) |
| `kaff.py`, `kaff.jsonl`, `kaff_mf.py`, `wgrad.c`, `kaff_mf.jsonl`, `hball3.py`, `hball3.jsonl`, `harmcheck.py`, `cliffinv.py`, `twistbase.py`, `cubicbase.py` | The single inequality: affine-invariant curvature, its variation over the ball, harmonicity and Clifford invariance of the line tests, base points ruled out for p ≡ 1 (mod 120) (item 23) |
| `symcheck.py`, `hdump_deg.py`, `gramscan5.py`, `gramscan5.jsonl`, `gramscan4_c1.jsonl`, `gramscan4_c61.jsonl`, `gramscanpoly.py` | Other residue classes: symmetry, the quintic phase, the quartic phase for p ≡ 1 and 61 (mod 120), other polynomial phases (item 22) |
| `mellin.py`, `ccheck.py`, `repcol.py`, `m1pieces.py`, `m2pieces.py`, `moments_fft.py`, `moments_fft.jsonl`, `moments_k1.py`, `moments_k1.jsonl`, `limit_check.py`, `limit_check.log`, `reduction_k1_scan.py`, `reduction_k1_scan.jsonl` | The moment conditions (item 19) |
| `famsearch.py`, `twopoint.py`, `charstates.py`, `highdeg.py` | The search for exact families |
| `solshape.py` | Shape of the exact solution |
| `common.py` | Shared helpers |

Run the scripts from this folder; `common.py` finds the rest of the repository from its own location. They need NumPy and SciPy, and GCC for the repository's kernels. All numbers here are floating point. For example, `python3 -B gram_large.py --check 1303` compares the fast evaluator with the closed-form Jacobian, and `python3 -B core_lanczos.py 100000` gives the core value at the first prime of the class after 10⁵.
