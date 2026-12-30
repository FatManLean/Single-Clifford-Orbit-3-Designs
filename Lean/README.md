# Lean 4 proofs

This folder is a Lean 4 project with Mathlib. It holds four results so far:

1. **Every prime $p \equiv 2 \pmod 3$** ([`TwoModThree.lean`](CliffordOrbit/TwoModThree.lean)): one explicit unit vector passes every line test of [PhaseDesigns.pdf](../PhaseDesigns.pdf), Part I. No prime is checked one at a time.
2. **Local existence for every prime** ([`Existence.lean`](CliffordOrbit/Existence.lean), [`Certificate.lean`](CliffordOrbit/Certificate.lean)): explicit bounds at one state give an exact fiducial, for any prime. See [below](#local-existence-for-every-prime).
3. **Part K, Theorem 3** ([`TransferTest.lean`](CliffordOrbit/TransferTest.lean)): the six-column transfer test of page K5, which certifies $G \succ bI$ from small matrices. See [below](#part-k-theorem-3).
4. **The conditional theorem for $p \equiv 7, 19 \pmod{24}$** ([`Rows.lean`](CliffordOrbit/Rows.lean), [`Paper.lean`](CliffordOrbit/Paper.lean), [`Corollary.lean`](CliffordOrbit/Corollary.lean), [`Conditional.lean`](CliffordOrbit/Conditional.lean), [`Quartic.lean`](CliffordOrbit/Quartic.lean), [`Derivative.lean`](CliffordOrbit/Derivative.lean), [`Horizontal.lean`](CliffordOrbit/Horizontal.lean), [`Gram.lean`](CliffordOrbit/Gram.lean), [`Counts.lean`](CliffordOrbit/Counts.lean), [`GramIdentity.lean`](CliffordOrbit/GramIdentity.lean), [`Blocks.lean`](CliffordOrbit/Blocks.lean), [`I7General.lean`](CliffordOrbit/I7General.lean)): pages I2, I7, K5 and K6 of [Toward every prime](../Every_Prime/Every-Prime.pdf), assembled. The paper's own map $F$ is defined in Lean as written. Every input that the paper does not prove, or that Lean cannot yet formalize, is a named hypothesis. See [below](#the-conditional-theorem-for-p--7-19-mod-24).

The first, second and fourth have the prime $p$ as a variable. The third is a statement about real matrices of any size.

Work on this project stopped on 30 December 2026. What a Lean proof for every prime would still need (curvature on the whole ball, the row choice, certificate checking inside Lean, three open inequalities, the classes $p \equiv 1, 13 \pmod{24}$, and the Zhu criterion) is set out in the [final status report](../Universal-Proof-Status.pdf). Astra's [Transfer V](../Every_Prime/transfer/Transfer-V/README.md) gives a sharper, directional version of the conditional theorem on paper; it is not formalized here.

## The theorem

[`CliffordOrbit/TwoModThree.lean`](CliffordOrbit/TwoModThree.lean), theorem `CliffordOrbit.exists_fiducial`:

```lean
theorem exists_fiducial (h5 : 5 ≤ p) (h2mod : p % 3 = 2) :
    ∃ z : ZMod p → ℂ, ∑ x, Complex.normSq (z x) = 1 ∧
      ∀ s : ZMod p, s ≠ 0 → s ≠ -1 → lineTest s z = 3 / ((p : ℂ) + 2)
```

Here `p` is any prime (`[Fact p.Prime]`). `lineTest s z` is the line test $R_s(z)$ of Part I, equation (1), written out in the file as a finite sum. It sums $z_{A_1}z_{A_2}z_{A_3}\overline{z_{B_1}z_{B_2}z_{B_3}}$ over pairs $A, B \in \mathbb F_p^3$ with $B - A$ a multiple of $v_s = (1, s, -1-s)$ and $v_s \cdot (A + B) = 0$.

The vector is the paper's real fiducial for these primes (Part I, "A real fiducial for the one-coset primes"):

$$z(x) = \frac{e^{2\pi i x^3/p}\,(1 + u\,[x = 0])}{\sqrt{p + 2u + u^2}},$$

where $u$ is a real root of $(p+2)(2p^2 + 12pu + 9pu^2 + 20u^3 + 15u^4 + 6u^5 + u^6) = 3(p + 2u + u^2)^3$. The proof finds such a root in $[0, p]$ by the intermediate value theorem.

## What is checked and what is cited

- **Checked by Lean:** every line test of this vector equals $3/(p+2)$, for every prime $p \ge 5$ with $p \equiv 2 \pmod 3$.
- **Cited, not formalized:** the criterion of Zhu et al. (references [1, 3] of PhaseDesigns.pdf) that these line tests equal $3/(p+2)$ exactly when the Clifford orbit of $z$ is an exact projective 3-design. Its proof uses the representation theory of the Clifford group, which is not in this file. So the Lean theorem gives Theorem 1 of PhaseDesigns for $p \equiv 2 \pmod 3$ with that published criterion as the one outside input.
- **Not covered:** primes $p \equiv 1 \pmod 3$. There, single orbits rest on the certificates through 5022, and every larger such prime is open (see [Toward every prime](../Every_Prime/README.md)).

## How the proof goes

The lemmas follow Part I of the paper.

1. `lineTest_eq`: the admissible pairs are parametrized by $(h, b, a) \in \mathbb F_p^3$ as $A = h\mathbf 1 + bw - av$ and $B = h\mathbf 1 + bw + av$, with $w = (v_2 - v_3, v_3 - v_1, v_1 - v_2)$. This uses $v \cdot v = 2(s^2 + s + 1) \ne 0$, which holds because no element of $\mathbb F_p$ has order 3 when $p \equiv 2 \pmod 3$.
2. `term_yfun`: for $y_c(x) = \psi(cx^3)(1 + u[x = 0])$ the cubic phases of a pair combine to $\psi(-6cV\,a(a-3b)(a+3b))$ with $V = v_1v_2v_3$.
3. `sum_c_lineTest`, `sum_c_split`: summing over the cubic coefficient $c$ turns the phase into the count $p\,[a(a-3b)(a+3b) = 0]$. Cubing is a bijection of $\mathbb F_p$ when $p \equiv 2 \pmod 3$, and the dilation $x \mapsto rx$ preserves line tests, so every $c \ne 0$ gives the same value.
4. `S_eq`, `cval_eq`, `kappa_sum`: the six indicators $[A_j = 0]$, $[B_j = 0]$ are expanded over the 64 subsets of the six positions. Any three of the six vanishing forces the origin (`det_ne`, 20 cases); two vanish on a line through the origin (`pair_eval`, 15 cases), and exactly the nine lines that pair an $A$ position with a $B$ position lie on the cubic's zero set.
5. `lineTest_yfun_one`: the result is $R_s(y_1) = 2p^2 + 12pu + 9pu^2 + 20u^3 + 15u^4 + 6u^5 + u^6$ for every $s \ne 0, -1$.
6. `exists_root`, `exists_fiducial`: choose $u$ and normalize.

## Local existence for every prime

`CliffordOrbit.exists_fiducial_of_certificate` holds for every prime $p$, in either residue class. The residual map sends $z \in \mathbb C^p$ to the vector of $\operatorname{Re} R_s(z) - \frac{3}{p+2}\lVert z\rVert^6$ over the rows $s \ne 0, -1$, with Euclidean norms on both sides. Suppose that at a state $y$:

- $A$ is a linear map with a right inverse $B$;
- on the closed ball of radius $t$ about $y$, the derivative of the residual map stays within $M\lVert x - y\rVert$ of $A$;
- $\lVert B\rVert M t < 1$, $\lVert B(\text{residual}(y))\rVert \le t - \lVert B\rVert M t^2/2$ and $t < \lVert y\rVert$.

Then some unit vector has every line test equal to $3/(p+2)$. The proof is the contraction argument of page I7: $x \mapsto x - B(F x)$ maps the ball inside $y + \operatorname{range} B$ to itself and contracts it ([`exists_zero_of_newton`](CliffordOrbit/Existence.lean), with the quadratic Taylor bound of the paper's radial integration). The zero is not $0$ because $t < \lVert y\rVert$, and every line test is real, so normalizing gives the fiducial.

For $p \equiv 7, 19 \pmod{24}$ these inputs are assembled from the paper's in the [conditional theorem](#the-conditional-theorem-for-p--7-19-mod-24).

## Part K, Theorem 3

`CliffordOrbit.Transfer.transfer_test`, for real matrices with rows and columns indexed by any finite types:

```lean
theorem transfer_test (L : Matrix ι ι ℝ) (U₀ : Matrix ι κ ℝ) (C₀ : Matrix κ κ ℝ)
    (B : Matrix ι μ ℝ) (D : Matrix μ μ ℝ) (Q : Matrix ι γ ℝ) (a b c : ℝ)
    (hab : b < a) (hc : c ≠ 0) (hC₀ : C₀ᵀ = C₀)
    (hL : (L - a • 1).PosSemidef) (hD : (D - b • 1).PosDef)
    (hS : (Smat L Q a b).PosDef)
    (hH : (Hmat L Q (fromCols U₀ (c • B)) a b).PosDef)
    (hHK : ((Hmat L Q (fromCols U₀ (c • B)) a b)⁻¹ +
      fromBlocks C₀ 0 0 (-(c ^ 2)⁻¹ • (D - b • 1)⁻¹)).PosDef) :
    (fromBlocks (L + U₀ * C₀ * U₀ᵀ) B Bᵀ D - b • 1).PosDef
```

In the paper's notation: $G = \begin{pmatrix} L + U_0C_0U_0^\top & B \\ B^\top & D \end{pmatrix}$, $W_0 = [U_0, cB]$ and $K_b = \operatorname{diag}(C_0, -c^{-2}(D - bI)^{-1})$, with $c = p^2$ in the paper. `Smat` is $S = Q^\top(L - aI)(L - bI)Q$ and `Hmat` is $H = (W_0^\top W_0 - T^\top S^{-1} T)/(a - b)$ with $T = Q^\top(L - aI)W_0$. If $L \succeq aI$, $b < a$, $D \succ bI$, $S \succ 0$, $H \succ 0$ and $H^{-1} + K_b \succ 0$, then $G \succ bI$.

The paper takes $Q = [W_0, LW_0, \ldots, L^{k-1}W_0]$ with $k = 1$ or $2$ and assumes $0 < b$. The Lean theorem allows any matrix $Q$ and any $b < a$, so the paper's statement is a special case. It also states $C_0^\top = C_0$, which holds for the paper's coefficient matrix.

The proof follows the paper's two steps but works with quadratic forms instead of the square roots $X^{-1/2}$, $X = L - bI$:

- `quad_le_H`: completing the square with $M = S^{-1}T$ gives $W_0^\top X^{-1} W_0 \preceq H$;
- `quad_Hinv_le`: Cauchy–Schwarz in the $X$ form then gives $u^\top H^{-1} u \le v^\top X v$ for $u = W_0^\top v$;
- `transfer_test`: completing the square in the last block bounds the quadratic form of $G - bI$ below by $v^\top X v + u^\top K_b u \ge u^\top(H^{-1} + K_b)u$, and each case is strictly positive.

Before the Lean proof, the statement was tested on 1,584 random instances where all three tests held. $G \succ bI$ held in every one, and so did $W_0^\top X^{-1} W_0 \preceq H$.

## The conditional theorem for p ≡ 7, 19 (mod 24)

`CliffordOrbit.exists_fiducial_of_transfer_tests` ([`Conditional.lean`](CliffordOrbit/Conditional.lean)) concludes, for a prime $p \ge 4900$, that some unit vector has every line test equal to $3/(p+2)$. It is stated for the paper's own map $F$ (`paperMap`), restricted to the horizontal space through the state $y = w + h$. The paper takes $w = w_c$, $h = h_{4/5}$, $J = DF(w)|_W$, $A = DF(y)|_W$ and $\Delta = A - J$, with $W = w^{\perp_{\mathbb C}}$ given by an orthonormal basis $\Phi$. The Lean theorem holds for any $w$, $\Phi$, $h$, $J$, $\Delta$ that meet its hypotheses.

**Proved in Lean, with no hypotheses beyond the statement:**

- `paperRow_eq` ([`Paper.lean`](CliffordOrbit/Paper.lean)): page I2's row $F_v(x) = \sum_{u \in \mathbb F_p^2} \prod_i f_x(v_i u) - \frac{3p}{p+2}\lVert x\rVert^6$, with $f_x(a,b) = \sum_j x_{j-a/2}\overline{x_{j+a/2}}\,e(bj)$, equals $p\,R_v(x) - \frac{3p}{p+2}\lVert x\rVert^6$. So the paper's map is the line-test residual, scaled by $p$ (`paperMap_eq`). It is smooth (`contDiff_redResidual`).
- `lineTest_of_reflTransGen` ([`Rows.lean`](CliffordOrbit/Rows.lean)): permuting or scaling the direction $v$ leaves every line test unchanged, for every vector. So one row per class, as in the paper, is enough: a zero of the reduced map passes every line test (`fiducial_of_redResidual_zero`).
- `right_inverse_K6` ([`Corollary.lean`](CliffordOrbit/Corollary.lean)): the corollary on page K6. If $JJ^\top = 36G$, $G \succ .16\,I$ and $R = \sum_{u,v}\left(\sum_j \Delta_{uj}\Delta_{vj}\right)^2 \le 16/625$, then $A = J + \Delta$ has a right inverse of norm at most $1/2$, that is $\sigma(A) \ge 2$. The steps are $\lVert J^\top g\rVert^2 \ge 36b\lVert g\rVert^2$ and $\lVert \Delta^\top g\rVert^4 \le R\lVert g\rVert^4$; `right_inverse_of_gram` is the general version.
- `exists_fiducial_of_I7` ([`Conditional.lean`](CliffordOrbit/Conditional.lean)): the argument of page I7. The Hessian bound gives the Lipschitz constant of the derivative, $\lVert B\rVert\cdot 95\sqrt p\cdot t/\sqrt p \le .9975 < 1$ with $t = .021$, and the residual at $y$ is small enough for the contraction.

**Hypotheses of the theorem.** The theorem assumes each of these; the last column says where each stands.

| Hypothesis in Lean | Paper | Status |
| --- | --- | --- |
| `hcover`: the rows cover every $s \ne 0, -1$ up to permutation and scaling | I2 | true for the paper's choice of one representative per class |
| `hw`: $\lVert w\rVert = 1$ | I2 | **proved in Lean** for $w_c$ (`norm_wc`) |
| `hΦ`: $\lVert\Phi\rVert \le 1$ | I2 | **proved in Lean** for the paper's basis $d_t, i\,d_t$ (`norm_Φp`) |
| `hdisp`: $\sqrt p\,\lVert h\rVert < 1/3$ | Theorem 1, I3 | **proved in Lean** at the paper's first correction $h_0$ (`sqrt_mul_norm_h0`); `exists_fiducial_h0` uses $h = h_0$ and drops this hypothesis |
| `hlin`: $\sqrt p\,\lVert F(w) + Jh\rVert \le .52\,\lVert F(w)\rVert$ | Theorem 1 | proved in the paper by a monodromy and weight argument, which Mathlib cannot express yet. **Proved in Lean** for $h_0$: $F(w_c) + Jh_0 = (\delta/2)a$, which is zero off the repeated row (`paperMap_add_Jp_h0`). At $h_0$ the bound holds with $1.225$ in place of $.52$ (`hlin_h0`), with no curve estimate, and `exists_fiducial_h0` drops this hypothesis. The bound .52 at $h_{4/5}$ remains unformalized |
| `hFw`: $\sqrt p\,\lVert F(w)\rVert \le 1.637$ | I2, I7 | **proved in Lean** for $w_c$ with at most $(p+5)/6$ rows (`sqrt_mul_norm_paperMap_wc`) |
| `hHess`: horizontal Hessian $\le 95\sqrt p$ on the ball of radius $.021/\sqrt p$ | I7, *PhaseDesigns* Part III §8 | proved in the paper by Weil bounds. **Proved in Lean at the center $w_c$**, with constant 131 in place of 95 and no Weil bound (`norm_hess_wc_le`). The extension to the ball around $w_c + h_0$ (Taylor terms of degree 3 to 6) is not yet formalized |
| `hA`: $J + \Delta$ is the derivative at $y$ | K6 | **proved in Lean**: $J$ is the derivative at $w_c$ (`fderiv_paperMap_Φp`) and $\Delta$ is defined as the change from $w_c$ to $y$ |
| `hG`: $JJ^\top = 36G$ with $G = \begin{pmatrix} L + U_0C_0U_0^\top & B \\ B^\top & D \end{pmatrix}$ | I2, K2–K4 | **proved in Lean**: $JJ^\top = 36\bar G$ for $p \equiv 3 \pmod 4$ (`Jp_mul_transpose`) and $\bar G = p^{-1}DD^\top + bb^\top/(p^2(p-1))$ from cubic counts (`Gbar_eq_counts`). `exists_fiducial_blocks` states Theorem 3's tests directly on the blocks of this count matrix, so no block-form hypothesis remains. Part K's formula $L = I + EK$ (K2–K4) is needed only to prove the tests |
| `hL`, `hD`, `hS`, `hH`, `hHK`: Theorem 3's tests with $b = .16$, including the core bound $L \succeq aI$ | K5, K7 | checked exactly at the 24 primes from 5011 to 5779; **open for all primes** |
| `hN`: $N_{4/5} \le .38$ | I7, K6 | **open**; .328 at 5023 in floating point |
| `hR`: $R \le 16/625$ | K6 | **open**; about .0156 at 5023 in floating point |

So the theorem reduces existence at these primes to the three open inequalities in bold, plus inputs that the paper proves but that are not yet formalized. In `exists_fiducial_of_transfer_tests` the congruence class enters only through those inputs; `exists_fiducial_gram` assumes $p \equiv 3 \pmod 4$ explicitly, since it proves $JJ^\top = 36\bar G$. The bound $p \ge 4900$ gives $\sqrt p \ge 70$, which is all the arithmetic of page I7 needs; the paper's range is $p \ge 5011$.

**The quartic state** ([`Quartic.lean`](CliffordOrbit/Quartic.lean)). For every prime $p \ge 5$, every $c \ne 0$ and every row $s \ne 0, -1$, `lineTest_wq` proves $R_s(w_c) = (3p-2)/p^2$ for $w_c(j) = e(-cj^4)/\sqrt p$. Hence $F_v(w_c) = \delta = 4(p-1)/(p(p+2))$ in every row (`paperRow_wq`), as page I2 states. With $J = h\mathbf 1 + qd$, $d = (1+2s, -2-s, 1-s)$, the quartic phases of a pair combine to $e(3cs(s+1)\,a h(36q^2 - a^2))$, so the sum over $h$ keeps exactly the $3p - 2$ pairs with $a = 0$ or $q = \pm a/6$. `exists_fiducial_of_transfer_tests_wc` is the conditional theorem at $w = w_c$, with these two hypotheses removed.

**The derivative at the quartic state** ([`Derivative.lean`](CliffordOrbit/Derivative.lean), [`Horizontal.lean`](CliffordOrbit/Horizontal.lean)). This is *PhaseDesigns*, Part II, Section 1. For $t \ne 0$ put $d_t(j) = w_c(j)e(tj)$ and $B_v(q) = \sum_{u_1+u_2+u_3=0,\ C(v)C(u)=q} e(v\cdot u/6)$ with $C(u) = u_1u_2u_3$. `lineTestD_wq` proves that the line test changes at rate $(3/p^2)(\alpha B + \overline{\alpha B})$ along $\alpha d_t$, with $B = B_v(2t^4/(3c))$. Each of the six marked positions of a pair reduces to the same cubic sum, after reparametrizing, rescaling by $\pm t$ and permuting. So the paper's map has derivative $6\operatorname{Re}B/p$ along $d_t$ and $-6\operatorname{Im}B/p$ along $i\,d_t$ (`fderiv_redResidual_wc`). The vectors $d_t, i\,d_t$ are an orthonormal basis (`norm_Φp`, by Parseval), and in this basis the derivative at $w_c$ is the explicit matrix `Jp` (`fderiv_paperMap_Φp`). `exists_fiducial_paper` is the conditional theorem in these coordinates: $w = w_c$, $\Phi$ is the paper's basis, $J$ is `Jp`, and $\Delta$ is the actual change of the derivative from $w_c$ to $y = w_c + \Phi h$.

**The Gram matrix** ([`Gram.lean`](CliffordOrbit/Gram.lean)). Page I2 says that for $p \equiv 3 \pmod 4$ the matrix $JJ^\top/36$ is the same for every phase and equals its average $\bar G$, with $\bar G_{uv} = p^{-2}\sum_{q \ne 0} \operatorname{Re}(B_u(q)\overline{B_v(q)})$. `Jp_mul_transpose` proves this. The key step, `sum_fourth_power`, holds because $t \mapsto \kappa t^{(p-1)/2+4}$ permutes the nonzero residues and agrees with $\kappa t^4$ up to sign. `exists_fiducial_gram` is the conditional theorem with the hypothesis on $J$ replaced by the block form of $\bar G$, and with $p \equiv 3 \pmod 4$ now an explicit hypothesis.

**The Gram identity** ([`Counts.lean`](CliffordOrbit/Counts.lean), [`GramIdentity.lean`](CliffordOrbit/GramIdentity.lean)). This is *PhaseDesigns*, Part II, Section 2, equation (1): $\sum_{q \ne 0} B_u(q)\overline{B_w(q)} = p\sum_{z \ne 0} D_u(z)\overline{D_w(z)} + b_u\overline{b_w}/(p-1)$. Here $M_v(z) = \#\{t : \prod_i(1 + t/v_i) = z\}$, $D_v(z) = M_v(z) - (p-3+a_v)/(p-1)$, $b_v = 2 - pa_v$, and $a_v$ counts equal entries of $v$. The proof is the paper's multiplicative Fourier transform, using Mathlib's Dirichlet characters:
- `gs_mul_conj`: the Gauss sums have $|g_\chi|^2 = p$;
- `Bhat_ne`: the transform of $B_v$ at $\chi \ne 1$ is $(g_\chi^3/p)\sum_z \bar\chi(z)M_v(z)$;
- `Bsum_zero`, `sum_Bsum_ne`: the trivial mode is $b_v$, from three lines through the origin;
- `parseval_char`: Parseval on $\mathbb F_p^\times$.

`gram_identity` is the identity above, and `Gbar_eq_counts` is its real form for $\bar G$. `exists_fiducial_counts` is the conditional theorem with the block-form hypothesis on this explicit count matrix.

**The explicit correction $h_0$** ([`Kernel.lean`](CliffordOrbit/Kernel.lean), [`HZero.lean`](CliffordOrbit/HZero.lean)). This is page I3 of [Toward every prime](../Every_Prime/Every-Prime.pdf). Put $m = p - 1$, $\gamma_\chi = \sum_u \chi(u)e(u/6)$ and $K(t) = m^{-1}\sum_{\chi \ne 1} (\gamma_\chi^3/p)\,\bar\chi(t)$.
- `Bsum_kernel`: $B_v(t) = b_v/m + \sum_u M_v(u)K(tu)$ for $t \ne 0$, by Fourier inversion on $\mathbb F_p^\times$.
- `kernel_parseval`: $\sum_q K(uq)\overline{K(wq)} = p([u = w] - 1/m)$ for $u, w \ne 0$.
- `conj_Kk`, `sum_Kk`, `Mcount_two`: $\overline{K(t)} = K(-t)$, $\sum_t K(t) = 0$ and $M_v(2) = M_v(0)$.
- `sum_Bsum_conj_Kk`: $\sum_{q \ne 0} B_v(q)\overline{K(2q)} = p^2(2 - a_v)/m$.

For $p \equiv 3 \pmod 4$, let $h_0$ have coordinates $z_t = -\delta m\,\overline{K(2q_t)}/(12p)$ on $d_t$, with $q_t = 2t^4/(3c)$. Then `paperMap_add_Jp_h0` proves $F(w_c) + Jh_0 = (\delta/2)a$: the correction cancels $F(w_c)$ on every row except the repeated one, where half is left. `norm_sq_h0` proves $\lVert h_0\rVert^2 = \delta^2 m(p-2)/(144p)$, and `sqrt_mul_norm_h0` gives $\sqrt p\,\lVert h_0\rVert < 1/3$ for every $p \ge 5$.

**Theorem 1 at $h_0$, without curve estimates** ([`LinearH0.lean`](CliffordOrbit/LinearH0.lean)). Since $F(w_c) + Jh_0 = (\delta/2)a$ exactly, the linear error at $h_0$ needs no estimate, only a count of rows.
- `Tinv_of_reflTransGen`: $T(s) = (s^2+s+1)^3/(s^2(s+1)^2)$ is constant on each class of directions.
- `card_fiber_le`: each value of $T$ is taken at most six times, as the roots of a polynomial of degree 6.
- `rows_repeated`: with the paper's rows (`hcover` and $6n \le p+5$), at most one row lies in the repeated class $\{1, -2, -1/2\}$, and $p + 6k \le 6n + 5$.
- `hlin_h0`: $\sqrt p\,\lVert F(w_c) + Jh_0\rVert \le 1.225\,\lVert F(w_c)\rVert$ for every prime $p \equiv 3 \pmod 4$. The exact value tends to $\sqrt{1.5} = 1.2247$.

`exists_fiducial_h0` is the conditional theorem at $h = h_0$, with `hdisp` and `hlin` removed. Its remaining hypotheses are `hcover`, the curvature bound `hHess` at $y_0 = w_c + h_0$, $N_0 \le \nu$, $R \le r^4$ at $y_0$, and Theorem 3's tests, which do not depend on $h$. The price of $\ell = 1.225$ in place of $.52$ is a larger prime. `constants_h0_paper` checks the constants with the paper's curvature 95, for $p \ge 15625$, and `constants_h0_T13` with the transfer note's 69.4, for $p \ge 8464$, both with $\nu = .38$. In floating point $N_0$ is within .0005 of $N_{4/5}$ at all 24 primes of page I8, with largest value .353 at 5227 ([log](../Every_Prime/checks/explicit_state_h0.log), from `explicit_state.py --lam 0`). $R$ has not been computed at $y_0$.

**Curvature, stage 1** ([`Curvature.lean`](CliffordOrbit/Curvature.lean)). The second derivative of $c \mapsto F(y + \Phi c)$ is symmetric with values in a Euclidean space, so its norm is the largest value on the diagonal (`norm_le_of_diag`, by polarization). On the diagonal it is a second derivative along a line. `fderiv2_redResidual_apply` computes it: row $v$ is $p\,(\operatorname{Re} R''_v - \tfrac{3}{p+2}(6m_0m_1^2 + 6m_0^2m_2))$. Here $R''_v$ (`lineTestD2`) marks two of the six slots of each admissible pair, and $m_0 + m_1t + m_2t^2 = \lVert z + ty\rVert^2$. `hHess_of_lines` turns the curvature hypothesis into a bound on these explicit sums. The bound itself is the next stage. Numerically the Hessian at $w_c$ has norm about $58$ at $p = 67$ and $103$, far below $95\sqrt p$.

**Curvature, stage 2** ([`HessKernel.lean`](CliffordOrbit/HessKernel.lean)). Write a horizontal vector as $w_c g$ with $g(x) = \sum_t \alpha_t e(tx)$. `lineTestD2_wq` puts the second variation at $w_c$ in kernel form, with $\kappa = 3cs(s+1)a(36q^2 - a^2)$, $X_k = qd_k - v_ka/2$ and $Y_k = qd_k + v_ka/2$:
$$pR''_v = 2\Big(\sum_{i,j}\sum_{t,t'} \alpha_t\overline{\alpha_{t'}}M_{ij}(t,t') + \sum_{i<j}\sum_{t,t'}\alpha_t\alpha_{t'}S_{ij}(t,t') + \sum_{i<j}\sum_{t,t'}\overline{\alpha_t\alpha_{t'}}\,S'_{ij}(t,t')\Big).$$
The kernels are:
- $M_{ij}(t,t') = p^{-1}\sum_{\kappa + t - t' = 0} e(tX_i - t'Y_j)$;
- $S_{ij}(t,t') = p^{-1}\sum_{\kappa + t + t' = 0} e(tX_i + t'X_j)$;
- $S'_{ij}(t,t') = p^{-1}\sum_{\kappa - t - t' = 0} e(-tY_i - t'Y_j)$.

The proof sums over the free coordinate $h$ of each admissible pair, as for the first derivative. `secondLine_wc` gives the Hessian rows at $w_c$ in these coordinates, with the centering term $-18p/(p+2)\lVert a\rVert^2$. Next comes stage 3: Gram bounds for these kernels across rows, by `cone_sum` and point counts.

**Curvature, stage 3 (started)** ([`LineCubic.lean`](CliffordOrbit/LineCubic.lean)).
- `card_line_level_le`: a line meets a level set $\kappa = \lambda \ne 0$ in at most three points.
- `parseval_full`: Parseval for the additive characters.
- `frob_level`: every kernel above, restricted to $\kappa \ne 0$, has Frobenius norm$^2$ at most $3p$, provided its line condition holds. This bounds the diagonal of the Gram matrix across rows. Numerically the diagonal is at most $1.9p$.

**Curvature, stage 3: the cone and the diagonal Gram bound** ([`HessSplit.lean`](CliffordOrbit/HessSplit.lean)). Each kernel splits into its part on the cone $\kappa = 0$, which is the three lines $a = 0, \pm 6q$, and its part off the cone.
- `sum_cone`: a sum over the cone is the sum over the three lines, minus twice the vertex.
- `sum_MkerZ_diag`: on the cone the nine mixed kernels add up to exactly $(9 - 18/p)I$.
- `SkerZ_neg`, `Sker'Z_neg`: each pure kernel on the cone is $-2/p$ on the antidiagonal.
- `secondLine_wc_split`: row $v$ of the Hessian at $w_c$ is the off-cone forms, minus $\tfrac{24}{p}\operatorname{Re}\sum_t\alpha_t\alpha_{-t}$, minus $\tfrac{72}{p(p+2)}\lVert a\rVert^2$. The identity part $18 - 36/p$ cancels the centering term $18p/(p+2)$ up to $O(p^{-2})$.
- `frob_MkerN`, `frob_SkerN`, `frob_Sker'N`: off the cone, every one of the fifteen kernels has Frobenius norm$^2$ at most $3p$. The line conditions hold because the entries of $d$ are distinct and no entry of $v$ vanishes.

**Curvature, stage 4: Gram entries between rows** ([`GramOff.lean`](CliffordOrbit/GramOff.lean)).
- `gram_level`: the Gram entry of two level-set kernels is $p^{-1}\sum_{y\in V}e(-u\kappa_1(x)\Delta B)$ over the cone $V = \{\kappa_1x = \kappa_2x' \ne 0,\ \Delta A = u\Delta B\}$.
- `abs_re_gram_le`: by the cone identity its real part is $(pZ - N)/(p(p-1))$. Here $N = \#V \le 3p^2$ by the line-level count, and $Z$ counts the points with $\Delta B = 0$. So $|\operatorname{Re}\Gamma| \le 3p/(p-1)$ once $Z \le 3p$.
- `card_cubic_zero`, `card_Z_le`: $Z$ is the number of zeros, with $a \ne 0$, of the binary cubic $\kappa_s(x) - \kappa_t(Mx)$, where $M$ solves $\Delta A = \Delta B = 0$. It is at most $3p$ when the $q^3$ or the $aq^2$ coefficient is nonzero.
- `Z_M_00` … `Z_Sp_12`: for each of the fifteen kernel types that coefficient is an explicit product. Its factors are $s - t$, $s + t + 1$, $st - 1$, $st + s + t$, $st + s + 1$ and $st + t + 1$, which vanish only when $t$ is in the class of $s$, together with factors of $t$ that vanish only on the repeated and isotropic rows. So $Z \le 3p$ for every pair of distinct non-exceptional rows.


**Curvature, stage 5: the bound at $w_c$** ([`HessBound.lean`](CliffordOrbit/HessBound.lean)).
- `rows_injective`: with `hcover` and $6n \le p + 5$, the rows lie in pairwise distinct classes. `card_excRows_le`: at most two rows are repeated or isotropic.
- `Tinv_eq_of_not_distinct`: if $t$ is one of the six images of $s$, then $T(t) = T(s)$. So distinct rows satisfy `distinctCl`.
- `frob_family`, `weighted_form_bound`: off the exceptional rows the Gram matrix of each kernel type has diagonal at most $3p$ and off-diagonal entries at most $3p/(p-1)$. Its row sums are therefore at most $7p/2$. The two exceptional rows are bounded separately.
- `norm_secondLine_wc_le`: for every horizontal $a$, $\lVert D^2F(w_c)[a,a]\rVert \le 131\sqrt p\,\lVert a\rVert^2$. This holds for every prime $p \equiv 3 \pmod 4$ with $p \ge 27$ and the paper's rows. `norm_hess_wc_le` gives the operator norm, through `norm_le_of_diag`.

The constant 131 is crude, since each of the fifteen kernel types is bounded separately. Transfer IV, Theorem 2, gets about $41$ for this degree-two part. The numerical value at $p = 67$ and $103$ is about $58/\sqrt p$, below 8. Still to come for `hHess` are the Taylor terms of degree 3 to 6, which carry the bound from $w_c$ to the ball around $y_0 = w_c + h_0$.

**Curvature, counting tools** ([`Cone.lean`](CliffordOrbit/Cone.lean)). These are the pieces that turn Gram entries into point counts.
- `re_sum_fourth`: identity (3) of the transfer note. For $p \equiv 3 \pmod 4$, $\operatorname{Re}\sum_{\lambda \ne 0} e(D\lambda^4) = p[D = 0] - 1$.
- `cone_sum`: for a set $V$ closed under nonzero scalings and a phase $\varphi$ homogeneous of degree 4, $(p-1)\operatorname{Re}\sum_{x \in V} e(\varphi(x)) = p\,\#\{x \in V : \varphi(x) = 0\} - \#V$.
- `frob_le_gram`: Gram row sums bound $\sum_k |\sum_v g_vK_{vk}|^2$.
- `kernel_cs`: Cauchy–Schwarz for a kernel.

**Free constants** ([`Blocks.lean`](CliffordOrbit/Blocks.lean), [`I7General.lean`](CliffordOrbit/I7General.lean)). `exists_fiducial_blocks_gen` is the conditional theorem with every constant free:
- the transfer-test threshold $b'$ with $s^2 \le 36b'$;
- $R \le r^4$ with $r < s$;
- linear error $\ell$ and remainder $\nu$;
- curvature $H\sqrt p$ on radius $t/\sqrt p$.

It needs only $Ht < s - r$, $(\ell + \nu)\cdot 1.637 \le q_0((s-r)t - Ht^2/2)$ and $t + 1/3 < q_0 \le \sqrt p$. `constants_paper` checks the paper's numbers. `constants_T13` checks those of the transfer note's page T13 (curvature 69.4, radius .0287, linear error 1.08, $p \ge 7225$).

Two shorter versions are in the same file: `exists_fiducial_of_K6` assumes $G \succ .16\,I$ directly in place of Theorem 3's tests, and `exists_fiducial_of_I7` assumes a right inverse of norm at most $1/2$ in place of $G$ and $R$.

## Transfer v2 (Astra)

Nine files were prepared by Astra (ChatGPT, under FatManLean's direction) and are included as written: [`Seed.lean`](CliffordOrbit/Seed.lean), [`Formula.lean`](CliffordOrbit/Formula.lean), [`Scaled.lean`](CliffordOrbit/Scaled.lean), [`Box.lean`](CliffordOrbit/Box.lean), [`Fast.lean`](CliffordOrbit/Fast.lean), [`AllPrimes.lean`](CliffordOrbit/AllPrimes.lean), [`Generated.lean`](CliffordOrbit/Generated.lean), [`Small.lean`](CliffordOrbit/Small.lean) and [`Three.lean`](CliffordOrbit/Three.lean). Their namespace is `CliffordOrbit.Fast`. They build with the rest of the project, and `lake env lean CheckFast.lean` reproduces Astra's log [check-fast.log](check-fast.log) exactly. Every result uses only Lean's standard axioms.

- **Proved:**
  - `residual_seed` and `scaled_seed`: $F(w_c) = \delta\mathbf 1$ and $\sqrt p\,\lVert F(w_c)\rVert \le 1.637$. These are independent proofs of what `Quartic.lean` proves.
  - `box_zero` and `verified`: a box certificate in the supremum norm (an active-coordinate contraction test) gives an exact full-support zero and an exact fiducial.
  - `binary` and `ternary`: the line-test statement for $p = 2$, which is vacuous, and an explicit vector for $p = 3$.
  - `first_linear`: the first-order cancellation of one frozen correction step.
- **Conditional:**
  - `all_primes_of_certificates` gives every prime, assuming that each split prime $p \ge 5$ has a valid certificate (`SplitCertificates`).
  - `all_primes_of_formula` assumes instead that the prescribed generator produces one (`UniformRun`).
  - Neither assumption is proved. They restate the existence problem for $p \equiv 1 \pmod 3$ as the existence of a certificate, and the remaining goal is shown in Astra's diagnostic as `∃ w, Generated w`.

## Check it

You need [elan](https://github.com/leanprover/elan). From this folder:

```
lake exe cache get        # downloads prebuilt Mathlib for v4.24.0
lake build
lake env lean Check.lean  # prints the axioms the theorem uses
lake env lean CheckFast.lean  # Astra's Transfer v2 files
```

[check.log](check.log) is the output of the last two commands here. Every theorem listed there, including `exists_fiducial`, `exists_fiducial_of_certificate`, `transfer_test`, `right_inverse_K6`, `exists_fiducial_of_transfer_tests`, `exists_fiducial_of_transfer_tests_wc`, `exists_fiducial_paper`, `exists_fiducial_gram`, `exists_fiducial_counts`, `exists_fiducial_blocks` and `exists_fiducial_blocks_gen`, depends only on `[propext, Classical.choice, Quot.sound]`.

These are Lean's three standard axioms. The files use no `sorry`, no `native_decide` and no added axioms. Lean is 4.24.0 ([lean-toolchain](lean-toolchain)), Mathlib is the tag v4.24.0, and [lake-manifest.json](lake-manifest.json) pins every dependency.

The build here compiled the needed part of Mathlib from source, about 2,200 files, because the prebuilt download was not reachable. With the download, `lake build` should only need to compile this project's files, which takes a few minutes here. The slowest proofs are `det_ne` and `pair_eval` in `TwoModThree.lean` (20 and 15 field computations); the 64-case count `kappa_sum` takes under 2 seconds.

Before writing the Lean proof, every step was checked numerically: the exact formula for $R_s(y_1)$ by brute force at $p = 5, 11, 17$, and all 64 subset contributions at $p = 11, 17, 23$ for every $s$.

## Credit and license

Written by Claude (Anthropic) for FatManLean, 30 December 2026. The mathematics is Part I of [PhaseDesigns.pdf](../PhaseDesigns.pdf). The project's other Lean file, the radius lemma of Part N, is in [Every_Prime/lean](../Every_Prime/lean/README.md). License: [Apache 2.0](../LICENSE).
