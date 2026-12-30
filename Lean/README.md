# Lean 4 proofs

This folder is a Lean 4 project with Mathlib. It holds three results so far:

1. **Every prime $p \equiv 2 \pmod 3$** ([`TwoModThree.lean`](CliffordOrbit/TwoModThree.lean)): one explicit unit vector passes every line test of [PhaseDesigns.pdf](../PhaseDesigns.pdf), Part I. No prime is checked one at a time.
2. **Local existence for every prime** ([`Existence.lean`](CliffordOrbit/Existence.lean), [`Certificate.lean`](CliffordOrbit/Certificate.lean)): the existence step on page I7 of [Toward every prime](../Every_Prime/Every-Prime.pdf). Explicit bounds at one state give an exact fiducial. This is the first piece of the conditional theorem for $p \equiv 1 \pmod 3$; see [below](#local-existence-for-every-prime).
3. **Part K, Theorem 3** ([`TransferTest.lean`](CliffordOrbit/TransferTest.lean)): the six-column transfer test of page K5, which certifies $G \succ bI$ from small matrices. See [below](#part-k-theorem-3).

The first two have the prime $p$ as a variable. The third is a statement about real matrices of any size.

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

**What this does not yet include.** For $p \equiv 7, 19 \pmod{24}$ the paper supplies these inputs at the state $y = w + h_{4/5}$ from the core inequality, the matrix test of Part K, $\lVert A - J\rVert_{S_4} \le .4$ and $N_{4/5} \le .38$. Part K's Theorem 3 is now formalized ([below](#part-k-theorem-3)). Still to formalize: its corollary on page K6, which turns $G \succ bI$ and the Schatten bound into the singular-value bound used here, and the conversion between the paper's normalization and this residual map. Two inputs on that route cannot be formalized with Mathlib as it stands and will enter as stated hypotheses: Part I's Theorem 1, whose proof uses a monodromy and weight argument, and the curvature bound 95 from PhaseDesigns, Part III, Section 8.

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

## Check it

You need [elan](https://github.com/leanprover/elan). From this folder:

```
lake exe cache get        # downloads prebuilt Mathlib for v4.24.0
lake build
lake env lean Check.lean  # prints the axioms the theorem uses
```

[check.log](check.log) is the output of the last two commands here:

```
'CliffordOrbit.exists_fiducial' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordOrbit.exists_fiducial_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordOrbit.Transfer.transfer_test' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are Lean's three standard axioms. The files use no `sorry`, no `native_decide` and no added axioms. Lean is 4.24.0 ([lean-toolchain](lean-toolchain)), Mathlib is the tag v4.24.0, and [lake-manifest.json](lake-manifest.json) pins every dependency.

The build here compiled the needed part of Mathlib from source, about 2,200 files, because the prebuilt download was not reachable. With the download, `lake build` should only need to compile this project's file, which takes about a minute here.

Before writing the Lean proof, every step was checked numerically: the exact formula for $R_s(y_1)$ by brute force at $p = 5, 11, 17$, and all 64 subset contributions at $p = 11, 17, 23$ for every $s$.

## Credit and license

Written by Claude (Anthropic) for FatManLean, 30 December 2026. The mathematics is Part I of [PhaseDesigns.pdf](../PhaseDesigns.pdf). The project's other Lean file, the radius lemma of Part N, is in [Every_Prime/lean](../Every_Prime/lean/README.md). License: [CC BY 4.0](../LICENSE).
