# Lean 4: every prime p ≡ 2 (mod 3)

This folder is a Lean 4 project with Mathlib. It checks, for every prime $p \ge 5$ with $p \equiv 2 \pmod 3$ at once, that one explicit unit vector passes every line test of [PhaseDesigns.pdf](../PhaseDesigns.pdf), Part I. The prime is a variable in the proof. No prime is checked one at a time.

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
```

These are Lean's three standard axioms. The file uses no `sorry`, no `native_decide` and no added axioms. Lean is 4.24.0 ([lean-toolchain](lean-toolchain)), Mathlib is the tag v4.24.0, and [lake-manifest.json](lake-manifest.json) pins every dependency.

The build here compiled the needed part of Mathlib from source, about 2,200 files, because the prebuilt download was not reachable. With the download, `lake build` should only need to compile this project's file, which takes about a minute here.

Before writing the Lean proof, every step was checked numerically: the exact formula for $R_s(y_1)$ by brute force at $p = 5, 11, 17$, and all 64 subset contributions at $p = 11, 17, 23$ for every $s$.

## Credit and license

Written by Claude (Anthropic) for FatManLean, 30 December 2026. The mathematics is Part I of [PhaseDesigns.pdf](../PhaseDesigns.pdf). The project's other Lean file, the radius lemma of Part N, is in [Every_Prime/lean](../Every_Prime/lean/README.md). License: [CC BY 4.0](../LICENSE).
