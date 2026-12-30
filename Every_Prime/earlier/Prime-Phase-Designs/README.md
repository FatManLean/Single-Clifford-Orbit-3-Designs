# Cubic and quartic phases for Clifford orbit 3-designs

Read [Prime-Phase-Designs.pdf](Prime-Phase-Designs.pdf) first. The [LaTeX source](Prime-Phase-Designs.tex) uses pdfLaTeX. This is a research draft awaiting independent mathematical review. Nothing here requires a private archive or a network connection to check the certificates.

## What the results establish

The question concerns the uniform orbit of rays of a pure state under the one-qudit Clifford group in prime dimension. The target is equality of the full third state moment with the Haar third moment.

- Theorem 1 and Section 9 give a formula and a continuous family of full-size single orbits for every prime at least 5 congruent to 2 modulo 3. Section 3 also gives a real solution after a Fourier transform.
- For a prime congruent to 1 modulo 3, Theorem 1 proves exactness of a mixture with three equal orbit weights. Theorem 2 excludes a particular single-orbit cubic construction from 19 onward. It leaves the general question open.
- Theorem 3 gives a universal quartic phase with an exact stabilizer admixture of weight 4/p². Theorem 4 rigorously places a symmetric exact single-orbit solution within 3/(5√p) of this state for each of the 46 primes congruent to 1 modulo 3 through 523.
- Section 7 and the previous sparse data independently give real solutions for these same 46 primes. The 21 extension records overlap with Theorem 4. Do not add these counts together.
- The combined coverage is all 99 primes through 523, including the known qubit and qutrit cases, and every larger prime congruent to 2 modulo 3. The next prime outside this coverage is 541. Nothing in the finite calculation proves the missing uniform estimate in Section 6.

## Replay from an extracted folder

Use Python 3.10 or newer with NumPy. Run commands from the folder containing this file. No dependency is downloaded by the scripts.

~~~sh
python3 -B replay.py
~~~

This basic run checks SHA-256 digests and inventories, verifies the exact phase counts and cubic-row permutation checks, and reruns both earlier 53-prime proofs. For a sample of the new proofs or the complete set, install a C++17 compiler named g++ and the GMP development libraries including gmpxx. The runner builds temporary executables.

~~~sh
python3 -B replay.py --sample --jobs 2
python3 -B replay.py --full --jobs 4
~~~

The sample checks the complex certificates at 7, 13, 19 and 271 and the real one at 271. The full run recomputes 46 symmetric complex and 21 real certificates. It also runs a separate finite-field audit of every new sextic and one directional derivative per sextic. Use --no-modular to omit that additional comparison. Integer recomputation is substantially more expensive than the basic run. A match to a digest alone never establishes a mathematical inequality.

## Reading the certificates

The input center is a rational approximation. An exact solution is guaranteed in the specified box by the contraction proof. In each new centers.json, p is the prime, D is the denominator, x is an integer vector and active gives zero-based variable indices. In quartic/, distinct fourth powers are ordered by increasing least nonnegative residue. Real components precede imaginary components. In extension/, variables are the real coordinates in computational order.

The results.txt columns give p, the number of equations including normalization, an upper bound for motion in units of 10⁻¹⁸, and an upper bound for the contraction factor in units of 10⁻⁹. The quartic file also gives a Euclidean distance bound in units of 10⁻⁸. The modular logs give p, the auxiliary prime, the number of sextics and the outcome. The arithmetic proofs use freshly computed integer inequalities. No optimizer, stored inverse or modular congruence is trusted for a new certificate.

| File | Purpose |
| --- | --- |
| test_identities.py | Direct integer histograms for all 155 ratio classes across primes 5 through 83 |
| check_arc.py | Tests the special cubic row for every nonzero cubic coefficient and every quadratic coefficient up to 101 in the one-coset class |
| orbit_test.py | Numerical third frame potential by full Clifford enumeration at 5, 7, 11, 13, 17 and 19 without line tests |
| previous/verify.py and previous/midpoint.py | Two exact evaluations of the earlier sparse certificates |
| extension/check.py and extension/rows.cpp | Pure Python verifier and optionally accelerated real convolution |
| extension/alternate.py and extension/crosscheck.py | Weyl comparison modulo a prime and integer comparison of one entire Jacobian row per case |
| quartic/verify.py and quartic/complex_rows.cpp | Exact symmetric complex certificates with a distance bound |
| quartic/audit.py | Separate Weyl evaluation modulo a prime using all shifts |

For separate checks independent of the runner and its digest list, use the following commands. The first command needs only the Python standard library and may take substantial time. The remaining commands use GMP.

~~~sh
python3 -B extension/check.py --jobs 4
g++ -O3 -std=c++17 extension/rows.cpp -o extension/rows -lgmpxx -lgmp
python3 -B extension/check.py --fast --jobs 4
python3 -B extension/alternate.py
python3 -B extension/crosscheck.py
g++ -O3 -std=c++17 quartic/complex_rows.cpp -o quartic/complex_rows -lgmpxx -lgmp
python3 -B quartic/verify.py --jobs 4
python3 -B quartic/audit.py
~~~

## Discovery and attribution

The floating-point run in [continuation.txt](continuation.txt) is separate from the proof. Run `OPENBLAS_NUM_THREADS=1 python3 -B continuation.py` to repeat it with NumPy. Rounding can vary across platforms. Rank defect counts singular values at or below 10⁻⁷. Displacements are Euclidean. The instantaneous Jacobian is recomputed after each update.

The optional searches also need SciPy. Run `OPENBLAS_NUM_THREADS=1 python3 -B quartic/search.py` to propose symmetric centers in a new directory. For an alternative real search, compile extension/rows as above and run `OPENBLAS_NUM_THREADS=1 python3 -B extension/search.py 271`. The original real centers were located using the earlier solver developed with Claude, with a normalized Gaussian start, Newton updates and pivoted QR for column selection. The alternative search uses FFTs and may produce different valid centers. All inputs needed for verification are bundled.

FatManLean directed this research. ChatGPT developed the new arguments, programs and draft, and used Wolfram Language to cross-check selected algebra. The manuscript gives the mathematical references.

The files in previous/ are excerpts of FatManLean, [One Clifford orbit in 53 prime dimensions](https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/tree/be94faa9bbb1348565289c967c9135f7405657ff), commit be94faa, unmodified except that their license files now state Apache 2.0. Everything in this folder, code included, is under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). The new real checker adapts the dense checker from that project. See LICENSE.
