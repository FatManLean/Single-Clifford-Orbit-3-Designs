# Forcing a negative Clifford design resultant

The paper and this verification package address the sign for one-qudit projective 3-designs. The integer checks are for p = 1213. The positivity problem in Section 12 is open.

## Verify the sign in dimension 1213

Extract the files together. Use Python 3.10 or later, NumPy, and g++ with C++20, signed 128-bit integers and the undefined behavior sanitizer. Run the following commands in the extracted directory.

    python3 constants.py
    python3 check.py

The first script checks the numerical constants in the analytic estimates. The second compiles count.cpp in a temporary directory and verifies both points. It uses integer or rational acceptance tests. Floating-point linear algebra proposes congruences whose accuracy is checked with integers. See results.txt for reference output. Small platform-dependent changes to the proposed congruences do not affect the meaning of a pass.

Section 9 uses center.json with the uniform curvature estimate. Section 11 uses second.json with a coarser elementary estimate. Both store real then imaginary amplitude numerators at denominator 2^60 in ascending order of fourth-power residues. The two arguments use the same integer evaluator. The contraction and the transverse intersection argument establish existence of a negative plane. The files do not specify its entries.

## Optional numerical checks

    python3 audit.py
    python3 identities.py
    python3 score.py 1213

The audit repeats the first integer check and evaluates all shifts and frequencies separately. The identity comparison uses direct triple enumeration at six small primes. The last program prints diagnostics after the second and third corrections for every phase class, then averages the values from the third correction. The last program is limited to primes at most 4096 and may require substantial time and memory. The proof in Section 12 does not use this computational limit. The text files with matching names record reference output.

The score calculation uses the full derivative in isometric coordinates on the subspace fixed by fourth-root dilation. Each gradient belongs to this subspace by invariance, so its Gram matrix is unchanged. The computed score is floating point. It is not used to validate the sign in dimension 1213.

## Manuscript

Sign.pdf and Sign.tex contain the research draft and its source. Independent mathematical review is pending. The source uses pdfLaTeX. See LICENSE for reuse terms. No earlier project archive is needed to run the checks.
