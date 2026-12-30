# Transfer IV · Reproduction guide

## Main result

Read Transfer-IV.pdf. V1–V6 contain the analytic argument for all four classes, with missing uniform estimates identified on V6. V7–V10 cover a finite test at a single supplied center. No Lean theorem has been added. The source is included. Compile Transfer-IV.tex twice with pdflatex and the same packages as Transfer III.

## Replaying the evidence

Use Linux x86-64 with Python 3.10+, NumPy and a C++20 compiler with OpenMP. The arithmetic assumptions in V9 include ordinary IEEE binary64 operations and conventional binary64 dot products. Leave assertions enabled. No network access or numerical optimizer is needed.

Run from this directory with `sh replay.sh`. This builds a local executable called mark and creates a temporary derivative record beside the dyadic center. Allow several minutes. The included log files record the original run. The large intermediate record and machine-specific executables are excluded. The acceptance tests are deterministic inequalities. Proposal factors or final displayed digits can vary across numerical libraries.

- bounds.py checks the scalar inequalities with rational arithmetic.
- small.py compares raw values and shared-coordinate derivatives with direct finite-field sextic enumeration at 13, 37 and 73. This is an independent numerical diagnostic.
- driver.py constructs the roots and coordinate weights from the input. mark.cpp forms the fixed-point values and controlled-error derivative. The finite evidence depends on the error argument and the specified arithmetic model.
- verify.py checks the derivative and directional inequalities using the stored center and fresh record. Use replay.sh on third-party inputs so the record is always regenerated from the center.

## Optional numerical search

Use a clean working copy to avoid replacing the supplied center. Install SciPy as well as NumPy. From that copy run

```sh
g++ -std=c++17 -O3 -march=native -fopenmp -fPIC -shared lines.cpp -o eval.so
python3 -B propose.py 5113,23 5113,1 5113,5 5113,11 5077,1 5023,1
```

This generates proposals for both stages at each listed phase. Only center5113-11-2.json is needed for the finite proof. The printed K=100 ratio uses the starting singular value and a frozen step as a diagnostic. It is not a certificate test. No claim about exact equality to an unrounded iterate is made.

## Project references

[Lean definitions](https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/tree/main/Lean) and [project papers](https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs), especially Toward every prime Part C and PhaseDesigns P1. The T references in the PDF refer to Transfer.pdf in the archive root. The phase obstruction is in Transfer-III/Transfer-III.pdf.

New content in this directory is licensed under Apache 2.0. See LICENSE.

## Additional numerical audit

After replay, run `python3 -B audit.py` with SciPy installed. This uses full shifts and ordinary complex FFTs to recompute one repeated, one ordinary and one isotropic row at the actual 5113 center. The log compares the raw gradients and values before centering. This audit is separate from the acceptance argument.
