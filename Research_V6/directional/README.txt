Single Clifford orbit designs | Directional corrections | Research update 2

Start with Directional.pdf. The first two propositions concern the three
constant-phase lines. The remaining three describe the quadratic kernels,
their resonances and an averaged bound. The three-step inequality and the
universal theorem are open. The 5113 experiment is not a certificate.

Run from the root of the extracted research archive, with no prior speed
directory. Python 3, NumPy, SciPy, GCC with OpenMP, and unzip are used.
The large diagnostics reuse code from the toolkit (see speed/LICENSE-MIT).
They do not invoke its certificate generator or modify certificates.

  unzip -q Clifford-Fast-4327.zip -d speed
  python3 -B directional/check.py
  python3 -B directional/fibers.py
  python3 -B directional/directions.py 97 --split
  python3 -B directional/directions.py 4441 5011 5113 --split

The first two scripts are small direct checks. The latter two commands
evaluate numerical diagnostics. Omit --split to skip degree interpolation.
Reference outputs are check.log, fibers.log, resonances.log and degrees.log.
Large diagnostics were originally run separately. The bundled directions.py
combines the two evaluations. The resonances log includes a 97 smoke test.
Finite checks do not replace the proofs. Numeric output may vary by platform.

Compile with pdflatex twice from this directory. The SHA256SUMS at the
archive root covers the new files. The previous manifest is preserved as
directional/original-SHA256SUMS with paths relative to the archive root.
