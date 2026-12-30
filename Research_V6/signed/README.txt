Signed character correlations | Update 4

Read Signed-Correlations.pdf. Pages 1 through 4 prove the conditional
bound, pages 5 and 6 explain the fast transform, and pages 7 and 8
give numerical data and the remaining analytical targets. All runs use
the same phase c = 1 for the three corrections. No new certificate.

Run commands from the extracted archive root using Python 3 without -O.

Fast replay with NumPy only
  python3 -B signed/lags.py
  python3 -B signed/replay.py

lags.py reads the 18 stored phase-energy arrays and the summary logs.
replay.py checks the saved table against those arrays and compares all
nine shared steps against the independent quadratic interpolation from
update 3. Budget is the one-third comparison on page 4. At 4441 use
the comparison with the cubic root on page 3 to justify the same budget.
Floating-point comparisons are not mathematical enclosures.

Small direct checks with SciPy and NumPy
  python3 -B signed/test.py

This expands the six slots, compares all comparison phases, directly
sums the character cross terms, and enumerates the allowed triples.
It uses phase-mean/mean.py in the archive for row representatives.

Full numerical reconstruction in a fresh working copy
Requires SciPy, NumPy, GCC, OpenMP and the included toolkit. Extract
the toolkit once. The following commands replace diagnostic outputs
only in that working copy. Keep the downloaded archive unchanged.
  unzip -q Clifford-Fast-4327.zip -d speed
  python3 -B signed/means.py 4441 5011 5023 5059 5077 5113 >signed/means.log
  python3 -B signed/probe.py 5113 4441 5011 >signed/probe.log
  python3 -B signed/probe.py 5023 5059 5077 >signed/extra.log
  python3 -B signed/lags.py >signed/lags.log
  python3 -B signed/replay.py

The probes adapt the original MIT numerical generator (speed/LICENSE-MIT).
Each run_p_i.npz contains a float64 vector named energy. Its indices
are powers of the smallest primitive root, starting with phase 1.
The same relative inputs are used for every phase of a given array.
The probe and extra logs include upper-tail diagnostics, the phase
energy percentile and the selected-phase residual. means.log records
prime, step, mean norm, scaled direction norm product, real direction
cosine and scaled total residual. Last digits may vary by platform.
To rebuild the paper, run pdflatex Signed-Correlations.tex twice
inside signed/. No external data are loaded by these scripts.
