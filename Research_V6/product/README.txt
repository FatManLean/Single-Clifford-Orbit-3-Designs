Joint residuals and cubic averages | Research update 5

Read Joint-Residuals.pdf. Pages 2-3 give a three-step sufficient test.
Pages 4-6 prove the fixed-input cubic bound. Pages 7-8 give one-step
tests. Pages 9-10 compare the conditions with numerical data at c = 1.
Proofs are drafts for independent review. No new interval certificate.

Quick replay from the extracted archive root with Python 3 and NumPy
  python3 -B product/aggregate.py
  OPENBLAS_NUM_THREADS=1 python3 -B product/cubic.py

Keep assertions enabled. The aggregate replay reads all 18 arrays from
signed/ plus its lags.log. The first table uses all three steps. In order
the columns give p, mean of S, variance allowance, L, B, sqrt(L)+B,
the product comparison, its implied e3 comparison, and observed e3.
The second table uses only the first correction in the two classes of
page 8. It compares U1 and R0 with the threshold. U2 is analytical only.
The scalar tests use fractions, including upward square root bounds for
U1 on the stored inputs. Rounded input data carry no rigorous enclosure.
cubic.py checks the representative changes, translation kernel Gram
entries and cubic coefficient interpolation in six small fields.

Optional derivative reconstruction on Linux
  unzip -q Clifford-Fast-4327.zip -d speed
  python3 -B product/probe.py 97 5113
  STEPS=1 python3 -B product/probe.py 5023

Extract the toolkit once in a fresh copy. Requires NumPy, SciPy, GCC,
g++, OpenMP and FFTW3 (libfftw3.so.3). Default is three corrections.
probe.py adapts the enclosed MIT toolkit (speed/LICENSE-MIT). It
builds a temporary shared library using deriv.cpp and the toolkit's
reduce.c. Logs are run.log and first.log. Small last-digit differences
may occur between machines. Here "distance" is sqrt(p) times distance
from the initial phase, "scaled" is the residual ratio R_i, and "amp"
is correction norm divided by preceding residual norm. The defect is
the matrix D of page 10 at the selected step. The derivative comparison
uses two random even unit directions generated from a fixed seed.

Build the note with two runs of pdflatex Joint-Residuals.tex inside
product/. No network access is required for any of the replays.
