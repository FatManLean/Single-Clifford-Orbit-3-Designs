Single Clifford orbit 3-designs
Fast generation and exact verification for the FatManLean project

The included proof covers p = 4327. The first remaining split prime after this case
is 4339. The intervening prime 4337 is covered by the cubic theorem.

Quick start on x86-64 Linux
---------------------------
Use a directory where you can compile C. Install Python 3.10+, NumPy, SciPy and
GCC with OpenMP. No network access or model is needed during the computation.
The fast exact verifier requires AVX-512 IFMA. For a portable check use the stock
verifier below on a machine with a compatible Linux toolchain. It can be slow.
Keep Python assertions enabled. The tested configuration is in logs/system.json.

Verify the included certificate with either command

    python3 -B engine/verify.py cert_4327.json
    OPENBLAS_NUM_THREADS=3 python3 -B original/verify_exact.py cert_4327.json

Generate AND verify the next split prime

    python3 -B batch.py 4339

Process the next five split primes, starting at 4339

    python3 -B batch.py 4339 --count 5

The plan is 4339, 4357, 4363, 4423, 4441. Append --plan to list the range
without computing it. The batch driver tries the distinct quartic phases until
one produces a proposal. If all proposals fail or verification fails, it stops
at that prime. A failure is inconclusive. Only a positive exact check, including
the full-support test, creates a certificate in certified/. Per-stage logs and
a JSON receipt are saved. A second invocation skips a completed file when the
recorded digest and success flags match. This is a local resume check. Re-run
an exact verifier to validate any file received from someone else.

Use --out DIRECTORY to change the destination, --workers 3 to reduce concurrent
moduli and memory use, or --stock to use the original exact verifier. The stock
checker sets its own thread count. On machines without IFMA, original/ includes
its two scalar reference programs. Its CPU detection reads /proc/cpuinfo.
The fast path is for even integer centers only. Use the stock path for a
general center, including earlier repository certificates.

For a separate generation-only benchmark in an empty folder named work

    mkdir work
    python3 -B engine/generate.py 4327 --out work

This standalone command writes a CANDIDATE, which needs verification. It will
not overwrite a file. The default phase is 1, the dyadic denominator is 2^52.
Change --phase or --bits if needed. The working memory increases with the
dimension and the number of parallel moduli. Start with fewer workers when
memory is tight. The input cap of 16381 is a safety limit, not a performance
claim. The full optimized case tested here is 4327, with 9 visible CPUs.
Numerical proposals can differ across platforms. Only the exact check counts.

Measured runs
-------------
Search, repository       4m 56.672s
Search, accelerated      0m 06.914s
Check, repository        12m 57.001s
Check, accelerated       2m 32.339s
Accelerated total        2m 39.253s

The accelerated stages above are summed. Independent startup and compilation
are included. On this run the search ratio was 42.91x and the check ratio was 5.10x.
Both exact checks used cert_4327.json. They were run sequentially, including
compilation. The stock verification run overlapped a separate short row-level
consistency check and some small development tests, so this is an observed
comparison on a shared host, not a controlled benchmark. The two generation
programs produce different centers and use different precision and stopping
rules. No benchmark time here is a promise for a different machine or prime.

Evidence and reproducibility
----------------------------
Certificate SHA-256
12741a0613d279530d578d6fa4dcce5a8a49154b44fb581913b3c3dbd93e5ba8

    sha256sum -c SHA256SUMS
    python3 -B engine/selftest.py cert_4327.json

Optional residue comparison against both signs of the original kernel

    gcc -O3 -march=native engine/symmetric.c -o symmetric
    python3 -B engine/test_rows.py cert_4327.json ./symmetric

Reproduce the stock generator comparison in a different empty directory

    mkdir stock
    OMP_NUM_THREADS=8 OPENBLAS_NUM_THREADS=3 python3 -B original/search/candidate.py stock 4327

This produces a separate stock proposal. The comparison of exact verification
times deliberately uses the identical accelerated JSON for BOTH verifiers.
No precompiled executables are shipped. Use the original verifier with a file
argument, since its no-argument mode looks for the old 187-file archive.

The original source files were downloaded from
https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/tree/406cf9de3b4dda8fbf235d716c3a24fe0d9804e3/Full_Support_1303_2503
and checked against that folder's SHA256SUMS. original/UPSTREAM-SHA256SUMS
is the subset for the bundled code. The mathematical references are the
full-support note there and PhaseDesigns.tex in the project root. The code
uses the project's MIT terms in LICENSE-MIT. The project was directed by
FatManLean. The acceleration and comparison were developed with ChatGPT.
The new center and logs are provided for research review. No license changes
to the repository or its papers are implied.

This ZIP is a standalone research package. It does not replace GitHub files
or change the original 187-prime coverage check.
