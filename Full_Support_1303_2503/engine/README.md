# Fast generator and exact verifier

These programs find and check full-support certificates about five to forty times faster than the earlier code. They produced every certificate in [`../certs`](../certs) from 4297 on. ChatGPT (GPT-6 Astra, OpenAI) wrote the generator, the kernel and the verifier; Claude moved them here, wrote `verify_all.py` and `kernel_test.py`, and generated the certificate for 4297. [`receipts.jsonl`](receipts.jsonl) has the exact-check receipt and the SHA-256 of each certificate from 4339 through 5011. [`logs`](logs) has the timing and test records. The toolkit as delivered is in the Git history (commit `848d1ff`, folder `Research_V6/speed`).

You need x86-64 Linux with AVX-512 IFMA (Intel Ice Lake or later, AMD Zen 4 or later), Python 3.10 or later, NumPy, SciPy (generator only) and GCC with OpenMP.

```sh
python3 -B kernel_test.py                      # kernel against the definition, under a minute
python3 -B verify.py ../certs/cert_4297.json   # one certificate
python3 -B verify_all.py                       # all 229; uses ../verify_exact.py where this verifier does not apply
python3 -B batch.py 5023                       # generate and verify the next open prime, into ./certified
```

`verify_all.py` accepts a range, for example `python3 -B verify_all.py 4297 5022`.

## What is different

| File | Job |
| --- | --- |
| `generate.py`, `reduce.c` | Newton's method from the quartic phase with the closed-form derivative held fixed, in floating point. It works on even vectors only, makes one pivoted QR choice of the active coordinates, and rounds to $2^{-52}$. Seconds per prime near 4300. It writes a **candidate**, not a proof |
| `symmetric.c` | The exact test values and Jacobian modulo a prime below $2^{50}$. It uses the symmetry $X_j=X_{-j}$ to do half the shifts and to get both signs of $\sqrt{-1}$ from one transform, and a shorter cyclic convolution with an exact correction |
| `dot.c`, `verify.py` | Signed lifting by the Chinese remainder theorem, then the same inequalities as [`../verify_exact.py`](../verify_exact.py) in rational arithmetic, with the matrix product done in exact 128-bit pieces |
| `batch.py` | Runs the two in order for one or more primes. It tries the phase classes in turn and keeps a certificate only after the exact check passes |
| `verify_all.py` | Checks that `../certs` holds exactly the primes it should, then verifies each file |
| `kernel_test.py`, `selftest.py`, `test_rows.py` | Tests of the kernel, the integer product, the convolution shortcut and the input checks |

The inequalities, the curvature bound and the list of moduli are those of the [note](../Full-Support-Certificates.pdf). The symmetry is used only to evaluate at the center: each active coordinate is still varied on its own. The verifier refuses a center that is not exactly even. That covers all 42 certificates from 4297 on and 14 of the earlier ones. The other 173 need `../verify_exact.py`.

## Tests

- `kernel_test.py` compares `symmetric.c` with a direct enumeration of the line tests at $p=7,13,19,31,37$ (every row, every position, three moduli), and with the stock kernel at six primes from 61 to 1303 (every row).
- `python3 -B selftest.py ../certs/cert_5011.json` tests input rejection, the integer product and both convolution branches.
- The certificate for 4327 passes both this verifier and `../verify_exact.py`, with identical values of the motion, defect, variation and margin.

## Timing

On an AMD EPYC 9V74 with nine CPUs, the search at 4327 took 6.9 s (earlier code 296.7 s) and the exact check 152 s (earlier code 777 s). These are single runs on shared hardware. On two CPUs the check takes roughly 5 to 10 minutes per prime in this range.
