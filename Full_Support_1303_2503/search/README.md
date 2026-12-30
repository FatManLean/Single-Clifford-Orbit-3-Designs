# How the centers were found

Not needed to check the proof. Newton's method from the quartic phase $w_c(j)=p^{-1/2}e(-cj^4/p)$ in floating point (`fastnewton2.py`, `fastnewton3.py`), rounding to $2^{-48}$, a pivoted QR factorization to choose the active coordinates, and a first check with a floating-point enclosure of the Jacobian (`rigJ3.py`, `rigJ4.py`, `exactS3.c`). `search_runs.jsonl` is the log of the original runs (margins from that first check and timings).

To find and pre-check one center, for example $p=97$, run from this folder

```sh
python3 -B -c "import certify_full as c; r, cert = c.certify(97); print(r['PASS'], r['margin'])"
```

`run_certs.py` ran the primes in order and wrote `certs/cert_p.json`.

From $p=4297$ on, the centers come from [`../engine/generate.py`](../engine/README.md), which replaces the programs here for new primes.

From $p=2671$ through 4273, except 2677, the centers come from `candidate.py`. It keeps the closed-form Jacobian at the quartic phase fixed (code in `../toward_every_prime`), takes the active coordinates from a cyclic window of positions, and corrects them against exact test values (`sumsV.c`, which needs AVX-512 IFMA). If the narrow window holds too few coordinates or gives a badly conditioned system, the window is widened (as at 3673, 3697, 3769 and from 3793 through 4093). The correction stops once the predicted Kantorovich quantities leave a wide margin. Rounding is to $2^{-48}$ for 2671 and 2683 and to $2^{-46}$ after that. For one center, run

```sh
python3 -B candidate.py /tmp 2689 && python3 -B ../verify_exact.py /tmp/cand_2689.json
```
