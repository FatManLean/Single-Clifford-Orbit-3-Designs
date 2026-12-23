# How the centers were found

Not needed to check the proof. Newton's method from the quartic phase $w_c(j)=p^{-1/2}e(-cj^4/p)$ in floating point (`fastnewton2.py`, `fastnewton3.py`), rounding to $2^{-48}$, a pivoted QR factorization to choose the active coordinates, and a first check with a floating-point enclosure of the Jacobian (`rigJ3.py`, `rigJ4.py`, `exactS3.c`). `search_runs.jsonl` is the log of the original runs (margins from that first check and timings).

To find and pre-check one center, for example $p=97$, run from this folder

```sh
python3 -B -c "import certify_full as c; r, cert = c.certify(97); print(r['PASS'], r['margin'])"
```

`run_certs.py` ran the primes in order and wrote `certs/cert_p.json`.
