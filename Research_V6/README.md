# Research V6: certificates through 5011 and progress toward every prime

**Research draft. Independent review is pending.** ChatGPT (GPT-6 Astra, OpenAI) wrote this work under FatManLean's direction, starting from commit `406cf9d` of this repository. It was added here on 29 December 2026. Claude (Anthropic) reviewed it; see [REVIEW.md](REVIEW.md).

**Start with [Clifford-Research-V6-Complete.pdf](Clifford-Research-V6-Complete.pdf)** (104 pages, 25 MB). It collects every note below, with the certificates attached.

## What is new

**Finite results**

- **42 more primes.** One Clifford orbit suffices for every prime from 5 through 5022. The 42 new cases $p\equiv1\pmod3$ run from 4297 through 5011, and the first open case is **5023**. The certificates are in [Full_Support_1303_2503/certs](../Full_Support_1303_2503/certs).
- **A fast generator and exact verifier.** At 4327 the search is 43 times faster and the exact check 5 times faster than before. The programs in use are in [Full_Support_1303_2503/engine](../Full_Support_1303_2503/engine/README.md).
- **A second proof at 4297** by a different method: three explicit corrections from the quartic phase with $c=5$ ([replay-4297](replay-4297), PDF pages 14–22).

**Results for every prime of a class**

| Statement | Range | PDF pages |
| --- | --- | ---: |
| The averaged derivative at the quartic phases has full rank ($\bar G$ is positive definite) | every $p\equiv1\pmod3$ | 23–26 |
| One explicit step leaves at most .927, .954 or .971 of the error for $p\equiv7,19$; $13$; $1\pmod{24}$ (before: .958, .970, .981) | $p\ge1213$ | 28–32 |
| Every quartic phase has a derivative of full rank | $p<256441$ | 42–44 |
| Changing the phase of one coordinate gives full rank for all but finitely many angles, with an explicit good choice | every $p\equiv1\pmod3$ | 37–41 |
| The mean over phases of the quadratic error has an exact norm, below 6.71; the centered part and the cubic term have root-mean-square bounds | $p\ge5011$ | 70–77, 90–92 |
| An explicit correction with no matrix inverse has displacement below $1/(3\sqrt p)$ and scaled linear error below .571 | $p\ge5011$, $p\equiv7,19\pmod{24}$ | 97–102 |
| Squared off-diagonal entries of a column of $\bar G$ sum to $1/6+O(p^{-1/2})$, or $1/3+O(p^{-1/2})$ for the isotropic column | every $p\equiv1\pmod3$ | 100–102 |

**Sufficient tests for the open cases.** Each one would give a design at a prime where it holds. None is proved for all primes.

| Test | PDF pages |
| --- | ---: |
| Three corrections, then a comparison of the residual and derivative direction by direction | 16–17 |
| Size of the displacement, residual and least singular value at one corrected state | 33–35 |
| Two regularized corrections, then one trace inequality (certified at 1303, 1321, 1381 and 1459) | 45–56 |
| Signed character sums: variance and triple norm | 79–86 |
| The three residual ratios together | 87–89 |
| One correction only, for $p\equiv7,19\pmod{24}$ | 94, 103 |

**Dead ends, with reasons.** Four moments of $\bar G$ cannot give a spectral gap (page 11). A fixed space of five characters works at 7, 13, 19, 31, 37 and 43 and provably fails at 271 and 313 (pages 7–8). No finite number of the regularized steps is exact (page 6). Phase averages alone cannot select a good phase (page 12).

## Where everything is

| Path | Contents |
| --- | --- |
| [Clifford-Research-V6-Complete.pdf](Clifford-Research-V6-Complete.pdf) | The whole edition, with 88 attachments |
| [Single-Clifford-Supplement.pdf](Single-Clifford-Supplement.pdf) | The 55-page supplement: comparison with the repository, then appendices A to D |
| [supplement-sources](supplement-sources) | The source archive attached to the supplement, fully unpacked: replay code for appendices A to D, the independent checks, and nine earlier papers with their code |
| [Certificate-4327.pdf](Certificate-4327.pdf), [cert_4327.json](cert_4327.json) | The certificate at 4327 and how the fast verifier works |
| [extension](extension), [results.csv](results.csv), [STATUS.txt](STATUS.txt) | 40 certificates from 4339 through 5011, each with a receipt, a check log and a generation log |
| [directional](directional/README.txt) | Update 2, *Directional corrections at a quartic phase* |
| [phase-mean](phase-mean/README.txt) | Update 3, *Phase averages and Newton directions* |
| [signed](signed/README.txt) | Update 4, *Signed character correlations*, with 18 saved energy arrays |
| [product](product/README.txt) | Update 5, *Joint residuals and cubic averages* |
| [lift](lift/README.txt) | Update 6, *An explicit correction at the chosen phase* |
| [speed](speed/README.txt), [Clifford-Fast-4327.zip](Clifford-Fast-4327.zip) | The fast toolkit as delivered, with timing logs |
| [replay-4297](replay-4297/README.txt) | Verifier and centers for the three-correction proof at 4297 |
| [history](history) | Reading guides and checksum lists of versions 2 to 6 |
| [Review](Review) | Integrity checker for this folder and the script that built the 104-page PDF |
| [FILES.tsv](FILES.tsv) | Every file: size, SHA-256 and any copy elsewhere in the repository |

The delivered files are unchanged. From this folder, `sha256sum -c SHA256SUMS --quiet` checks all 312 of them. Added here: this page, `REVIEW.md`, `FILES.tsv` and `supplement-sources/`.

`supplement-sources/` replaces each inner ZIP by a folder with the same contents. Some of the older replay drivers look for the ZIP of the previous paper; to run those, extract `Single-Clifford-Sources.zip` from the supplement PDF instead (`pdfdetach -saveall Single-Clifford-Supplement.pdf`).

## Run the checks

From this folder, with Python 3.10 or later, NumPy, SciPy and GCC. The `speed/` folder is already unpacked, so skip the `unzip` lines in the older notes.

```sh
python3 -B ../Full_Support_1303_2503/engine/verify.py extension/cert_5011.json   # one certificate
python3 -B lift/check.py          # column sums and constants of update 6, under a minute
python3 -B lift/direct.py         # the explicit correction against a direct derivative
python3 -B product/aggregate.py   # update 5 from the saved arrays
python3 -B signed/replay.py       # update 4 from the saved arrays
python3 -B phase-mean/check.py    # update 3
python3 -B directional/fibers.py  # update 2
(cd supplement-sources/appendices/Rank-checks && python3 -B replay.py)
(cd supplement-sources/appendices/Six-Characters-replay && python3 -B bounds.py && python3 -B check.py)
(cd replay-4297 && python3 -B replay.py)      # the three-correction proof, tens of minutes
```

Older notes in this folder keep the coverage they had when written. The current range is on this page and in the [project README](../README.md).
