# Sampling rank in dimension 49

From the repository root, run

~~~sh
python3 -B Dense_Check/hybrid49/replay49.py
~~~

This optional experiment needs Python 3.10+, NumPy and a C99 compiler on a POSIX system. The tested combination was Python 3.12.16, NumPy 2.3.5 and GCC 14.2.0 on Linux. Set CC to a compiler executable if the default cc is unavailable. A temporary directory must allow execution. The runner compiles the label generator and discards the executable and label cache after the run. The exact prime checks have no such dependencies.

## Method

Both programs use the same 72 unit vectors obtained by normalizing independent complex Gaussian samples. The call is `run(49, seed=62016)` in each module. Each uses NumPy’s default_rng with seed 62016 + 49 = 62065. The table in htables_49.json supplies the comparison value M = 16 and determines the number of samples, 2M + 40. It does not set the measured ranks.

The label generator partitions ordered pairs under simultaneous determinant-one transformations. The programs evaluate 161 orbit sums. The first tests line multiplicities and ordinary determinant fibers. The second adds indicators that restrict the row space of the pair matrix modulo 7 to a chosen line while fixing its determinant modulo 49.

Every matrix includes a constant column. The programs discard columns with norm at most 1e-10 times the largest column norm, normalize the remaining columns, and count singular values greater than 1e-9 times the largest. The reported ranks are numerical and may be sensitive to floating-point libraries.

| Columns tested | Expected sampled rank |
| --- | ---: |
| Lines | 14 |
| Lines and ordinary fibers | 14 |
| Lines, ordinary fibers and hybrids | 16 |
| All orbit sums | 16 |

The last line should read `PASS sampled ranks at d = 49`. Timings vary. No exact rank or existence result follows from this experiment.

## Origin

The programs in astra/, orbit_labels.c, ope_fast.py, threshold.py and htables_49.json are the original files for this experiment from the research archive described in [the provenance record](../PROVENANCE.md). The wrapper fixes the dimension, seed, dependencies and expected outputs for this comparison. Run the wrapper, since the original scripts default to a different seed.
