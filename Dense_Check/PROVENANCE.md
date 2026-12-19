# Inputs to the full-support check

FatManLean supplied the 15 December 2026 research materials generated with Claude. The original archive was named `one_particle_research_v2.zip`. Its SHA-256 digest is

~~~
8d3f23e209604ade19f4223ad15218db481f438adaba011e98bb22c696b4c462
~~~

## Exactly what is included

[source-vectors.zip](source-vectors.zip) contains 107 original data files with their paths and uncompressed bytes preserved. Under `one_particle_research_v2/astra/` it includes both copies of each of the 53 vectors, `prime_solutions/z_<p>.npy` and `prime_solutions/z_<p>.txt`, and `prime_certificates_5_257.json`. Only the prime and the ordered variable indices from that last file enter the comparison. Its floating-point estimates play no role in the integer proof.

From Dense_Check run `python3 -B compare_source.py`. The program checks the bundled ZIP digest, checks that the two encodings agree at binary64 precision, checks every coordinate by integer cross multiplication against centers.json, and checks the selected columns. It reads archive members directly without extracting or executing them. The original full ZIP is also accepted as an optional argument. Comparing the two encodings checks transcription. Neither a checksum nor the comparison authenticates authorship.

## Mixed-test question

The source note was titled *One-particle Clifford 3-designs: independent check of the prime-orbit note, and what changes for composite d*. Section 4, T2(i), asks whether the mixed local tests suffice for odd squarefree dimensions. Its original wording was

> Prove the mixed-test reduction (§2.3) from the local statement V_p = L_p + L_p·P_(12) and the CRT factorization of the operator identity.

[Mixed tests](mixed-tests.md) states the precise criterion and proves it directly by decomposing the label-pair orbits. The proof needs no external notation or unpublished lemma. The [dimension-49 experiment](hybrid49/README.md) includes both original test programs and their local dependencies. The original archive also contains unrelated exploratory material omitted here.
