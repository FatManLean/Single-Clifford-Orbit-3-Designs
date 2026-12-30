Single Clifford orbit 3-designs
Research supplement and evidence files for FatManLean

Repository snapshot
https://github.com/FatManLean/Single-Clifford-Orbit-3-Designs/tree/406cf9de3b4dda8fbf235d716c3a24fe0d9804e3

The PDF is a compilation. The first 12 pages compare the project discussion
and working papers against that commit. The four appendices are earlier
standalone papers and keep local cross-references and original credits.
The subject is exact single-orbit projective 3-designs in prime dimension.
The general theorem for all primes is open in this collection.

How to use this attachment

1. Extract this ZIP to its own folder. SHA256SUMS lists the members.
   On Linux run sha256sum -c SHA256SUMS from the extraction folder.
2. Each inner ZIP in appendices/ must be extracted separately. Several
   use the same script names. Follow README.txt inside each one.
   Compilers and CPU requirements vary. These offline checks need no
   access to GitHub. Do not run Python with optimization enabled.
3. A. Three-Corrections-replay.zip     PDF pages 13-21
      python3 -B replay.py
      AUDIT=1 python3 -B replay.py
      The latter adds an independent numerical check of six rows.
      This certificate uses its own format. It is not another JSON
      file for the full-support verifier in the main repository.
   B. Six-Characters-replay.zip        PDF pages 22-35
      python3 -B bounds.py
      OPENBLAS_NUM_THREADS=2 python3 -B check.py
   C. Rank-checks.zip                  PDF pages 36-43
      python3 -B replay.py
   D. Two-Steps-replay.zip             PDF pages 44-55
      python3 -B replay.py

Additional checks and source
  Updates.tex is the front section. Compile with pdflatex twice.
  Headers, internal links, page numbers, bookmarks and the single
  embedded archive were applied at export.
  In checks/, run python3 -B character_span.py (standard library).
  The reference to Character-Span.pdf in the original script corresponds
  to pages 6-7 of this supplement. All center numerators and identity
  witnesses are inside the source. There are no external inputs.
  Run OPENBLAS_NUM_THREADS=2 python3 -B compare.py (requires NumPy)
  for the sieve comparison, exact moment example, paired Parseval test
  and individual-phase diagnostics. The phase table is floating point.
  The Gram products used for the moment signs are integer-exact in
  binary64 by the checked absolute-sum bound.
  checks/ also contains the comparison logs, full 4297 replay and
  six-character bounds and spectral run from compilation. Original
  proof archives retain their previous logs. Earlier numerical evidence
  and archived notes have not all been re-run for this comparison.

Historical record
  earlier/reading/ gives direct access to the supporting papers behind
  pages 11-12, with the coverage and open cases as understood in those
  drafts. The counts on page 2 of the supplement supersede them.
  earlier/Incidence.zip is unchanged. Its nested prior/ directories keep
  the original manifests and replay dependencies together. The order is
  Incidence, Degree, Curvature, Continuation, Quartic-Rank,
  Quartic-Correction, Prime-Phase-Designs. Extract the next ZIP under
  prior/ if a historical check requires it. earlier/Sign.zip stands
  alone. earlier/Cancellation/ includes the later source and scalar check.
  Some early drafts have older credits. The cubic construction is credited
  to the Claude-assisted extension as indicated in the repository and
  front section. Read individual license and attribution files in context.

Record of the relevant source hashes at the pinned baseline
  PhaseDesigns.tex
  c728fc146d7b5a326194c1c11847dab969e2ec699849d482255a506c3faa53b1
  Full_Support_1303_2503/toward_every_prime/reduction/Reduction-Note.tex
  5dce3f7e7f03c0778f38861e4dda927548b36a3843b49faf4af73ebdbeba5c61

The bundle is evidence for review. It does not update the repository
or its checksum manifests. No claim of independent peer review is made.
