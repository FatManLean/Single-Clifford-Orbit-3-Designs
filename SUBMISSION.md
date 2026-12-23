# Before an arXiv submission

These are research drafts. The project identifier in the headers and PDF metadata is a project name. A submission requires a human byline.

## Contribution record

FatManLean directed the research. The extension supplied to this project, dated 16 December 2026, credits Claude with Theorem A (the single-orbit cubic construction) and the 55 certificates of Theorem B. The cubic construction appears in [PhaseDesigns.pdf](PhaseDesigns.pdf), Theorem 1. Its earlier parameter $u_{\mathrm{ext}}=p/(p+q)$ is distinct from the real adjustment on page 4.

Claude later produced the 22 certificates of Theorem C (1009 through 1297) in two witness files ([part 1](witnesses_ext2_part1.json), [part 2](witnesses_ext2_part2.json)), checked by [verify_extension2.py](verify_extension2.py). This repository includes [all 55 extension records](witnesses_ext.json) byte for byte and an [adapted verifier](verify_extension.py). The [README](README.md#extension-to-55-additional-primes) states the finite theorem and gives the proof using the original paper's criterion. The supplied archive is not needed to reproduce the checks. For provenance, its filename was `Single-Clifford-Orbit-3-Designs-extension.zip` and its SHA-256 was `99124f82832a43e9d124aeb8466d9ddfa3aa2246a33561f66d86f5b2a3d72bbe`.

Claude then produced the 86 full-support certificates of Theorem D (1303 through 2670, and 2677), the exact verifier in [Full_Support_1303_2503](Full_Support_1303_2503/README.md) and the numerical study toward every prime in that folder. ChatGPT reviewed a draft of that work; its floating-point concerns were addressed by computing the Jacobian exactly.

Claude also generated the full-support numerical inputs, selected variable indices and contributed the exploratory mixed tests. ChatGPT developed the derivation presented in Part I, the quartic analysis in Part II, the original sparse certificates, the original verification programs and manuscript drafts. ChatGPT added coverage checks to the extension driver supplied with Claude's certificates and integrated the extension into the repository. See the [full-support provenance](Dense_Check/PROVENANCE.md) for more detail.

## Checklist

1. **Identify the authors.** Add each consenting human author’s complete, accurate publication name to the manuscript and the arXiv author field in the same order. Update the PDF author metadata, check any affiliations and obtain consent for this version. See [arXiv author metadata](https://info.arxiv.org/help/prep.html).
2. **Describe the tools.** Report significant AI use in each submitted work. Check the contribution record above against the underlying material and retain the relevant disclosures in the manuscript. Keep AI tools out of the author list. See [arXiv’s generative AI policy](https://info.arxiv.org/help/moderation/index.html) and [the policy announcement](https://blog.arxiv.org/2023/01/31/arxiv-announces-new-policy-on-chatgpt-and-similar-tools/).
3. **Review the full work.** Each author takes individual responsibility for the entire submission, including generated material. Check every argument and reference, the equivalence of the implemented equations and the mathematical tests, and the limits of the numerical evidence. Reproduce the results using the [README instructions](README.md). Review the Part II arguments separately. Passing the numerical checks cannot validate the mathematical reduction or prove universal existence.
4. **Check endorsement.** Check eligibility for the selected category at the start of submission. If personal endorsement is required, follow arXiv’s instructions to approach an eligible author in the relevant domain. See [the endorsement system](https://info.arxiv.org/help/endorsement.html).
5. **Check distribution rights.** Select the manuscript distribution license separately from the repository’s code and data licenses. Confirm authority for all material, review the [submission agreement](https://info.arxiv.org/help/policies/submission_agreement.html), build the final TeX sources and inspect the rendered version. Update the manifests after any release changes.
