# The Four-Dimensional Topological Surgery Conjecture Is False

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/POXAM.IATJA  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25553530  
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25187086  
**Hexagon:** https://hexagonmath.org/2612.02018  

## Overview

We prove the complete finite-rank free-group dichotomy in four-dimensional manifold topology: topological surgery holds for $F_n$ with $n \in \{0, 1\}$ and free slicing of $n$-component good boundary links holds at $n = 1$ (Freedman and Freedman--Quinn), while both fail for every nonabelian finite-rank free group $F_n$ ($n \ge 2$). This settles the four-dimensional topological surgery conjecture on its own, already at optimal rank $n = 2$, for an oriented smooth four-manifold with vanishing target intersection form and vanishing Wall obstruction in $L_4(\mathbb{Z}[F_2]) \cong L_4(\mathbb{Z})$. Immediately, four-dimensional integral Poincaré transversality fails over $BF_n$ for every $n \ge 2$.

Starting from a high-rank marked chamber, we realize its boundary as zero surgery on an explicit good boundary link, upgrade the obstruction to unmarked $\mathbb{F}_2$-homology graph fillings (excluding free, boundary, and homotopy-ribbon slicing in any $\mathbb{Z}/2$-homology four-ball), and reduce to an explicit two-component good boundary link $L_2 = A \cup J$ via Sidon-difference band fusion, $2$-power cyclic branched covers, and Freedman capping.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_4d-topological-surgery-false/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). The one checked statement (Wall's framed self-intersection symmetrization injectivity on the integral group-ring coinvariant group for 2-torsion-free groups in part 1 of Proposition B.1, the Reidemeister–Schreier free kernel and branch-locus quotient of Section 4.3 and equation 4.3, the 2-adic Sidon-difference distinctness, band-fusion quotient isomorphism to F_2, and sheet-projection recovery of Sections 4.1–4.4 and equations 4.1–4.2, the nilpotent augmentation filtration of the mod-2 group ring of cyclic 2-power groups in Lemma 3.2 and Appendix A, finite 2-group mod-2 lower central series triviality in Lemma 3.4, free-group non-perfection and meridional perfection preservation in Sections 2.1 and 4.4, and the nine-dimensional special linear adjoint span over the rationals in Appendix A) is proved unconditionally using only Lean's three standard axioms. All four-manifold constructions, Kirby calculus, Freedman disk embedding and capping, the high-rank marked chamber realization, four-dimensional Morse theory, Theorems 1.1–1.3, 3.1, and 4.1, and Corollary 1.4 are not formalized as stated.

## Files

- `paper_135-A_A_v3.pdf` — Typeset manuscript (`v3`).
- `paper_135-A_A_v3.tex` — Standalone LaTeX source (`amsart`, compiles cleanly with `pdflatex`).
- `lean/` — Verified Lean 4 formalization companion (pinned at tag [`v2.01`](https://github.com/david44hello/paper_4d-topological-surgery-false/tree/v2.01/lean)).
- `SHA256SUMS.txt` — Cryptographic checksums for the released files.

## Rights

All rights reserved by the author. No license is granted to redistribute or modify the manuscript or source without permission.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:49:01 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
