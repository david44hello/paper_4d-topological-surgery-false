# Unconditional Wall $Q_2(\mathbb{Z}[H])$ symmetrization, Reidemeister–Schreier free kernel, Sidon band-fusion, and $\mathbb{F}_2[C_{2^N}]$ core

The [single compared theorem](RegistryChallenge.lean) proves Wall's framed self-intersection symmetrization injectivity `Q₂(ℤ[H]) ↪ ℤ[H]` for every 2-torsion-free group `H` (Proposition B.1(1)), the explicit Reidemeister–Schreier free basis `FreeGroup (Option (Fin d)) ≃* ker(F₂ → ℤ/dℤ)` and branch-locus quotient `a^d = 1` (Section 4.3, Eq. (4.3)), 2-adic Sidon-difference distinctness modulo `2^{r+1}` with exact band-fusion quotient isomorphism `≃* F₂` and sheet projection recovery (Sections 4.1–4.4, Eqs. (4.1)–(4.2)), the nilpotent augmentation filtration of `𝔽₂[C_{2^N}]` (Lemma 3.2), finite 2-group mod-2 lower central series triviality (Lemma 3.4), free-group and meridional perfection preservation (Sections 2.1 & 4.4), and the full 9-dimensional `SL₂(ℚ)` adjoint span (Appendix A), formalizing the unconditional algebraic core of [*The Four-Dimensional Topological Surgery Conjecture Is False*](https://doi.org/10.5281/zenodo.25187086).

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `SurgeryFalse4D.Proofs.FreeGroupAndChamber`, `SurgeryFalse4D.Proofs.CyclicCoverAndWall`, `SurgeryFalse4D.Proofs.SidonAndBranchedCover`, and `SurgeryFalse4D.Proofs.SurgeryAlgebraAndMorse` (backed by `SurgeryFalse4D.Defs.Core`, with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the proofs and kernel-replay checks, and lists the [11 mapped declarations](CLAIM_MAP.tsv). Topological manifold constructions (Kirby calculus, Freedman disk embedding and `Δ = 1` capping, high-rank marked chamber realization, 4D Morse theory, and the full geometric conclusions of Theorems 1.1–1.3, 3.1, 4.1 and Corollary 1.4) remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 11 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
