# Reading the unconditional Wall $Q_2(\mathbb{Z}[H])$, Reidemeister–Schreier, Sidon band-fusion, and $\mathbb{F}_2[C_{2^N}]$ theorem

[SurgeryFalse4DTarget.surgery_false_4d_wall_reidemeister_sidon_and_f2_core](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) formalizes the unconditional algebraic-topology, group-ring, Wall-surgery, Reidemeister–Schreier, Sidon band-fusion, and `SL₂(ℚ)` adjoint core of [*The Four-Dimensional Topological Surgery Conjecture Is False*](https://doi.org/10.5281/zenodo.25187086). See the [public v1.03 source](https://github.com/david44hello/paper_4d-topological-surgery-false/blob/0469ffbaf9bc8ba3084004d484a42b7a5baef4a3/paper_135_v1.03.tex), Sections 2.1, 3.2–3.5 (Lemmas 3.2 & 3.4), Sections 4.1–4.4 (Eqs. (4.1)–(4.3)), Appendix A, and Appendix B.2 (Proposition B.1(1)).

## Setting and Mathlib primitives

The compared statement in [RegistryChallenge.lean](RegistryChallenge.lean) imports only Mathlib (`Mathlib.Algebra.MonoidAlgebra.Basic`, `Mathlib.Data.Finsupp.Basic`, `Mathlib.Data.ZMod.Basic`, `Mathlib.GroupTheory.Commutator.Basic`, `Mathlib.GroupTheory.FreeGroup.Basic`, `Mathlib.GroupTheory.QuotientGroup.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.RingTheory.Ideal.Span`) and uses zero custom definitions, zero custom interface structures, and zero custom axioms.

The [proof](RegistrySolution.lean) uses the same nine Mathlib public imports and privately imports only the unconditional modules `SurgeryFalse4D.Proofs.FreeGroupAndChamber`, `SurgeryFalse4D.Proofs.CyclicCoverAndWall`, `SurgeryFalse4D.Proofs.SidonAndBranchedCover`, and `SurgeryFalse4D.Proofs.SurgeryAlgebraAndMorse` (backed by `SurgeryFalse4D.Defs.Core`), plus `Mathlib.Tactic.FinCases`.

## Structure of the theorem and proof

1. **Wall's framed self-intersection symmetrization injectivity `Q₂(ℤ[H]) ↪ ℤ[H]` (`CyclicCoverAndWall`, Proposition B.1(1)).**
   - Proves every free group `FreeGroup α` is 2-torsion-free (`g * g = 1 → g = 1`), and for every 2-torsion-free group `H`, symmetrization `μ ↦ μ + μ̄` induces a well-defined injective additive homomorphism `(ℤ[H] ⧸ ⟨g - g⁻¹⟩_add) →+ ℤ[H]`.
2. **Reidemeister–Schreier free basis of `ker(F₂ → ℤ/dℤ)` and branch-locus quotient `a^d = 1` (`SidonAndBranchedCover`, Section 4.3, Eq. (4.3)).**
   - Explicitly constructs `FreeGroup (Option (Fin d)) ≃* ker(F₂ → ℤ/dℤ)` (`none ↦ a^d`, `some j ↦ a^j x a^{-j}`) and the quotient `q : eps.ker →* FreeGroup (Fin d)` with `q.ker = normalClosure {a^d}` sending `a^h (a^s x a^{-s}) a^{-h}` to `x[(h + s) mod d]`.
3. **Sidon differences, band-fusion quotient isomorphism `≃* F₂`, and sheet projection (`FreeGroupAndChamber` & `SidonAndBranchedCover`, Sections 4.1–4.4, Eqs. (4.1)–(4.2)).**
   - Proves all ordered nonzero 2-adic Sidon differences `s_j - s_i` (`s_i = 2^i - 1`, `d = 2^{r+1}`) satisfy `0 < |s_j - s_i| < d / 4` and are pairwise distinct modulo `d`, constructs the exact band-fusion quotient isomorphism `≃* FreeGroup (Fin 2)`, and builds the sheet projection `π : FreeGroup (Fin d) →* FreeGroup (Fin r)` recovering sheet `0` and isolating at most one component on every nonzero sheet `h ≠ 0`.
4. **Nilpotent filtration of `𝔽₂[C_{2^N}]`, finite 2-group mod-2 LCS, perfection, and 9D `SL₂(ℚ)` adjoint span (`CyclicCoverAndWall`, `FreeGroupAndChamber`, `SidonAndBranchedCover`, `SurgeryAlgebraAndMorse`).**
   - Establishes `u^{2^N} = 0`, `I_{t+1} ≤ I_t`, `u · I_t ≤ I_{t+1}`, and `finrank = 2^N` in `𝔽₂[C_{2^N}]` (Lemma 3.2), `mod2LCS P k = ⊥` for every finite 2-group of order `2^k` (Lemma 3.4), non-perfection of nontrivial free groups and meridional perfection preservation (Sections 2.1 & 4.4), and `det ≠ 0` for the `9 × 9` adjoint matrix of 9 explicit unipotent products in `SL₂(ℚ)` (Appendix A).

## Scope boundary

Topological manifold constructions (Kirby calculus, Freedman disk embedding and `Δ = 1` capping, high-rank marked chamber realization, 4D Morse theory, and the full geometric surgery and Poincaré transversality conclusions of Theorems 1.1–1.3, 3.1, 4.1 and Corollary 1.4) remain outside this comparison.

The [claim map](CLAIM_MAP.tsv) lists the sole compared theorem together with 10 unconditional component declarations in `SurgeryFalse4D`.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice, and quotient soundness. The independent statement module [RegistryChallenge.lean](RegistryChallenge.lean) has one deliberate placeholder warning (line 76 / line 178) and is excluded from proof replay; the solution and component library compile with zero warnings and zero open proofs. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time, and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server, and private parts of the 7 proof modules (`SurgeryFalse4D`, its 5 submodules `Defs.Core`, `Proofs.FreeGroupAndChamber`, `Proofs.CyclicCoverAndWall`, `Proofs.SidonAndBranchedCover`, `Proofs.SurgeryAlgebraAndMorse`, and `RegistrySolution`; 6 replayed modules and 1 confirmed declaration-free parent `SurgeryFalse4D`). All 360 requested safe names (358 distinct safe names; 278 private) were covered with 0 missing; 1 compiler-generated unsafe auxiliary (`SurgeryFalse4D.mod2LCS._unsafe_rec`, in `Defs.Core` only) was skipped from export and covered by native replay.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import` (28,197 declarations), `con-leche` (28,200 declarations), `con-ron` (28,200 declarations), and bundled NanoDa (29,702 declarations). The script passes each of `con-leche` and `con-ron` the export file alone; both run in their default verified mode (reported as `--verified`).

For a seventh run, pass `SurgeryFalse4D_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed on export `2f6a95694b4c26d6464456cd5f475285e1387d9f652b80bb52f9cb3b7cc2ce57` (28,200 declaration records, 159,613,224 bytes). Both versions of NanoDa reported 29,702 declarations, zero type-checking errors, and one separate pretty-printer diagnostic (`"Unable to print axioms"`). The Lean probes list the axioms directly (`11` declarations all use `[propext, Classical.choice, Quot.sound]`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
