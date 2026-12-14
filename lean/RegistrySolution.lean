/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span

import SurgeryFalse4D.Proofs.FreeGroupAndChamber
import SurgeryFalse4D.Proofs.CyclicCoverAndWall
import SurgeryFalse4D.Proofs.SidonAndBranchedCover
import SurgeryFalse4D.Proofs.SurgeryAlgebraAndMorse
import Mathlib.Tactic.FinCases

/-!
# Proof of the Standalone `SurgeryFalse4DTarget` Comparison Theorem

Proves `SurgeryFalse4DTarget.surgery_false_4d_wall_reidemeister_sidon_and_f2_core` with zero
open proofs and zero custom axioms by privately importing the unconditional `SurgeryFalse4D`
proof modules (`FreeGroupAndChamber`, `CyclicCoverAndWall`, `SidonAndBranchedCover`,
`SurgeryAlgebraAndMorse`, backed by `Defs.Core`).
-/

@[expose] public section

namespace SurgeryFalse4DTarget

open scoped BigOperators

private lemma mod2LCS_eq_iterate (P : Type) [Group P] :
    ∀ k : ℕ,
      Nat.iterate
        (fun K : Subgroup P =>
          ⁅(⊤ : Subgroup P), K⁆ ⊔ Subgroup.closure {y : P | ∃ x ∈ K, y = x ^ 2})
        k (⊤ : Subgroup P) = SurgeryFalse4D.mod2LCS P k
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact congrArg
      (fun K => ⁅(⊤ : Subgroup P), K⁆ ⊔ Subgroup.closure {y : P | ∃ x ∈ K, y = x ^ 2})
      (mod2LCS_eq_iterate P k)

/-- Unified zero-custom-definition standalone theorem: Wall `Q₂(ℤ[H])` symmetrization
injectivity (Prop. B.1(1)), Reidemeister--Schreier free kernel `ker(F₂ → ℤ/dℤ)` (Section 4.3),
Sidon-difference distinctness, band-fusion quotient isomorphism `≃* F₂` and sheet projection
(Sections 4.1--4.4), `𝔽₂[C_{2^N}]` nilpotent filtration (Lemma 3.2), finite 2-group mod-2 LCS
triviality (Lemma 3.4), free-group perfection preservation (Sections 2.1 & 4.4), and full
9-dimensional `SL₂(ℚ)` adjoint span (Appendix A). -/
theorem surgery_false_4d_wall_reidemeister_sidon_and_f2_core :
    -- Part 1: Wall's Q₂(ℤ[H]) Symmetrization Injectivity (Appendix B.2, Prop. B.1(1))
    ((∀ (α : Type) (g : FreeGroup α), g * g = 1 → g = 1) ∧
      (∀ (H : Type) [Group H], (∀ g : H, g * g = 1 → g = 1) →
        let wallAntiSub : AddSubgroup (MonoidAlgebra ℤ H) :=
          AddSubgroup.closure
            {y : MonoidAlgebra ℤ H | ∃ g : H,
              y = MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single g⁻¹ (1 : ℤ)}
        let wallSymmRaw : MonoidAlgebra ℤ H → MonoidAlgebra ℤ H :=
          fun x => x + MonoidAlgebra.ofCoeff (Finsupp.embDomain (Equiv.inv H).toEmbedding x.coeff)
        ∃ wallSymm : (MonoidAlgebra ℤ H ⧸ wallAntiSub) →+ MonoidAlgebra ℤ H,
          (∀ x : MonoidAlgebra ℤ H, wallSymm (QuotientAddGroup.mk x) = wallSymmRaw x) ∧
          Function.Injective wallSymm)) ∧
    -- Part 2: Reidemeister--Schreier Free Kernel ker(F₂ → ℤ/dℤ) & Branch-Locus Quotient (Section 4.3, Eq. (4.3))
    (∀ (d : ℕ) [NeZero d],
      let a : FreeGroup Bool := FreeGroup.of false
      let x : FreeGroup Bool := FreeGroup.of true
      let eps : FreeGroup Bool →* Multiplicative (ZMod d) :=
        FreeGroup.lift (fun b => if b then 1 else Multiplicative.ofAdd (1 : ZMod d))
      ∃ (e : FreeGroup (Option (Fin d)) ≃* eps.ker)
        (q : eps.ker →* FreeGroup (Fin d)),
        (e (FreeGroup.of none)).1 = a ^ d ∧
        (∀ j : Fin d, (e (FreeGroup.of (some j))).1 = a ^ (j.val : ℤ) * x * a ^ (-(j.val : ℤ))) ∧
        Function.Surjective q ∧
        q.ker = Subgroup.normalClosure {e (FreeGroup.of none)} ∧
        (∀ (h s : ℕ),
          let g : FreeGroup Bool := a ^ (h : ℤ) * (a ^ (s : ℤ) * x * a ^ (-(s : ℤ))) * a ^ (-(h : ℤ))
          ∃ hg : g ∈ eps.ker,
            q ⟨g, hg⟩ = FreeGroup.of ⟨(h + s) % d, Nat.mod_lt _ (NeZero.pos d)⟩)) ∧
    -- Part 3: Sidon Differences, Band-Fusion Quotient ≃* F₂, & Sheet Projection (Sections 4.1--4.4, Eqs. (4.1)--(4.2))
    ((∀ (r : ℕ) (i j : Fin r), i ≠ j →
        0 < |((2 ^ j.val - 1 : ℕ) : ℤ) - ((2 ^ i.val - 1 : ℕ) : ℤ)| ∧
        |((2 ^ j.val - 1 : ℕ) : ℤ) - ((2 ^ i.val - 1 : ℕ) : ℤ)| < ((2 ^ (r + 1) : ℕ) : ℤ) / 4) ∧
      (∀ (r : ℕ) (i1 j1 i2 j2 : Fin r), i1 ≠ j1 → i2 ≠ j2 →
        ((((2 ^ j1.val - 1 : ℕ) : ℤ) - ((2 ^ i1.val - 1 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ (r + 1))) =
          ((((2 ^ j2.val - 1 : ℕ) : ℤ) - ((2 ^ i2.val - 1 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ (r + 1))) →
        i1 = i2 ∧ j1 = j2) ∧
      (∀ (r : ℕ) (h : ZMod (2 ^ (r + 1))), h ≠ 0 →
        Set.Subsingleton {p : Fin r × Fin r |
          ((((2 ^ p.1.val - 1 : ℕ) : ℤ) - ((2 ^ p.2.val - 1 : ℕ) : ℤ) : ℤ) : ZMod (2 ^ (r + 1))) = h}) ∧
      (∀ r : ℕ,
        let a : FreeGroup (Unit ⊕ Fin (r + 1)) := FreeGroup.of (Sum.inl ())
        let x0 : FreeGroup (Unit ⊕ Fin (r + 1)) := FreeGroup.of (Sum.inr (0 : Fin (r + 1)))
        let rels : Subgroup (FreeGroup (Unit ⊕ Fin (r + 1))) :=
          Subgroup.normalClosure
            {w | ∃ i : Fin (r + 1), i ≠ 0 ∧
              w = FreeGroup.of (Sum.inr i) *
                (a ^ ((2 ^ i.val - 1 : ℕ) : ℤ) * x0 * a ^ (-((2 ^ i.val - 1 : ℕ) : ℤ)))⁻¹}
        ∃ e : (FreeGroup (Unit ⊕ Fin (r + 1)) ⧸ rels) ≃* FreeGroup (Fin 2),
          e (QuotientGroup.mk a) = FreeGroup.of 0 ∧
          ∀ i : Fin (r + 1),
            e (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
              FreeGroup.of (0 : Fin 2) ^ ((2 ^ i.val - 1 : ℕ) : ℤ) *
                FreeGroup.of (1 : Fin 2) *
                FreeGroup.of (0 : Fin 2) ^ (-((2 ^ i.val - 1 : ℕ) : ℤ))) ∧
      (∀ r : ℕ,
        let d := 2 ^ (r + 1)
        ∃ π : FreeGroup (Fin d) →* FreeGroup (Fin r),
          (∀ i : Fin r,
            π (FreeGroup.of ⟨(2 ^ i.val - 1) % d, Nat.mod_lt _ (Nat.two_pow_pos (r + 1))⟩) =
              FreeGroup.of i) ∧
          (∀ u : Fin d, (∀ i : Fin r, (u.val : ZMod d) ≠ ((2 ^ i.val - 1 : ℕ) : ZMod d)) →
            π (FreeGroup.of u) = 1) ∧
          (∀ (h : ZMod d), h ≠ 0 →
            Set.Subsingleton {p : Fin r × Fin r |
              h + ((2 ^ p.2.val - 1 : ℕ) : ZMod d) = ((2 ^ p.1.val - 1 : ℕ) : ZMod d)}))) ∧
    -- Part 4: 𝔽₂[C_{2^N}] Nilpotence, Finite 2-Group Mod-2 LCS, Free Perfection, & SL₂ Adjoint Span
    ((∀ N : ℕ,
        let u : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod (2 ^ N))) :=
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (2 ^ N))) (1 : ZMod 2) - 1
        u ^ (2 ^ N) = 0 ∧
        (∀ t : ℕ,
          Ideal.span {u ^ (t + 1)} ≤ Ideal.span {u ^ t} ∧
          ∀ x ∈ Ideal.span {u ^ t}, u * x ∈ Ideal.span {u ^ (t + 1)}) ∧
        Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod (2 ^ N)))) = 2 ^ N) ∧
      (∀ (k : ℕ) (P : Type) [Group P] [Fintype P],
        Fintype.card P = 2 ^ k →
        Nat.iterate
          (fun K : Subgroup P =>
            ⁅(⊤ : Subgroup P), K⁆ ⊔ Subgroup.closure {y : P | ∃ x ∈ K, y = x ^ 2})
          k (⊤ : Subgroup P) = ⊥) ∧
      (∀ (α : Type), commutator (FreeGroup α) = ⊤ → IsEmpty α) ∧
      (∀ (G : Type) [Group G] (r : ℕ) (i : Fin r)
        (φ : G →* FreeGroup (Fin r))
        (N_other : Subgroup G) [N_other.Normal],
        Function.Surjective φ →
        ⁅φ.ker, φ.ker⁆ = φ.ker →
        Subgroup.map φ N_other = Subgroup.normalClosure {w | ∃ j : Fin r, j ≠ i ∧ w = FreeGroup.of j} →
        ∃ φi : (G ⧸ N_other) →* Multiplicative ℤ,
          Function.Surjective φi ∧ ⁅φi.ker, φi.ker⁆ = φi.ker) ∧
      (let e : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![0, 0]]
        let f : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 0], ![1, 0]]
        let h : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, -1]]
        let M : ℚ → ℚ → Matrix (Fin 2) (Fin 2) ℚ := fun u v => (1 + u • e) * (1 + v • f)
        let Minv : ℚ → ℚ → Matrix (Fin 2) (Fin 2) ℚ := fun u v => (1 - v • f) * (1 - u • e)
        let basis : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ := ![e, h, f]
        let coord : Matrix (Fin 2) (Fin 2) ℚ → Fin 3 → ℚ := fun X => ![X 0 1, X 0 0, X 1 0]
        let adSpan : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ :=
          fun uv ij => coord (M (uv.1.val : ℚ) (uv.2.val : ℚ) * basis ij.2 * Minv (uv.1.val : ℚ) (uv.2.val : ℚ)) ij.1
        (∀ u v : ℚ, Matrix.det (M u v) = 1 ∧ M u v * Minv u v = 1) ∧
        (∀ p1 p2 : Fin 3 × Fin 3,
          M (p1.1.val : ℚ) (p1.2.val : ℚ) = M (p2.1.val : ℚ) (p2.2.val : ℚ) → p1 = p2) ∧
        Matrix.det adSpan ≠ 0)) := by
  have hWall := SurgeryFalse4D.thm_B_2_wall_Q2_symmetrization_injective_proved
  have hSid := SurgeryFalse4D.thm_4_1_sidon_differences_distinct_mod_d_proved
  have hF2 := SurgeryFalse4D.thm_3_2_f2_cyclic_2power_nilpotence_proved
  have hSL2 := SurgeryFalse4D.lem_A_2_sl2_eight_matrices_adjoint_span_proved
  refine ⟨⟨hWall.1, hWall.2.1⟩, SurgeryFalse4D.thm_4_3_cyclic_cover_free_kernel_proved,
    ⟨hSid.2.1, hSid.2.2.1, hSid.2.2.2.2,
      SurgeryFalse4D.lem_4_1_sidon_fusion_band_elimination_proved,
      SurgeryFalse4D.lem_4_4_sidon_sheet_projection_recovery_proved⟩,
    ⟨fun N => ⟨hF2.1 N, hF2.2.1 N, hF2.2.2.1 N⟩,
      fun k P _ _ hcard => by
        rw [mod2LCS_eq_iterate P k]
        exact SurgeryFalse4D.lem_3_5_residual_2_finite_lcs_intersect_proved k P hcard,
      SurgeryFalse4D.thm_2_1_perfect_kernel_free_uniqueness_proved.1,
      SurgeryFalse4D.lem_4_4_component_alexander_one_perfect_kernel_proved,
      ?_⟩⟩
  have hM_eq : ∀ u v : ℚ,
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) + u • SurgeryFalse4D.sl2E) *
        (1 + v • SurgeryFalse4D.sl2F) = SurgeryFalse4D.sl2ExpProd u v 1 := by
    intro u v
    simp [SurgeryFalse4D.sl2ExpProd]
  have hMinv_eq : ∀ u v : ℚ,
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) - v • SurgeryFalse4D.sl2F) *
        (1 - u • SurgeryFalse4D.sl2E) = SurgeryFalse4D.sl2ExpProdInv u v 1 := by
    intro u v
    simp [SurgeryFalse4D.sl2ExpProdInv]
  refine ⟨fun u v => ?_, fun p1 p2 hp => ?_, ?_⟩
  · change Matrix.det (((1 : Matrix (Fin 2) (Fin 2) ℚ) + u • SurgeryFalse4D.sl2E) *
        (1 + v • SurgeryFalse4D.sl2F)) = 1 ∧
      (((1 : Matrix (Fin 2) (Fin 2) ℚ) + u • SurgeryFalse4D.sl2E) *
        (1 + v • SurgeryFalse4D.sl2F)) *
      (((1 : Matrix (Fin 2) (Fin 2) ℚ) - v • SurgeryFalse4D.sl2F) *
        (1 - u • SurgeryFalse4D.sl2E)) = 1
    rw [hM_eq, hMinv_eq]
    exact hSL2.2.1 u v 1
  · apply hSL2.2.2.1 p1 p2
    rw [← hM_eq, ← hM_eq]
    exact hp
  · refine (congrArg (fun A => Matrix.det A ≠ 0) ?_).mpr hSL2.2.2.2
    ext ⟨u, v⟩ ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [SurgeryFalse4D.sl2AdSpanMatrix, SurgeryFalse4D.sl2AdMat,
        SurgeryFalse4D.sl2Coord, SurgeryFalse4D.sl2Basis,
        SurgeryFalse4D.sl2ExpProd, SurgeryFalse4D.sl2ExpProdInv,
        SurgeryFalse4D.sl2E, SurgeryFalse4D.sl2F, SurgeryFalse4D.sl2H]

end SurgeryFalse4DTarget
