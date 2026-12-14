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

/-!
# Unconditional Wall `Q₂(ℤ[H])` Symmetrization, Reidemeister--Schreier Free Kernel, Sidon Band-Fusion, and `𝔽₂[C_{2^N}]` / 2-Group Core for Four-Dimensional Surgery Failure

Zero-custom-definition pure-Mathlib `v4.35.0` standalone target for *The Four-Dimensional
Topological Surgery Conjecture Is False* (`v1.03`):

1. **Wall's Framed Self-Intersection Symmetrization Injectivity `Q₂(ℤ[H]) ↪ ℤ[H]`
   (Appendix B.2, Proposition B.1(1)):**
   Every free group `FreeGroup α` is 2-torsion-free (`g * g = 1 → g = 1`), and for every
   2-torsion-free group `H`, symmetrization `μ ↦ μ + μ̄` induces a well-defined INJECTIVE
   additive homomorphism `(ℤ[H] ⧸ ⟨g - g⁻¹⟩_add) →+ ℤ[H]`, so `μ + μ̄ = 0` forces
   `μ = 0 ∈ Q₂(ℤ[H])`.

2. **Reidemeister--Schreier Free Basis of `ker(F₂ → ℤ/dℤ)` and Branch-Locus Quotient `a^d = 1`
   (Section 4.3, Eq. (4.3)):**
   For every `d ≥ 1`, `ε_d : FreeGroup Bool →* Multiplicative (ZMod d)` (`false ↦ 1`, `true ↦ 0`)
   satisfies `ε_d.ker ≃* FreeGroup (Option (Fin d))` via `none ↦ a^d`, `some j ↦ a^j x a^{-j}`,
   and quotienting by `normalClosure {a^d}` yields `FreeGroup (Fin d)` carrying
   `a^h (a^s x a^{-s}) a^{-h}` to `FreeGroup.of ⟨(h + s) % d, _⟩`.

3. **Sidon-Difference Distinctness, Band-Fusion Quotient Isomorphism `≃* F₂`, and Sheet
   Projection Recovery (Sections 4.1--4.4, Eqs. (4.1)--(4.2)):**
   For `s_i = 2^i - 1` and `d = 2^{r+1}`: all ordered nonzero differences `s_j - s_i` (`i ≠ j`)
   satisfy `0 < |s_j - s_i| < d / 4` and are pairwise distinct modulo `d`; quotienting
   `FreeGroup (Unit ⊕ Fin (r + 1))` by the normal closure of the `r` band words
   `x_i (a^{s_i} x_0 a^{-s_i})⁻¹` (`i ≠ 0`) yields an exact isomorphism `≃* FreeGroup (Fin 2)`
   sending `a ↦ gen 0` and `x_i ↦ gen 0^{s_i} * gen 1 * gen 0^{-s_i}`; and the Sidon sheet
   projection `π : FreeGroup (Fin d) →* FreeGroup (Fin r)` recovers all `r` generators on
   sheet `0` while isolating at most one component on every nonzero sheet `h ≠ 0`.

4. **Nilpotent Filtration of `𝔽₂[C_{2^N}]`, Finite 2-Group Mod-2 Lower Central Series
   Triviality, Free-Group Perfection & Meridional Perfection Preservation, and Explicit
   9-Dimensional `SL₂(ℚ)` Adjoint Span (Sections 2.1, 3.2--3.5, 4.4, Appendix A):**
   - In `𝔽₂[C_{2^N}]`, `u = g - 1` satisfies `u^{2^N} = 0`, `I_{t+1} ≤ I_t`, `u * I_t ≤ I_{t+1}`,
     and `finrank_{𝔽₂} 𝔽₂[C_{2^N}] = 2^N` (Lemma 3.2 & Appendix A).
   - Every finite 2-group `P` of order `2^k` has trivial `k`-th mod-2 lower central subgroup
     (Lemma 3.4).
   - No nontrivial free group is perfect, and killing `r - 1` other meridians preserves commutator
     perfection of the kernel (Sections 2.1 & 4.4).
   - The 9 explicit unipotent products `(I + u e)(I + v f₀) ∈ SL₂(ℚ)` for `(u, v) ∈ {0, 1, 2}²`
     are pairwise distinct with determinant `1` and have linearly independent `3 × 3` adjoint
     matrices spanning all 9 dimensions of `End(sl₂(ℚ))` (Appendix A).

Topological manifold constructions (Kirby calculus, Freedman disk embedding and `Δ = 1`
capping, high-rank marked chamber realization, 4D Morse theory, and the full geometric surgery
and Poincaré transversality conclusions of Theorems 1.1--1.3, 3.1, 4.1 and Corollary 1.4)
remain outside this standalone algebraic comparison.
-/

@[expose] public section

namespace SurgeryFalse4DTarget

open scoped BigOperators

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
  sorry

end SurgeryFalse4DTarget
