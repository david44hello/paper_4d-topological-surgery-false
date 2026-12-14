/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Core Definitions for `SurgeryFalse4D`

Shared pure-Mathlib types and definitions for *The Four-Dimensional Topological Surgery
Conjecture Is False* (`v1.03`), covering:
- Chamber rank parameters `chamberK`, `chamberRank` (§2.2).
- Mod-two lower central series `mod2LCS` (§3.5).
- Group ring `𝔽₂[C_{2^N}]` and its nilpotent augmentation element `f2AugElt` (§3.3, Appendix A).
- Sidon-difference shifts `sidonShift`, modulus `sidonModulus`, and band-fusion words `bandWord`
  (§4.1–§4.4).
- Wall's full framed quadratic self-intersection coinvariant group `WallQ2 H` and symmetrization
  on `ℤ[H]` (Appendix B.2).
- Explicit `SL₂` formal background matrices and `3 × 3` adjoint representation on `sl₂`
  (Appendix A), hyperbolic `2 × 2` form (Appendix B.2), and local saddle Morse function
  (Appendix B.1).
-/

namespace SurgeryFalse4D

open scoped BigOperators

/-! ### Chamber Parameters (§2.2) -/

/-- Number of marked grope bodies `k = 2m(2m-1)(2m-2)(2(p+1))³` in the chamber `(D, S)`. -/
def chamberK (m p : ℕ) : ℕ :=
  2 * m * (2 * m - 1) * (2 * m - 2) * (2 * (p + 1)) ^ 3

/-- Free rank `r = m + p + k` of the marked chamber `(D, S)`. -/
def chamberRank (m p : ℕ) : ℕ :=
  m + p + chamberK m p

/-! ### Mod-Two Lower Central Series (§3.5) -/

/-- Mod-two lower central series `A_0 = A`, `A_{t+1} = [A, A_t] A_t^2` (Stallings 1965). -/
def mod2LCS (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | t + 1 =>
    ⁅(⊤ : Subgroup G), mod2LCS G t⁆ ⊔
      Subgroup.closure {y : G | ∃ x ∈ mod2LCS G t, y = x ^ 2}

/-! ### Group Ring `𝔽₂[C_{2^N}]` and Augmentation Element (§3.3, Appendix A) -/

/-- The group algebra `𝔽₂[C_{2^N}]` over `ZMod 2`. -/
abbrev F2CyclicAlg (N : ℕ) :=
  MonoidAlgebra (ZMod 2) (Multiplicative (ZMod (2 ^ N)))

/-- Canonical generator `g` of the cyclic group `C_{2^N}`. -/
def f2CyclicGen (N : ℕ) : Multiplicative (ZMod (2 ^ N)) :=
  Multiplicative.ofAdd (1 : ZMod (2 ^ N))

/-- Augmentation generator `u = g - 1` in `𝔽₂[C_{2^N}]`. -/
noncomputable def f2AugElt (N : ℕ) : F2CyclicAlg N :=
  MonoidAlgebra.single (f2CyclicGen N) (1 : ZMod 2) - 1

/-! ### Sidon Shifts and Band-Fusion Words (§4.1–§4.4) -/

/-- Sidon shift `s_i = 2^i - 1` (0-indexed: `s_0 = 0`, `s_1 = 1`, `s_2 = 3`, ...). -/
def sidonShift (i : ℕ) : ℕ :=
  2 ^ i - 1

/-- Branched-cover degree `d = 2^{r+1}` for an `r`-component link. -/
def sidonModulus (r : ℕ) : ℕ :=
  2 ^ (r + 1)

/-- Band-fusion attaching word `γ_i = x_i (a^{s_i} x_0 a^{-s_i})⁻¹` in `F(a, x_0, ..., x_r)`. -/
def bandWord (r : ℕ) (i : Fin (r + 1)) : FreeGroup (Unit ⊕ Fin (r + 1)) :=
  let a := FreeGroup.of (Sum.inl () : Unit ⊕ Fin (r + 1))
  let x0 := FreeGroup.of (Sum.inr (0 : Fin (r + 1)) : Unit ⊕ Fin (r + 1))
  let xi := FreeGroup.of (Sum.inr i : Unit ⊕ Fin (r + 1))
  xi * (a ^ (sidonShift i.val : ℤ) * x0 * a ^ (-(sidonShift i.val : ℤ)))⁻¹

/-- Normal closure of the `r` band-fusion relations `γ_i` (`i ≠ 0`) in `F(a, x_0, ..., x_r)`. -/
abbrev bandRelSubgroup (r : ℕ) : Subgroup (FreeGroup (Unit ⊕ Fin (r + 1))) :=
  Subgroup.normalClosure {w | ∃ i : Fin (r + 1), i ≠ 0 ∧ w = bandWord r i}

/-! ### Wall's Framed Self-Intersection Group `Q_2(ℤ[H])` (Appendix B.2) -/

/-- Standard group-ring involution `μ ↦ μ̄` sending `g ↦ g⁻¹` on `ℤ[H]`. -/
noncomputable def wallInvFun (H : Type*) [Group H] (x : MonoidAlgebra ℤ H) : MonoidAlgebra ℤ H :=
  MonoidAlgebra.ofCoeff (Finsupp.embDomain (Equiv.inv H).toEmbedding x.coeff)

/-- Additive subgroup `⟨g - g⁻¹ : g ∈ H⟩_add` of `ℤ[H]`. -/
noncomputable def wallAntiSub (H : Type*) [Group H] : AddSubgroup (MonoidAlgebra ℤ H) :=
  AddSubgroup.closure
    {y : MonoidAlgebra ℤ H | ∃ g : H,
      y = MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single g⁻¹ (1 : ℤ)}

/-- Wall's full framed quadratic self-intersection coinvariant group
`Q_2(ℤ[H]) = ℤ[H] / ⟨g - g⁻¹ : g ∈ H⟩_add`. -/
abbrev WallQ2 (H : Type*) [Group H] :=
  MonoidAlgebra ℤ H ⧸ wallAntiSub H

/-- Raw symmetrization map `μ ↦ μ + μ̄` on `ℤ[H]`. -/
noncomputable def wallSymmRaw {H : Type*} [Group H] (x : MonoidAlgebra ℤ H) : MonoidAlgebra ℤ H :=
  x + wallInvFun H x

/-- Standard `2 × 2` hyperbolic intersection matrix over `ℚ`. -/
def hyperbolicMat2 : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![0, 1], ![1, 0]]

/-! ### Explicit `SL₂` Formal Flat Background and Adjoint Span (Appendix A) -/

/-- Upper nilpotent basis element `e` of `sl₂`. -/
def sl2E : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![0, 1], ![0, 0]]

/-- Lower nilpotent basis element `f₀` of `sl₂`. -/
def sl2F : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![0, 0], ![1, 0]]

/-- Cartan basis element `h₀` of `sl₂`. -/
def sl2H : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![1, 0], ![0, -1]]

/-- Exact unipotent product `exp(u σ e) exp(v σ f₀) = (I + u σ e)(I + v σ f₀)` in `SL₂(ℚ)`. -/
def sl2ExpProd (u v σ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (1 + (u * σ) • sl2E) * (1 + (v * σ) • sl2F)

/-- Explicit inverse `(I - v σ f₀)(I - u σ e)` of `sl2ExpProd u v σ`. -/
def sl2ExpProdInv (u v σ : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (1 - (v * σ) • sl2F) * (1 - (u * σ) • sl2E)

/-- Ordered basis `(e, h₀, f₀)` of `sl₂(ℚ)`. -/
def sl2Basis : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => sl2E
  | 1 => sl2H
  | 2 => sl2F

/-- Coordinate extraction `(e-coeff, h-coeff, f-coeff)` for a traceless `2 × 2` matrix. -/
def sl2Coord (X : Matrix (Fin 2) (Fin 2) ℚ) : Fin 3 → ℚ
  | 0 => X 0 1
  | 1 => X 0 0
  | 2 => X 1 0

/-- Explicit `3 × 3` adjoint matrix `Ad(M(u, v; σ))` in the basis `(e, h₀, f₀)`. -/
def sl2AdMat (u v σ : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => sl2Coord (sl2ExpProd u v σ * sl2Basis j * sl2ExpProdInv u v σ) i

/-- Flattened `9 × 9` matrix whose rows are the 9 adjoint matrices `Ad(M(u, v; 1))` for
`(u, v) ∈ {0, 1, 2}²` (identity + 8 nonidentity extra-loop holonomies in Appendix A). -/
def sl2AdSpanMatrix : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℚ :=
  fun uv ij => sl2AdMat (uv.1.val : ℚ) (uv.2.val : ℚ) 1 ij.1 ij.2

/-! ### Local Coordinate Saddle Morse Function (Appendix B.1) -/

/-- Local height function `h(u, v, z, w) = -u² + v² + z` near an index-1 band saddle. -/
def saddleHeight (u v z _w : ℝ) : ℝ :=
  -u ^ 2 + v ^ 2 + z

/-- Restriction of `h` to the tube boundary `z = ε cos θ`, `w = ε sin θ`. -/
noncomputable def saddleTubeHeight (ε u v θ : ℝ) : ℝ :=
  -u ^ 2 + v ^ 2 + ε * Real.cos θ

/-- Inward radial derivative `∂_ϱ h = cos θ` along the tube boundary `ϱ = ε`. -/
noncomputable def saddleRadialDeriv (θ : ℝ) : ℝ :=
  Real.cos θ

end SurgeryFalse4D
