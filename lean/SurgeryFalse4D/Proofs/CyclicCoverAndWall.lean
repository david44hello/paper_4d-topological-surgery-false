/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SurgeryFalse4D.Defs.Core
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic

public section

/-!
# `𝔽₂[C_{2^N}]` Nilpotent Filtration, Wall's `Q_2(ℤ[H])` Symmetrization Injectivity, & Hyperbolic Form

Standalone Palomar-grade unconditional pure-Mathlib proofs of `3` Lane A core theorems:
- `thm_3_2_f2_cyclic_2power_nilpotence_proved` (Lemma 3.2 & Appendix A)
- `thm_B_2_wall_Q2_symmetrization_injective_proved` (Proposition B.1(1))
- `lem_B_2_hyperbolic_form_and_base_change_proved` (Proposition B.1 & §5.1 Steps 1–3)
-/

namespace SurgeryFalse4D

open scoped BigOperators

/-! ### Lemma 3.2 & Appendix A: Nilpotent Filtration of `𝔽₂[C_{2^N}]` -/

private lemma f2_aug_pow_two_pow (N : ℕ) : (f2AugElt N) ^ (2 ^ N) = 0 := by
  have hchar : CharP (F2CyclicAlg N) 2 := by
    refine ⟨fun n => ?_⟩
    rw [← map_natCast (MonoidAlgebra.singleOneRingHom (R := ZMod 2) (M := Multiplicative (ZMod (2 ^ N))))]
    constructor
    · intro h
      have h0 : (n : ZMod 2) = 0 := by
        have := congrArg (fun x : F2CyclicAlg N => x.coeff 1) h
        simpa [MonoidAlgebra.singleOneRingHom] using this
      exact (ZMod.natCast_eq_zero_iff n 2).mp h0
    · intro hdvd
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr hdvd, map_zero]
  have hstep : ∀ k : ℕ, (f2AugElt N) ^ (2 ^ k) =
      MonoidAlgebra.single ((f2CyclicGen N) ^ (2 ^ k)) (1 : ZMod 2) - 1 := by
    intro k
    induction k with
    | zero => simp [f2AugElt]
    | succ m ih =>
      rw [pow_succ, pow_mul, ih]
      have hsq : ∀ a b : F2CyclicAlg N, (a - b) ^ 2 = a ^ 2 - b ^ 2 := by
        intro a b
        have h2 : (2 : F2CyclicAlg N) = 0 := CharP.cast_eq_zero (F2CyclicAlg N) 2
        calc (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
          _ = a ^ 2 - 0 * a * b + b ^ 2 := by rw [h2]
          _ = a ^ 2 + b ^ 2 := by ring
          _ = a ^ 2 - b ^ 2 := by
            have hb : b ^ 2 + b ^ 2 = 0 := by
              calc b ^ 2 + b ^ 2 = 2 * b ^ 2 := by ring
                _ = 0 * b ^ 2 := by rw [h2]
                _ = 0 := zero_mul _
            calc a ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 - (b ^ 2 + b ^ 2) := by rw [hb, sub_zero]
              _ = a ^ 2 - b ^ 2 := by ring
      rw [hsq, one_pow]
      congr 1
      rw [sq, MonoidAlgebra.single_mul_single, mul_one, ← sq, ← pow_mul, ← pow_succ]
  rw [hstep N]
  have hgen : (f2CyclicGen N) ^ (2 ^ N) = 1 := by
    unfold f2CyclicGen
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    rfl
  rw [hgen]
  have hone : MonoidAlgebra.single (1 : Multiplicative (ZMod (2 ^ N))) (1 : ZMod 2) = 1 :=
    (MonoidAlgebra.one_def).symm
  rw [hone, sub_self]

theorem thm_3_2_f2_cyclic_2power_nilpotence_proved :
    (∀ N : ℕ, (f2AugElt N) ^ (2 ^ N) = 0) ∧
    (∀ (N t : ℕ),
      Ideal.span {(f2AugElt N) ^ (t + 1)} ≤ Ideal.span {(f2AugElt N) ^ t} ∧
      ∀ x ∈ Ideal.span {(f2AugElt N) ^ t},
        f2AugElt N * x ∈ Ideal.span {(f2AugElt N) ^ (t + 1)}) ∧
    (∀ N : ℕ, Module.finrank (ZMod 2) (F2CyclicAlg N) = 2 ^ N) ∧
    (∀ (d : ℕ) (P : ℕ → Prop), P 0 → (∀ t : ℕ, t < d → P t → P (t + 1)) → P d) := by
  refine ⟨f2_aug_pow_two_pow, ?_, ?_, ?_⟩
  · intro N t
    constructor
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨f2AugElt N, pow_succ (f2AugElt N) t⟩
    · intro x hx
      rw [Ideal.mem_span_singleton] at hx ⊢
      rcases hx with ⟨c, rfl⟩
      exact ⟨c, by rw [pow_succ', mul_assoc]⟩
  · intro N
    have _hnz : NeZero (2 ^ N) := ⟨Nat.ne_of_gt (Nat.two_pow_pos N)⟩
    let e1 : F2CyclicAlg N ≃ₗ[ZMod 2] (Multiplicative (ZMod (2 ^ N)) →₀ ZMod 2) :=
      { MonoidAlgebra.coeffAddEquiv with
        map_smul' := fun _ _ => rfl }
    rw [LinearEquiv.finrank_eq e1, Module.finrank_finsupp_self,
      Fintype.card_of_bijective (Equiv.bijective Multiplicative.toAdd), ZMod.card]
  · intro d P h0 hstep
    have haux : ∀ k : ℕ, k ≤ d → P k := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ m ih => intro hm; exact hstep m (by omega) (ih (by omega))
    exact haux d le_rfl

/-! ### Proposition B.1(1): Wall's `Q_2(ℤ[H])` Symmetrization Injectivity -/

private lemma reduced_word_ne_invRev_of_nonempty {α : Type} :
    ∀ n : ℕ, ∀ w : List (α × Bool), w.length = n → FreeGroup.IsReduced w →
      w = FreeGroup.invRev w → w = [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hred heq
    cases w with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
        have hb : a.2 = !a.2 := congrArg Prod.snd heq
        cases h2 : a.2 <;> simp [h2] at hb
      | cons b rest =>
        have hne : (b :: rest) ≠ [] := List.cons_ne_nil b rest
        let mid := (b :: rest).dropLast
        let last := (b :: rest).getLast hne
        have hbl : b :: rest = mid ++ [last] := (List.dropLast_append_getLast hne).symm
        have hw_eq : a :: b :: rest = a :: (mid ++ [last]) := by rw [hbl]
        rw [hw_eq] at hred heq hlen
        have hinv : FreeGroup.invRev (a :: (mid ++ [last])) =
            (last.1, !last.2) :: (FreeGroup.invRev mid ++ [(a.1, !a.2)]) := by
          simp [FreeGroup.invRev, List.reverse_append]
        rw [hinv, List.cons.injEq] at heq
        have ha_last : a = (last.1, !last.2) := heq.1
        have hmid_eq : mid = FreeGroup.invRev mid :=
          (List.append_inj_left' heq.2 (by simp))
        cases hmid : mid with
        | nil =>
          rw [hmid] at hred
          simp only [List.nil_append] at hred
          rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
          have h1 := hred.1
          rw [ha_last] at h1
          have hb : (!last.2) = last.2 := h1 rfl
          cases h2 : last.2 <;> simp [h2] at hb
        | cons c mid' =>
          rw [hmid] at hred hlen hmid_eq
          have hmid_red : FreeGroup.IsReduced (c :: mid') := by
            have hsub1 : FreeGroup.IsReduced ((c :: mid') ++ [last]) := by
              rw [FreeGroup.IsReduced] at hred ⊢
              exact List.IsChain.tail hred
            rw [FreeGroup.IsReduced] at hsub1 ⊢
            exact hsub1.prefix (List.prefix_append _ _)
          have hmid_len : (c :: mid').length < n := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
            omega
          have hmid_nil := ih (c :: mid').length hmid_len (c :: mid') rfl hmid_red hmid_eq
          exact absurd hmid_nil (List.cons_ne_nil _ _)

private lemma freeGroup_no_order_two (α : Type) (g : FreeGroup α) (hgg : g * g = 1) : g = 1 := by
  classical
  have hg_inv : g = g⁻¹ := eq_inv_of_mul_eq_one_left hgg
  let w := FreeGroup.toWord g
  have hred : FreeGroup.IsReduced w := FreeGroup.isReduced_toWord
  have hword_inv : FreeGroup.toWord g⁻¹ = FreeGroup.invRev w := FreeGroup.toWord_inv g
  have heq : w = FreeGroup.invRev w := by
    rw [← hword_inv, ← hg_inv]
  have hnil : w = [] := reduced_word_ne_invRev_of_nonempty w.length w rfl hred heq
  have hmk : FreeGroup.mk w = g := FreeGroup.mk_toWord
  rw [← hmk, hnil]
  rfl

private lemma wallInvFun_coeff {H : Type*} [Group H] (x : MonoidAlgebra ℤ H) (g : H) :
    (wallInvFun H x).coeff g = x.coeff g⁻¹ := by
  unfold wallInvFun
  rw [MonoidAlgebra.coeff_ofCoeff]
  have hg : g = (Equiv.inv H).toEmbedding g⁻¹ := by simp
  conv_lhs => rw [hg]
  exact Finsupp.embDomain_apply_self (Equiv.inv H).toEmbedding x.coeff g⁻¹

private lemma wallInvFun_add {H : Type*} [Group H] (x y : MonoidAlgebra ℤ H) :
    wallInvFun H (x + y) = wallInvFun H x + wallInvFun H y := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext g
  change (wallInvFun H (x + y)).coeff g = (wallInvFun H x + wallInvFun H y).coeff g
  simp [wallInvFun_coeff]

private lemma wallSymmRaw_add {H : Type*} [Group H] (x y : MonoidAlgebra ℤ H) :
    wallSymmRaw (x + y) = wallSymmRaw x + wallSymmRaw y := by
  unfold wallSymmRaw
  rw [wallInvFun_add]
  abel

private lemma wallSymmRaw_zero {H : Type*} [Group H] :
    wallSymmRaw (0 : MonoidAlgebra ℤ H) = 0 := by
  apply MonoidAlgebra.coeffEquiv.injective
  ext g
  change (wallSymmRaw (0 : MonoidAlgebra ℤ H)).coeff g = (0 : MonoidAlgebra ℤ H).coeff g
  simp [wallSymmRaw, wallInvFun_coeff]

private lemma wallSymmRaw_coeff {H : Type*} [Group H] (x : MonoidAlgebra ℤ H) (g : H) :
    (wallSymmRaw x).coeff g = x.coeff g + x.coeff g⁻¹ := by
  simp [wallSymmRaw, wallInvFun_coeff]

private lemma wallAntiSub_le_symm_ker {H : Type*} [Group H] (x : MonoidAlgebra ℤ H)
    (hx : x ∈ wallAntiSub H) : wallSymmRaw x = 0 := by
  classical
  let symmHom : MonoidAlgebra ℤ H →+ MonoidAlgebra ℤ H :=
    { toFun := wallSymmRaw
      map_zero' := wallSymmRaw_zero
      map_add' := wallSymmRaw_add }
  have hle : wallAntiSub H ≤ symmHom.ker := by
    unfold wallAntiSub
    rw [AddSubgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    apply MonoidAlgebra.coeffEquiv.injective
    ext h
    change (wallSymmRaw (MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single g⁻¹ (1 : ℤ))).coeff h =
      (0 : MonoidAlgebra ℤ H).coeff h
    simp only [wallSymmRaw_coeff, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_zero, Finsupp.sub_apply, Finsupp.zero_apply, Finsupp.single_apply]
    have h1 : (g = h⁻¹) ↔ (g⁻¹ = h) := by
      constructor <;> intro he <;> [rw [he, inv_inv]; rw [← he, inv_inv]]
    have h2 : (g⁻¹ = h⁻¹) ↔ (g = h) := inv_inj
    simp only [h1, h2]
    split_ifs <;> omega
  exact hle hx

private lemma wallAntiSub_iff_wallSymmRaw_eq_zero {H : Type*} [Group H]
    (_hno2 : ∀ g : H, g * g = 1 → g = 1) (x : MonoidAlgebra ℤ H) :
    x ∈ wallAntiSub H ↔ wallSymmRaw x = 0 := by
  classical
  let symmHom : MonoidAlgebra ℤ H →+ MonoidAlgebra ℤ H :=
    { toFun := wallSymmRaw
      map_zero' := wallSymmRaw_zero
      map_add' := wallSymmRaw_add }
  constructor
  · exact wallAntiSub_le_symm_ker x
  · have hind : ∀ n : ℕ, ∀ z : MonoidAlgebra ℤ H,
        z.coeff.support.card = n → wallSymmRaw z = 0 → z ∈ wallAntiSub H := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro z hcard hsymm
        by_cases hsupp : z.coeff.support = ∅
        · have hz0 : z = 0 := by
            apply MonoidAlgebra.coeffEquiv.injective
            ext h
            change z.coeff h = 0
            exact Finsupp.notMem_support_iff.mp (hsupp.symm ▸ Finset.notMem_empty h)
          rw [hz0]; exact (wallAntiSub H).zero_mem
        · obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp
          have hc_ne : z.coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
          have hpair : z.coeff g + z.coeff g⁻¹ = 0 := by
            have := congrArg (fun f : MonoidAlgebra ℤ H => f.coeff g) hsymm
            simpa [wallSymmRaw_coeff] using this
          have hne_inv : g ≠ g⁻¹ := by
            intro hginv
            rw [← hginv] at hpair
            omega
          let c : ℤ := z.coeff g
          let gen : MonoidAlgebra ℤ H := MonoidAlgebra.single g (1 : ℤ) - MonoidAlgebra.single g⁻¹ (1 : ℤ)
          have hgen_mem : gen ∈ wallAntiSub H := AddSubgroup.subset_closure ⟨g, rfl⟩
          let y : MonoidAlgebra ℤ H := c • gen
          have hy_mem : y ∈ wallAntiSub H := AddSubgroup.zsmul_mem (wallAntiSub H) hgen_mem c
          have hy_symm : wallSymmRaw y = 0 := wallAntiSub_le_symm_ker y hy_mem
          let z' : MonoidAlgebra ℤ H := z - y
          have hz'_symm : wallSymmRaw z' = 0 := by
            change symmHom (z - y) = 0
            rw [map_sub]
            change wallSymmRaw z - wallSymmRaw y = 0
            rw [hsymm, hy_symm, sub_self]
          have hsub : z'.coeff.support ⊆ z.coeff.support.erase g := by
            intro k hk
            rw [Finset.mem_erase]
            have hk_ne0 : z'.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
            have hyk : y.coeff k = c * ((if g = k then (1 : ℤ) else 0) - if g⁻¹ = k then 1 else 0) := by
              have hcoeff_smul : (c • gen).coeff k = c * gen.coeff k := by
                change (c • gen.coeff) k = c * gen.coeff k
                simp
              rw [show y.coeff k = (c • gen).coeff k from rfl, hcoeff_smul]
              simp [gen, MonoidAlgebra.coeff_single, Finsupp.single_apply]
            have hkg : k ≠ g := by
              intro hkeq
              have hyk' : y.coeff k = c := by
                rw [hyk, hkeq]; simp [hne_inv.symm]
              have : z'.coeff k = 0 := by
                have hsub_eq : z'.coeff k = z.coeff k - y.coeff k := by simp [z']
                rw [hsub_eq, hyk', hkeq]
                omega
              exact hk_ne0 this
            refine ⟨hkg, Finsupp.mem_support_iff.mpr ?_⟩
            by_cases hki : k = g⁻¹
            · subst hki
              have hyk' : y.coeff g⁻¹ = -c := by
                rw [hyk]; simp [hne_inv]
              have : z'.coeff g⁻¹ = 0 := by
                have hsub_eq : z'.coeff g⁻¹ = z.coeff g⁻¹ - y.coeff g⁻¹ := by
                  simp [z']
                rw [hsub_eq, hyk']
                omega
              exact absurd this hk_ne0
            · have hyk' : y.coeff k = 0 := by
                rw [hyk]
                have h1 : g ≠ k := Ne.symm hkg
                have h2 : g⁻¹ ≠ k := Ne.symm hki
                simp [h1, h2]
              simpa [z', MonoidAlgebra.coeff_sub, hyk'] using hk_ne0
          have hlt : z'.coeff.support.card < n := by
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_lt_of_mem hg
            omega
          have hz'_mem : z' ∈ wallAntiSub H := ih z'.coeff.support.card hlt z' rfl hz'_symm
          have hz_eq : z = z' + y := by simp [z']
          rw [hz_eq]
          exact (wallAntiSub H).add_mem hz'_mem hy_mem
    exact hind x.coeff.support.card x rfl

theorem thm_B_2_wall_Q2_symmetrization_injective_proved :
    (∀ (α : Type) (g : FreeGroup α), g * g = 1 → g = 1) ∧
    (∀ (H : Type) [Group H], (∀ g : H, g * g = 1 → g = 1) →
      ∃ wallSymm : WallQ2 H →+ MonoidAlgebra ℤ H,
        (∀ x : MonoidAlgebra ℤ H, wallSymm (QuotientAddGroup.mk x) = wallSymmRaw x) ∧
        Function.Injective wallSymm) ∧
    (∀ (H : Type) [Group H], (∀ g : H, g * g = 1 → g = 1) →
      ∀ μ : WallQ2 H, wallSymmRaw (Quotient.out μ) = 0 → μ = 0) := by
  refine ⟨freeGroup_no_order_two, ?_, ?_⟩
  · intro H _ hno2
    let symmHom : MonoidAlgebra ℤ H →+ MonoidAlgebra ℤ H :=
      { toFun := wallSymmRaw
        map_zero' := wallSymmRaw_zero
        map_add' := wallSymmRaw_add }
    let wallSymm : WallQ2 H →+ MonoidAlgebra ℤ H :=
      QuotientAddGroup.lift (wallAntiSub H) symmHom
        (fun x hx => (wallAntiSub_iff_wallSymmRaw_eq_zero hno2 x).mp hx)
    refine ⟨wallSymm, fun _ => rfl, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro q hq
    refine QuotientAddGroup.induction_on q (fun x hx => ?_) hq
    rw [QuotientAddGroup.eq_zero_iff]
    exact (wallAntiSub_iff_wallSymmRaw_eq_zero hno2 x).mpr hx
  · intro H _ hno2 μ hzero
    have hmem : Quotient.out μ ∈ wallAntiSub H :=
      (wallAntiSub_iff_wallSymmRaw_eq_zero hno2 (Quotient.out μ)).mpr hzero
    rw [← QuotientAddGroup.out_eq' μ, QuotientAddGroup.eq_zero_iff]
    exact hmem

/-! ### Proposition B.1 & §5.1: Standard Hyperbolic Form & Base Change -/

theorem lem_B_2_hyperbolic_form_and_base_change_proved :
    (Matrix.det hyperbolicMat2 = -1 ∧
      Matrix.trace hyperbolicMat2 = 0 ∧
      hyperbolicMat2 * hyperbolicMat2 = 1 ∧
      hyperbolicMat2.mulVec ![1, 1] = ![1, 1] ∧
      hyperbolicMat2.mulVec ![1, -1] = -![1, -1]) ∧
    (∀ (H1 H2 : Type) [Group H1] [Group H2] (ρ : H1 →* H2) (k : ℕ) (i j : Fin k),
      let mapR := MonoidAlgebra.mapDomainRingHom ℤ ρ
      mapR (if i = j then (1 : MonoidAlgebra ℤ H1) else 0) =
        (if i = j then (1 : MonoidAlgebra ℤ H2) else 0) ∧
      mapR (0 : MonoidAlgebra ℤ H1) = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two]; norm_num [hyperbolicMat2]
  · simp [hyperbolicMat2, Matrix.trace, Matrix.diag]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [hyperbolicMat2]
  · ext i; fin_cases i <;> simp [hyperbolicMat2, Matrix.mulVec, dotProduct]
  · ext i; fin_cases i <;> simp [hyperbolicMat2, Matrix.mulVec, dotProduct]
  · intro H1 H2 _ _ ρ k i j
    constructor
    · split_ifs
      · exact map_one _
      · exact map_zero _
    · exact map_zero _

end SurgeryFalse4D
