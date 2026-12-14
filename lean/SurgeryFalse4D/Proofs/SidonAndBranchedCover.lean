/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SurgeryFalse4D.Defs.Core

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

/-!
# Lane B Module 1: Sidon-Difference Isolation, Reidemeister–Schreier Branched Cover, & Link Projections

Unconditional pure-Mathlib proofs for Section 4 and Section 5.1 of *The Four-Dimensional
Topological Surgery Conjecture Is False* (`v1.03`):
- `thm_4_1_sidon_differences_distinct_mod_d_proved` (§4.1: Sidon-difference distinctness and
  sheet isolation modulo `d = 2^{r+1}`)
- `thm_4_3_cyclic_cover_free_kernel_proved` (§4.3: Reidemeister–Schreier isomorphism
  `FreeGroup (Option (Fin d)) ≃* ker(F₂ → ℤ/dℤ)` and branch-locus quotient `a^d = 1`)
- `lem_4_4_sidon_sheet_projection_recovery_proved` (§4.4: Sidon sheet projection `F_d → F_r`)
- `lem_4_4_component_alexander_one_perfect_kernel_proved` (§4.4: Alexander-one perfect kernel)
- `lem_4_4_perfect_commutator_factors_through_abelianization_proved` (§4.4: abelianization factoring)
- `lem_5_1_split_unlink_projection_proved` (§5.1 Step 3: split unlink projection `F_n → F_2`)
-/

namespace SurgeryFalse4D

open scoped BigOperators

/-! ### Helper: Exact Kernel of a Free-Group Projection with Section -/

private lemma freeGroup_ker_eq_normalClosure {α B : Type*} [Group B]
    (P : α → Prop) [DecidablePred P]
    (f : α → B) (s : B →* FreeGroup α)
    (hkill : ∀ a, P a → f a = 1)
    (hkeep : ∀ a, ¬ P a → s (f a) = FreeGroup.of a) :
    (FreeGroup.lift f).ker = Subgroup.normalClosure {w | ∃ a : α, P a ∧ w = FreeGroup.of a} := by
  set π : FreeGroup α →* B := FreeGroup.lift f
  set N : Subgroup (FreeGroup α) :=
    Subgroup.normalClosure {w | ∃ a : α, P a ∧ w = FreeGroup.of a}
  apply le_antisymm
  · have hmem : ∀ w : FreeGroup α, w * (s (π w))⁻¹ ∈ N := by
      intro w
      induction w using FreeGroup.induction_on with
      | one =>
        simp [N.one_mem]
      | of a =>
        by_cases ha : P a
        · have hfa : π (FreeGroup.of a) = 1 := by
            simp only [π, FreeGroup.lift_apply_of]; exact hkill a ha
          rw [hfa, map_one, inv_one, mul_one]
          exact Subgroup.subset_normalClosure ⟨a, ha, rfl⟩
        · have hfa : s (π (FreeGroup.of a)) = FreeGroup.of a := by
            simp only [π, FreeGroup.lift_apply_of]; exact hkeep a ha
          rw [hfa, mul_inv_cancel]
          exact N.one_mem
      | inv_of a ih =>
        have hinv : (FreeGroup.of a)⁻¹ * (s (π (FreeGroup.of a)⁻¹))⁻¹ =
            (FreeGroup.of a)⁻¹ * (FreeGroup.of a * (s (π (FreeGroup.of a)))⁻¹)⁻¹ *
              FreeGroup.of a := by
          rw [map_inv, map_inv, inv_inv]
          group
        rw [hinv]
        have hconj := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ (N.inv_mem ih)
          (FreeGroup.of a)⁻¹
        simpa using hconj
      | mul w1 w2 ih1 ih2 =>
        have hmul : (w1 * w2) * (s (π (w1 * w2)))⁻¹ =
            (w1 * (s (π w1))⁻¹) * (s (π w1) * (w2 * (s (π w2))⁻¹) * (s (π w1))⁻¹) := by
          rw [map_mul, map_mul, mul_inv_rev]
          group
        rw [hmul]
        exact N.mul_mem ih1 (Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ ih2 (s (π w1)))
    intro w hw
    have h1 := hmem w
    rw [MonoidHom.mem_ker.mp hw, map_one, inv_one, mul_one] at h1
    exact h1
  · apply Subgroup.normalClosure_le_normal
    rintro w ⟨a, ha, rfl⟩
    show π (FreeGroup.of a) = 1
    simp only [π, FreeGroup.lift_apply_of]
    exact hkill a ha

/-! ### Theorem 4.1: Sidon-Difference Distinctness Modulo `d = 2^{r+1}` -/

private lemma sidonShift_int (k : ℕ) :
    (sidonShift k : ℤ) = (2 : ℤ) ^ k - 1 := by
  simp only [sidonShift]
  rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]
  push_cast
  rfl

private lemma two_pow_sub_eq_imp (i1 j1 i2 j2 : ℕ)
    (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : 2 ^ j1 - 2 ^ i1 = 2 ^ j2 - 2 ^ i2) :
    i1 = i2 ∧ j1 = j2 := by
  have hfactor : ∀ a b : ℕ, a < b → 2 ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
    intro a b hab
    have hba : b = a + (b - a) := by omega
    conv_lhs => rw [hba, pow_add]
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hfactor i1 j1 h1, hfactor i2 j2 h2] at heq
  have hodd : ∀ k : ℕ, 1 ≤ k → Odd (2 ^ k - 1) := by
    intro k hk
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hev : Even (2 ^ k) := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', pow_succ]
      exact ⟨2 ^ (k - 1), by ring⟩
    obtain ⟨m, hm⟩ := hev
    refine ⟨m - 1, ?_⟩
    omega
  have ho1 : Odd (2 ^ (j1 - i1) - 1) := hodd (j1 - i1) (by omega)
  have ho2 : Odd (2 ^ (j2 - i2) - 1) := hodd (j2 - i2) (by omega)
  have hi : i1 = i2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : 2 ^ i2 = 2 ^ i1 * 2 ^ (i2 - i1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub, mul_assoc] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i1) heq
      have hdvd2 : 2 ∣ 2 ^ (j1 - i1) - 1 := by
        rw [hcancel]
        have h2p : 2 ^ (i2 - i1) = 2 * 2 ^ (i2 - i1 - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [h2p, mul_assoc]
        exact dvd_mul_right 2 _
      obtain ⟨m, hm⟩ := ho1
      omega
    · have hsub : 2 ^ i1 = 2 ^ i2 * 2 ^ (i1 - i2) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub, mul_assoc] at heq
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i2) heq.symm
      have hdvd2 : 2 ∣ 2 ^ (j2 - i2) - 1 := by
        rw [hcancel]
        have h2p : 2 ^ (i1 - i2) = 2 * 2 ^ (i1 - i2 - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [h2p, mul_assoc]
        exact dvd_mul_right 2 _
      obtain ⟨m, hm⟩ := ho2
      omega
  subst hi
  have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i1) heq
  have hp1 : 1 ≤ 2 ^ (j1 - i1) := Nat.one_le_pow _ 2 (by norm_num)
  have hp2 : 1 ≤ 2 ^ (j2 - i1) := Nat.one_le_pow _ 2 (by norm_num)
  have hpow : 2 ^ (j1 - i1) = 2 ^ (j2 - i1) := by omega
  have hdiff : j1 - i1 = j2 - i1 := Nat.pow_right_injective (by norm_num) hpow
  exact ⟨rfl, by omega⟩

private lemma sidon_diff_bounds (r : ℕ) (i j : Fin r) (hij : i ≠ j) :
    0 < |(sidonShift j.val : ℤ) - (sidonShift i.val : ℤ)| ∧
    |(sidonShift j.val : ℤ) - (sidonShift i.val : ℤ)| < (sidonModulus r : ℤ) / 4 := by
  have hr : 2 ≤ r := by
    by_contra h
    have hi := i.isLt
    have hj := j.isLt
    have : i.val = j.val := by omega
    exact hij (Fin.ext this)
  have hdiff : (sidonShift j.val : ℤ) - (sidonShift i.val : ℤ) =
      (2 : ℤ) ^ j.val - (2 : ℤ) ^ i.val := by
    rw [sidonShift_int, sidonShift_int]; ring
  have hmod : (sidonModulus r : ℤ) / 4 = (2 : ℤ) ^ (r - 1) := by
    simp only [sidonModulus]
    have hr' : r + 1 = (r - 1) + 2 := by omega
    rw [hr', pow_add]
    push_cast
    omega
  rw [hdiff, hmod]
  have hpow_le : ∀ k : ℕ, k < r → (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (r - 1) := by
    intro k hk
    have : 2 ^ k ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hpow_pos : ∀ k : ℕ, (1 : ℤ) ≤ (2 : ℤ) ^ k := by
    intro k
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    exact_mod_cast this
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow_lt : (2 : ℤ) ^ i.val < (2 : ℤ) ^ j.val := by
      have : 2 ^ i.val < 2 ^ j.val := Nat.pow_lt_pow_right (by norm_num) hlt
      exact_mod_cast this
    have hpos : 0 < (2 : ℤ) ^ j.val - (2 : ℤ) ^ i.val := by linarith
    rw [abs_of_pos hpos]
    exact ⟨hpos, by linarith [hpow_le j.val j.isLt, hpow_pos i.val]⟩
  · have hpow_lt : (2 : ℤ) ^ j.val < (2 : ℤ) ^ i.val := by
      have : 2 ^ j.val < 2 ^ i.val := Nat.pow_lt_pow_right (by norm_num) hgt
      exact_mod_cast this
    have hneg : (2 : ℤ) ^ j.val - (2 : ℤ) ^ i.val < 0 := by linarith
    rw [abs_of_neg hneg]
    exact ⟨by linarith, by linarith [hpow_le i.val i.isLt, hpow_pos j.val]⟩

/-- Section 4.1 (Sidon-difference distinctness and sheet isolation modulo `d = 2^{r+1}` —
standalone Palomar-grade combinatorial theorem):
for `s_i = 2^i - 1` (`i : Fin r`) and `d = 2^{r+1}`,
(a) `s_0 = 0` and `0 < |s_j - s_i| < d / 4` for all `i ≠ j`;
(b) all ordered nonzero differences `s_j - s_i` (`i ≠ j`) are pairwise distinct modulo `d`;
(c) `s_j - s_i ≡ 0 (mod d) ↔ j = i`;
(d) for every nonzero `h : ZMod d`, at most one ordered pair `(j, i)` satisfies `s_j - s_i ≡ h (mod d)`. -/
theorem thm_4_1_sidon_differences_distinct_mod_d_proved :
    (sidonShift 0 = 0) ∧
    (∀ (r : ℕ) (i j : Fin r), i ≠ j →
      0 < |(sidonShift j.val : ℤ) - (sidonShift i.val : ℤ)| ∧
      |(sidonShift j.val : ℤ) - (sidonShift i.val : ℤ)| < (sidonModulus r : ℤ) / 4) ∧
    (∀ (r : ℕ) (i1 j1 i2 j2 : Fin r), i1 ≠ j1 → i2 ≠ j2 →
      (((sidonShift j1.val : ℤ) - (sidonShift i1.val : ℤ) : ℤ) : ZMod (sidonModulus r)) =
        (((sidonShift j2.val : ℤ) - (sidonShift i2.val : ℤ) : ℤ) : ZMod (sidonModulus r)) →
      i1 = i2 ∧ j1 = j2) ∧
    (∀ (r : ℕ) (i j : Fin r),
      (((sidonShift j.val : ℤ) - (sidonShift i.val : ℤ) : ℤ) : ZMod (sidonModulus r)) = 0 ↔ j = i) ∧
    (∀ (r : ℕ) (h : ZMod (sidonModulus r)), h ≠ 0 →
      Set.Subsingleton {p : Fin r × Fin r |
        (((sidonShift p.1.val : ℤ) - (sidonShift p.2.val : ℤ) : ℤ) : ZMod (sidonModulus r)) = h}) := by
  have hpart2 : ∀ (r : ℕ) (i1 j1 i2 j2 : Fin r), i1 ≠ j1 → i2 ≠ j2 →
      (((sidonShift j1.val : ℤ) - (sidonShift i1.val : ℤ) : ℤ) : ZMod (sidonModulus r)) =
        (((sidonShift j2.val : ℤ) - (sidonShift i2.val : ℤ) : ℤ) : ZMod (sidonModulus r)) →
      i1 = i2 ∧ j1 = j2 := by
    intro r i1 j1 i2 j2 h1 h2 hcong
    set d1 : ℤ := (sidonShift j1.val : ℤ) - (sidonShift i1.val : ℤ)
    set d2 : ℤ := (sidonShift j2.val : ℤ) - (sidonShift i2.val : ℤ)
    have hb1 := sidon_diff_bounds r i1 j1 h1
    have hb2 := sidon_diff_bounds r i2 j2 h2
    have hsub0 : ((d1 - d2 : ℤ) : ZMod (sidonModulus r)) = 0 := by
      push_cast; rw [hcong, sub_self]
    have hdvd : (sidonModulus r : ℤ) ∣ (d1 - d2) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (d1 - d2) (sidonModulus r)).mp hsub0
    have habs_lt : |d1 - d2| < (sidonModulus r : ℤ) := by
      have htri : |d1 - d2| ≤ |d1| + |d2| := abs_sub d1 d2
      have h4 : (sidonModulus r : ℤ) / 4 + (sidonModulus r : ℤ) / 4 ≤ (sidonModulus r : ℤ) := by
        omega
      linarith
    have heq : d1 = d2 := by
      have hzero : d1 - d2 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q = 0 := by
          by_contra hqne
          have hqabs : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
          have hmodpos : (0 : ℤ) < (sidonModulus r : ℤ) := by
            exact_mod_cast Nat.two_pow_pos (r + 1)
          have hge : (sidonModulus r : ℤ) ≤ |d1 - d2| := by
            rw [hq, abs_mul, abs_of_pos hmodpos]
            nlinarith
          linarith
        rw [hq, hq0, mul_zero]
      linarith
    have hpow_eq : (2 : ℤ) ^ j1.val - (2 : ℤ) ^ i1.val = (2 : ℤ) ^ j2.val - (2 : ℤ) ^ i2.val := by
      have h1' : d1 = (2 : ℤ) ^ j1.val - (2 : ℤ) ^ i1.val := by
        dsimp [d1]; rw [sidonShift_int, sidonShift_int]; ring
      have h2' : d2 = (2 : ℤ) ^ j2.val - (2 : ℤ) ^ i2.val := by
        dsimp [d2]; rw [sidonShift_int, sidonShift_int]; ring
      linarith
    have hne1 : i1.val ≠ j1.val := fun h => h1 (Fin.ext h)
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hpos1 : (0 : ℤ) < (2 : ℤ) ^ j1.val - (2 : ℤ) ^ i1.val := by
        have : 2 ^ i1.val < 2 ^ j1.val := Nat.pow_lt_pow_right (by norm_num) hlt1
        have : (2 : ℤ) ^ i1.val < (2 : ℤ) ^ j1.val := by exact_mod_cast this
        linarith
      have hlt2 : i2.val < j2.val := by
        by_contra hge2
        have hle2 : j2.val ≤ i2.val := by omega
        have : 2 ^ j2.val ≤ 2 ^ i2.val := Nat.pow_le_pow_right (by norm_num) hle2
        have : (2 : ℤ) ^ j2.val ≤ (2 : ℤ) ^ i2.val := by exact_mod_cast this
        linarith
      have hnat : 2 ^ j1.val - 2 ^ i1.val = 2 ^ j2.val - 2 ^ i2.val := by
        have hp1 : 2 ^ i1.val ≤ 2 ^ j1.val := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt1)
        have hp2 : 2 ^ i2.val ≤ 2 ^ j2.val := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt2)
        have hcast : ((2 ^ j1.val - 2 ^ i1.val : ℕ) : ℤ) = ((2 ^ j2.val - 2 ^ i2.val : ℕ) : ℤ) := by
          rw [Nat.cast_sub hp1, Nat.cast_sub hp2]
          push_cast
          exact hpow_eq
        exact_mod_cast hcast
      obtain ⟨hi, hj⟩ := two_pow_sub_eq_imp i1.val j1.val i2.val j2.val hlt1 hlt2 hnat
      exact ⟨Fin.ext hi, Fin.ext hj⟩
    · have hneg1 : (2 : ℤ) ^ j1.val - (2 : ℤ) ^ i1.val < 0 := by
        have : 2 ^ j1.val < 2 ^ i1.val := Nat.pow_lt_pow_right (by norm_num) hgt1
        have : (2 : ℤ) ^ j1.val < (2 : ℤ) ^ i1.val := by exact_mod_cast this
        linarith
      have hgt2 : j2.val < i2.val := by
        by_contra hle2
        have : 2 ^ i2.val ≤ 2 ^ j2.val := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : (2 : ℤ) ^ i2.val ≤ (2 : ℤ) ^ j2.val := by exact_mod_cast this
        linarith
      have hnat : 2 ^ i1.val - 2 ^ j1.val = 2 ^ i2.val - 2 ^ j2.val := by
        have hp1 : 2 ^ j1.val ≤ 2 ^ i1.val := Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt1)
        have hp2 : 2 ^ j2.val ≤ 2 ^ i2.val := Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt2)
        have hcast : ((2 ^ i1.val - 2 ^ j1.val : ℕ) : ℤ) = ((2 ^ i2.val - 2 ^ j2.val : ℕ) : ℤ) := by
          rw [Nat.cast_sub hp1, Nat.cast_sub hp2]
          push_cast
          linarith
        exact_mod_cast hcast
      obtain ⟨hj, hi⟩ := two_pow_sub_eq_imp j1.val i1.val j2.val i2.val hgt1 hgt2 hnat
      exact ⟨Fin.ext hi, Fin.ext hj⟩
  refine ⟨rfl, sidon_diff_bounds, hpart2, ?_, ?_⟩
  · intro r i j
    constructor
    · intro h0
      by_contra hne
      have hb := sidon_diff_bounds r i j (Ne.symm hne)
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (sidonModulus r)).mp h0
      obtain ⟨q, hq⟩ := hdvd
      have hmodpos : (0 : ℤ) < (sidonModulus r : ℤ) := by
        exact_mod_cast Nat.two_pow_pos (r + 1)
      have hqne : q ≠ 0 := by
        intro hq0; rw [hq, hq0, mul_zero, abs_zero] at hb; linarith
      have hqabs : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
      have hge : (sidonModulus r : ℤ) ≤ |(sidonShift j.val : ℤ) - (sidonShift i.val : ℤ)| := by
        rw [hq, abs_mul, abs_of_pos hmodpos]
        nlinarith
      omega
    · rintro rfl
      simp
  · intro r h hh p1 hp1 p2 hp2
    have hne1 : p1.2 ≠ p1.1 := by
      intro heq
      have h0 : (((sidonShift p1.1.val : ℤ) - (sidonShift p1.2.val : ℤ) : ℤ) :
          ZMod (sidonModulus r)) = 0 := by
        rw [heq, sub_self, Int.cast_zero]
      exact hh (hp1.symm.trans h0)
    have hne2 : p2.2 ≠ p2.1 := by
      intro heq
      have h0 : (((sidonShift p2.1.val : ℤ) - (sidonShift p2.2.val : ℤ) : ℤ) :
          ZMod (sidonModulus r)) = 0 := by
        rw [heq, sub_self, Int.cast_zero]
      exact hh (hp2.symm.trans h0)
    have hcong : (((sidonShift p1.1.val : ℤ) - (sidonShift p1.2.val : ℤ) : ℤ) :
        ZMod (sidonModulus r)) =
        (((sidonShift p2.1.val : ℤ) - (sidonShift p2.2.val : ℤ) : ℤ) :
          ZMod (sidonModulus r)) := hp1.trans hp2.symm
    obtain ⟨hi, hj⟩ := hpart2 r p1.2 p1.1 p2.2 p2.1 hne1 hne2 hcong
    exact Prod.ext hj hi

/-! ### Theorem 4.3: Reidemeister–Schreier Free Kernel of `F₂ → ℤ/dℤ` -/

private def cyclicShiftHom (d : ℕ) [NeZero d] :
    FreeGroup (Option (Fin d)) →* FreeGroup (Option (Fin d)) :=
  FreeGroup.lift fun
    | none => FreeGroup.of none
    | some j =>
      if h : j.val + 1 < d then
        FreeGroup.of (some ⟨j.val + 1, h⟩)
      else
        FreeGroup.of none * FreeGroup.of (some ⟨0, NeZero.pos d⟩) * (FreeGroup.of none)⁻¹

private def cyclicShiftInvHom (d : ℕ) [NeZero d] :
    FreeGroup (Option (Fin d)) →* FreeGroup (Option (Fin d)) :=
  FreeGroup.lift fun
    | none => FreeGroup.of none
    | some j =>
      if h : 0 < j.val then
        FreeGroup.of (some ⟨j.val - 1, by omega⟩)
      else
        (FreeGroup.of none)⁻¹ *
          FreeGroup.of (some ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) *
          FreeGroup.of none

private lemma cyclicShiftHom_comp_inv (d : ℕ) [NeZero d] :
    (cyclicShiftHom d).comp (cyclicShiftInvHom d) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro g
  cases g with
  | none =>
    simp [cyclicShiftHom, cyclicShiftInvHom]
  | some j =>
    change cyclicShiftHom d (cyclicShiftInvHom d (FreeGroup.of (some j))) = FreeGroup.of (some j)
    by_cases hj : 0 < j.val
    · have hj1 : j.val - 1 + 1 < d := by omega
      have heq : (⟨j.val - 1 + 1, hj1⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      simp only [cyclicShiftInvHom, FreeGroup.lift_apply_of, hj, dite_true,
        cyclicShiftHom, hj1, heq]
    · have hj0 : j = ⟨0, NeZero.pos d⟩ := Fin.ext (by dsimp; omega)
      have hlast : ¬ (d - 1 + 1 < d) := by have := NeZero.pos d; omega
      simp only [cyclicShiftInvHom, FreeGroup.lift_apply_of, hj, dite_false,
        map_mul, map_inv, cyclicShiftHom, hlast]
      rw [hj0]
      group

private lemma cyclicShiftInvHom_comp (d : ℕ) [NeZero d] :
    (cyclicShiftInvHom d).comp (cyclicShiftHom d) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro g
  cases g with
  | none =>
    simp [cyclicShiftHom, cyclicShiftInvHom]
  | some j =>
    change cyclicShiftInvHom d (cyclicShiftHom d (FreeGroup.of (some j))) = FreeGroup.of (some j)
    by_cases hj : j.val + 1 < d
    · have hj1 : 0 < j.val + 1 := Nat.succ_pos _
      have heq : (⟨j.val + 1 - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp)
      simp only [cyclicShiftHom, FreeGroup.lift_apply_of, hj, dite_true,
        cyclicShiftInvHom, hj1, heq]
    · have hjd : j = ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      simp only [cyclicShiftHom, FreeGroup.lift_apply_of, hj, dite_false,
        map_mul, map_inv, cyclicShiftInvHom, lt_irrefl]
      rw [hjd]
      group

private def cyclicShiftAut (d : ℕ) [NeZero d] :
    FreeGroup (Option (Fin d)) ≃* FreeGroup (Option (Fin d)) where
  toFun := cyclicShiftHom d
  invFun := cyclicShiftInvHom d
  left_inv w := congrArg (fun φ => φ w) (cyclicShiftInvHom_comp d)
  right_inv w := congrArg (fun φ => φ w) (cyclicShiftHom_comp_inv d)
  map_mul' := (cyclicShiftHom d).map_mul

private lemma cyclicShiftAut_none (d : ℕ) [NeZero d] :
    cyclicShiftAut d (FreeGroup.of none) = FreeGroup.of none := by
  change cyclicShiftHom d (FreeGroup.of none) = FreeGroup.of none
  simp [cyclicShiftHom]

private lemma cyclicShiftAut_pow_none (d : ℕ) [NeZero d] (m : ℕ) :
    ((cyclicShiftAut d) ^ m) (FreeGroup.of none) = FreeGroup.of none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change cyclicShiftAut d (((cyclicShiftAut d) ^ m) (FreeGroup.of none)) = _
    rw [ih, cyclicShiftAut_none]

private lemma cyclicShiftAut_pow_some_lt (d : ℕ) [NeZero d] (j : Fin d) (m : ℕ)
    (hm : j.val + m < d) :
    ((cyclicShiftAut d) ^ m) (FreeGroup.of (some j)) =
      FreeGroup.of (some ⟨j.val + m, hm⟩) := by
  induction m with
  | zero =>
    rw [pow_zero]
    change FreeGroup.of (some j) = FreeGroup.of (some ⟨j.val + 0, hm⟩)
    simp only [add_zero, Fin.eta]
  | succ m ih =>
    rw [pow_succ']
    change cyclicShiftAut d (((cyclicShiftAut d) ^ m) (FreeGroup.of (some j))) = _
    rw [ih (by omega)]
    have hlt : j.val + m + 1 < d := by omega
    change cyclicShiftHom d (FreeGroup.of (some ⟨j.val + m, by omega⟩)) = _
    simp only [cyclicShiftHom, FreeGroup.lift_apply_of, hlt, dite_true]
    congr 2

private lemma cyclicShiftAut_pow_d (d : ℕ) [NeZero d] (w : FreeGroup (Option (Fin d))) :
    ((cyclicShiftAut d) ^ d) w = FreeGroup.of none * w * (FreeGroup.of none)⁻¹ := by
  let f1 : FreeGroup (Option (Fin d)) →* FreeGroup (Option (Fin d)) :=
    ((cyclicShiftAut d) ^ d).toMonoidHom
  let f2 : FreeGroup (Option (Fin d)) →* FreeGroup (Option (Fin d)) :=
    (MulAut.conj (FreeGroup.of none)).toMonoidHom
  suffices h : f1 = f2 from congrArg (fun φ => φ w) h
  apply FreeGroup.ext_hom
  intro g
  cases g with
  | none =>
    simp [f1, f2, cyclicShiftAut_pow_none]
  | some j =>
    have hpow : (cyclicShiftAut d) ^ d =
        (cyclicShiftAut d) ^ j.val * (cyclicShiftAut d) * (cyclicShiftAut d) ^ (d - 1 - j.val) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    change ((cyclicShiftAut d) ^ d) (FreeGroup.of (some j)) =
      FreeGroup.of none * FreeGroup.of (some j) * (FreeGroup.of none)⁻¹
    rw [hpow]
    change ((cyclicShiftAut d) ^ j.val)
      (cyclicShiftAut d (((cyclicShiftAut d) ^ (d - 1 - j.val)) (FreeGroup.of (some j)))) = _
    rw [cyclicShiftAut_pow_some_lt d j (d - 1 - j.val) (by omega)]
    have hlast : ¬ ((j.val + (d - 1 - j.val)) + 1 < d) := by omega
    have hstep : cyclicShiftAut d (FreeGroup.of (some ⟨j.val + (d - 1 - j.val), by omega⟩)) =
        FreeGroup.of none * FreeGroup.of (some ⟨0, NeZero.pos d⟩) * (FreeGroup.of none)⁻¹ := by
      change cyclicShiftHom d (FreeGroup.of (some ⟨j.val + (d - 1 - j.val), by omega⟩)) = _
      simp [cyclicShiftHom, hlast]
    rw [hstep, map_mul, map_mul, map_inv, cyclicShiftAut_pow_none,
        cyclicShiftAut_pow_some_lt d ⟨0, NeZero.pos d⟩ j.val (by simp)]
    have hfin : (⟨0 + j.val, by simp⟩ : Fin d) = j := Fin.ext (by simp)
    rw [hfin]

private def cyclicPermA (d : ℕ) [NeZero d] :
    Equiv.Perm (FreeGroup (Option (Fin d)) × Fin d) where
  toFun p :=
    if h : p.2.val + 1 < d then
      (cyclicShiftAut d p.1, ⟨p.2.val + 1, h⟩)
    else
      (cyclicShiftAut d p.1 * FreeGroup.of none, ⟨0, NeZero.pos d⟩)
  invFun p :=
    if h : 0 < p.2.val then
      ((cyclicShiftAut d).symm p.1, ⟨p.2.val - 1, by omega⟩)
    else
      ((cyclicShiftAut d).symm (p.1 * (FreeGroup.of none)⁻¹),
        ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩)
  left_inv p := by
    rcases p with ⟨k, r⟩
    by_cases h : r.val + 1 < d
    · have h0 : 0 < r.val + 1 := Nat.succ_pos _
      have hfin : (⟨r.val + 1 - 1, by omega⟩ : Fin d) = r := Fin.ext (by dsimp)
      simp only [h, dite_true, h0, MulEquiv.symm_apply_apply, hfin]
    · have hr : r = ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
        have := NeZero.pos d; exact Fin.ext (by dsimp; omega)
      simp only [h, dite_false, lt_irrefl, mul_inv_cancel_right, MulEquiv.symm_apply_apply]
      rw [hr]
  right_inv p := by
    rcases p with ⟨k, r⟩
    by_cases h : 0 < r.val
    · have h1 : r.val - 1 + 1 < d := by omega
      have hfin : (⟨r.val - 1 + 1, h1⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
      simp only [h, dite_true, h1, MulEquiv.apply_symm_apply, hfin]
    · have hr : r = ⟨0, NeZero.pos d⟩ := Fin.ext (by dsimp; omega)
      have hlast : ¬ (d - 1 + 1 < d) := by have := NeZero.pos d; omega
      simp only [h, dite_false, hlast, MulEquiv.apply_symm_apply, inv_mul_cancel_right]
      rw [hr]

private def cyclicPermL (d : ℕ) [NeZero d] (k : FreeGroup (Option (Fin d))) :
    Equiv.Perm (FreeGroup (Option (Fin d)) × Fin d) where
  toFun p := (k * p.1, p.2)
  invFun p := (k⁻¹ * p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private lemma cyclicPermL_hom (d : ℕ) [NeZero d] (k1 k2 : FreeGroup (Option (Fin d))) :
    cyclicPermL d (k1 * k2) = cyclicPermL d k1 * cyclicPermL d k2 := by
  apply Equiv.ext
  rintro ⟨k, r⟩
  exact Prod.ext (mul_assoc k1 k2 k) rfl

private lemma cyclicPermA_conj_L (d : ℕ) [NeZero d] (k : FreeGroup (Option (Fin d))) :
    cyclicPermA d * cyclicPermL d k * (cyclicPermA d)⁻¹ =
      cyclicPermL d (cyclicShiftAut d k) := by
  apply Equiv.ext
  rintro ⟨k', r⟩
  change cyclicPermA d (cyclicPermL d k ((cyclicPermA d).symm (k', r))) =
    (cyclicShiftAut d k * k', r)
  by_cases h : 0 < r.val
  · have h1 : r.val - 1 + 1 < d := by omega
    have hfin : (⟨r.val - 1 + 1, h1⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
    simp only [cyclicPermA, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, cyclicPermL,
      h, dite_true, h1, map_mul, MulEquiv.apply_symm_apply, hfin]
  · have hlast : ¬ (d - 1 + 1 < d) := by have := NeZero.pos d; omega
    have hr : r = ⟨0, NeZero.pos d⟩ := Fin.ext (by dsimp; omega)
    simp only [cyclicPermA, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, cyclicPermL,
      h, dite_false, hlast, map_mul, MulEquiv.apply_symm_apply, mul_assoc,
      inv_mul_cancel, mul_one]
    rw [hr]

private lemma cyclicPermA_pow_conj_L (d : ℕ) [NeZero d] (m : ℕ)
    (k : FreeGroup (Option (Fin d))) :
    (cyclicPermA d) ^ m * cyclicPermL d k * ((cyclicPermA d) ^ m)⁻¹ =
      cyclicPermL d (((cyclicShiftAut d) ^ m) k) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', mul_inv_rev]
    calc
      cyclicPermA d * (cyclicPermA d) ^ m * cyclicPermL d k *
          (((cyclicPermA d) ^ m)⁻¹ * (cyclicPermA d)⁻¹)
          = cyclicPermA d *
              ((cyclicPermA d) ^ m * cyclicPermL d k * ((cyclicPermA d) ^ m)⁻¹) *
              (cyclicPermA d)⁻¹ := by group
      _ = cyclicPermA d * cyclicPermL d (((cyclicShiftAut d) ^ m) k) *
            (cyclicPermA d)⁻¹ := by rw [ih]
      _ = cyclicPermL d (cyclicShiftAut d (((cyclicShiftAut d) ^ m) k)) :=
            cyclicPermA_conj_L d _
      _ = cyclicPermL d (((cyclicShiftAut d) ^ (m + 1)) k) := by
            rw [pow_succ']; rfl

private lemma cyclicPermA_pow_lt (d : ℕ) [NeZero d] (m : ℕ)
    (k : FreeGroup (Option (Fin d))) (r : Fin d) (hm : r.val + m < d) :
    ((cyclicPermA d) ^ m) (k, r) = (((cyclicShiftAut d) ^ m) k, ⟨r.val + m, hm⟩) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    change (k, r) = (k, ⟨r.val + 0, hm⟩)
    simp only [add_zero, Fin.eta]
  | succ m ih =>
    rw [pow_succ']
    change cyclicPermA d (((cyclicPermA d) ^ m) (k, r)) = _
    rw [ih (by omega)]
    have hlt : r.val + m + 1 < d := by omega
    simp only [cyclicPermA, Equiv.coe_fn_mk, hlt, dite_true]
    apply Prod.ext
    · rw [pow_succ']; rfl
    · rfl

private lemma cyclicPermA_pow_d (d : ℕ) [NeZero d] :
    (cyclicPermA d) ^ d = cyclicPermL d (FreeGroup.of none) := by
  apply Equiv.ext
  rintro ⟨k, r⟩
  have hpow : (cyclicPermA d) ^ d =
      (cyclicPermA d) ^ r.val * cyclicPermA d * (cyclicPermA d) ^ (d - 1 - r.val) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow]
  change ((cyclicPermA d) ^ r.val)
    (cyclicPermA d (((cyclicPermA d) ^ (d - 1 - r.val)) (k, r))) = (FreeGroup.of none * k, r)
  rw [cyclicPermA_pow_lt d (d - 1 - r.val) k r (by omega)]
  have hlast : ¬ ((r.val + (d - 1 - r.val)) + 1 < d) := by omega
  have hstep : cyclicPermA d (((cyclicShiftAut d) ^ (d - 1 - r.val)) k,
      ⟨r.val + (d - 1 - r.val), by omega⟩) =
      (cyclicShiftAut d (((cyclicShiftAut d) ^ (d - 1 - r.val)) k) * FreeGroup.of none,
        ⟨0, NeZero.pos d⟩) := by
    simp [cyclicPermA, hlast]
  rw [hstep, cyclicPermA_pow_lt d r.val _ ⟨0, NeZero.pos d⟩ (by simp)]
  have hfin : (⟨0 + r.val, by simp⟩ : Fin d) = r := Fin.ext (by simp)
  have hfst : ((cyclicShiftAut d) ^ r.val)
      (cyclicShiftAut d (((cyclicShiftAut d) ^ (d - 1 - r.val)) k) * FreeGroup.of none) =
      FreeGroup.of none * k := by
    rw [map_mul, cyclicShiftAut_pow_none]
    have hpow' : (cyclicShiftAut d) ^ d =
        (cyclicShiftAut d) ^ r.val * cyclicShiftAut d * (cyclicShiftAut d) ^ (d - 1 - r.val) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    have hcomp : ((cyclicShiftAut d) ^ r.val)
        (cyclicShiftAut d (((cyclicShiftAut d) ^ (d - 1 - r.val)) k)) =
        ((cyclicShiftAut d) ^ d) k := by
      rw [hpow']
      rfl
    rw [hcomp, cyclicShiftAut_pow_d]
    group
  exact Prod.ext hfst hfin

/-- Section 4.3 (Reidemeister–Schreier free basis of `ker(F₂ → ℤ/dℤ)` and branch-locus quotient
`a^d = 1` — standalone Palomar-grade free-group covering theorem):
for `d ≥ 1` and `ε_d : FreeGroup Bool →* Multiplicative (ZMod d)` sending `a = of false ↦ 1`,
`x = of true ↦ 0`:
(a) `ε_d.ker ≃* FreeGroup (Option (Fin d))` via `none ↦ a^d`, `some j ↦ a^j x a^{-j}`;
(b) quotienting `ε_d.ker` by the normal closure of `a^d` gives `FreeGroup (Fin d)` sending
`a^h (a^{s_i} x a^{-s_i}) a^{-h}` to `x[(h + s_i) mod d]` (exact eq. (4.3)). -/
theorem thm_4_3_cyclic_cover_free_kernel_proved :
    ∀ (d : ℕ) [NeZero d],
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
            q ⟨g, hg⟩ = FreeGroup.of ⟨(h + s) % d, Nat.mod_lt _ (NeZero.pos d)⟩) := by
  intro d _
  let a : FreeGroup Bool := FreeGroup.of false
  let x : FreeGroup Bool := FreeGroup.of true
  let eps : FreeGroup Bool →* Multiplicative (ZMod d) :=
    FreeGroup.lift (fun b => if b then 1 else Multiplicative.ofAdd (1 : ZMod d))
  have heps_a : eps a = Multiplicative.ofAdd (1 : ZMod d) := by
    simp [eps, a]
  have heps_x : eps x = 1 := by
    simp [eps, x]
  have had_ker : a ^ d ∈ eps.ker := by
    rw [MonoidHom.mem_ker, map_pow, heps_a]
    change Multiplicative.ofAdd (d • (1 : ZMod d)) = Multiplicative.ofAdd (0 : ZMod d)
    simp
  have hconj_ker : ∀ m : ℤ, a ^ m * x * a ^ (-m) ∈ eps.ker := by
    intro m
    rw [MonoidHom.mem_ker, map_mul, map_mul, heps_x, mul_one, ← map_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, map_one]
  let f : FreeGroup (Option (Fin d)) →* eps.ker :=
    FreeGroup.lift fun
      | none => ⟨a ^ d, had_ker⟩
      | some j => ⟨a ^ (j.val : ℤ) * x * a ^ (-(j.val : ℤ)), hconj_ker (j.val : ℤ)⟩
  let act : FreeGroup Bool →* Equiv.Perm (FreeGroup (Option (Fin d)) × Fin d) :=
    FreeGroup.lift fun b =>
      if b then cyclicPermL d (FreeGroup.of (some ⟨0, NeZero.pos d⟩)) else cyclicPermA d
  have hact_a : act a = cyclicPermA d := by simp [act, a]
  have hact_x : act x = cyclicPermL d (FreeGroup.of (some ⟨0, NeZero.pos d⟩)) := by simp [act, x]
  have hact_f : ∀ w : FreeGroup (Option (Fin d)), act (f w).1 = cyclicPermL d w := by
    let lhs : FreeGroup (Option (Fin d)) →* Equiv.Perm (FreeGroup (Option (Fin d)) × Fin d) :=
      act.comp (eps.ker.subtype.comp f)
    let rhs : FreeGroup (Option (Fin d)) →* Equiv.Perm (FreeGroup (Option (Fin d)) × Fin d) :=
      { toFun := cyclicPermL d
        map_one' := by apply Equiv.ext; rintro ⟨k, r⟩; exact Prod.ext (one_mul k) rfl
        map_mul' := cyclicPermL_hom d }
    suffices h : lhs = rhs from fun w => congrArg (fun φ => φ w) h
    apply FreeGroup.ext_hom
    intro g
    cases g with
    | none =>
      simp only [lhs, rhs, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_mk,
        OneHom.coe_mk, f, FreeGroup.lift_apply_of, map_pow, hact_a]
      exact cyclicPermA_pow_d d
    | some j =>
      simp only [lhs, rhs, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_mk,
        OneHom.coe_mk, f, FreeGroup.lift_apply_of]
      rw [map_mul, map_mul, map_zpow, map_zpow, zpow_neg, zpow_natCast, hact_a, hact_x,
          cyclicPermA_pow_conj_L d j.val,
          cyclicShiftAut_pow_some_lt d ⟨0, NeZero.pos d⟩ j.val (by simp)]
      have hfin : (⟨0 + j.val, by simp⟩ : Fin d) = j := Fin.ext (by simp)
      rw [hfin]
  have hf_inj : Function.Injective f := by
    intro w1 w2 h
    have h1 : act (f w1).1 = act (f w2).1 := by rw [h]
    rw [hact_f, hact_f] at h1
    have h2 := congrArg (fun σ => (σ (1, ⟨0, NeZero.pos d⟩)).1) h1
    simpa [cyclicPermL] using h2
  have hf_conj : ∀ w : FreeGroup (Option (Fin d)),
      a * (f w).1 * a⁻¹ = (f (cyclicShiftAut d w)).1 := by
    let c1 : FreeGroup (Option (Fin d)) →* FreeGroup Bool :=
      (MulAut.conj a).toMonoidHom.comp (eps.ker.subtype.comp f)
    let c2 : FreeGroup (Option (Fin d)) →* FreeGroup Bool :=
      (eps.ker.subtype.comp f).comp (cyclicShiftAut d).toMonoidHom
    suffices h : c1 = c2 from fun w => congrArg (fun φ => φ w) h
    apply FreeGroup.ext_hom
    intro g
    cases g with
    | none =>
      simp only [c1, c2, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, cyclicShiftAut_none, f, FreeGroup.lift_apply_of]
      have hcomm : a * a ^ d = a ^ d * a := by
        rw [← pow_succ', ← pow_succ]
      rw [hcomm, mul_inv_cancel_right]
    | some j =>
      simp only [c1, c2, MonoidHom.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply]
      have hfj : (f (FreeGroup.of (some j))).1 = a ^ (j.val : ℤ) * x * a ^ (-(j.val : ℤ)) := by
        simp [f]
      rw [hfj]
      by_cases hj : j.val + 1 < d
      · have hsh : cyclicShiftAut d (FreeGroup.of (some j)) =
            FreeGroup.of (some ⟨j.val + 1, hj⟩) := by
          change cyclicShiftHom d (FreeGroup.of (some j)) = _
          simp [cyclicShiftHom, hj]
        rw [hsh]
        have hfj1 : (f (FreeGroup.of (some ⟨j.val + 1, hj⟩))).1 =
            a ^ ((j.val + 1 : ℕ) : ℤ) * x * a ^ (-((j.val + 1 : ℕ) : ℤ)) := by
          simp only [f, FreeGroup.lift_apply_of]
        rw [hfj1]
        have h1 : a * a ^ (j.val : ℤ) = a ^ ((j.val + 1 : ℕ) : ℤ) := by
          rw [← zpow_one_add]; congr 1; omega
        have h2 : a ^ (-(j.val : ℤ)) * a⁻¹ = a ^ (-((j.val + 1 : ℕ) : ℤ)) := by
          rw [← zpow_sub_one]; congr 1; omega
        calc
          a * (a ^ (j.val : ℤ) * x * a ^ (-(j.val : ℤ))) * a⁻¹
              = (a * a ^ (j.val : ℤ)) * x * (a ^ (-(j.val : ℤ)) * a⁻¹) := by group
          _ = a ^ ((j.val + 1 : ℕ) : ℤ) * x * a ^ (-((j.val + 1 : ℕ) : ℤ)) := by rw [h1, h2]
      · have hsh : cyclicShiftAut d (FreeGroup.of (some j)) =
            FreeGroup.of none * FreeGroup.of (some ⟨0, NeZero.pos d⟩) * (FreeGroup.of none)⁻¹ := by
          change cyclicShiftHom d (FreeGroup.of (some j)) = _
          simp [cyclicShiftHom, hj]
        rw [hsh, map_mul, map_mul, map_inv]
        have hfnone : (f (FreeGroup.of none)).1 = a ^ d := by simp [f]
        have hf0 : (f (FreeGroup.of (some ⟨0, NeZero.pos d⟩))).1 = x := by simp [f]
        simp only [Subgroup.coe_mul, InvMemClass.coe_inv, hfnone, hf0]
        have h1 : a * a ^ (j.val : ℤ) = a ^ d := by
          rw [← zpow_one_add, ← zpow_natCast]; congr 1; omega
        have h2 : a ^ (-(j.val : ℤ)) * a⁻¹ = (a ^ d)⁻¹ := by
          rw [← zpow_sub_one, ← zpow_natCast, ← zpow_neg]; congr 1; omega
        calc
          a * (a ^ (j.val : ℤ) * x * a ^ (-(j.val : ℤ))) * a⁻¹
              = (a * a ^ (j.val : ℤ)) * x * (a ^ (-(j.val : ℤ)) * a⁻¹) := by group
          _ = a ^ d * x * (a ^ d)⁻¹ := by rw [h1, h2]
  have hf_conj_inv : ∀ w : FreeGroup (Option (Fin d)),
      a⁻¹ * (f w).1 * a = (f ((cyclicShiftAut d).symm w)).1 := by
    intro w
    have h := hf_conj ((cyclicShiftAut d).symm w)
    simp only [MulEquiv.apply_symm_apply] at h
    calc
      a⁻¹ * (f w).1 * a = a⁻¹ * (a * (f ((cyclicShiftAut d).symm w)).1 * a⁻¹) * a := by rw [h]
      _ = (f ((cyclicShiftAut d).symm w)).1 := by group
  have hstep : ∀ (u : FreeGroup Bool) (q : FreeGroup (Option (Fin d)) × Fin d),
      eps (u * ((f q.1).1 * a ^ (q.2.val : ℤ))) =
        Multiplicative.ofAdd (((act u q).2.val : ZMod d)) ∧
      u * ((f q.1).1 * a ^ (q.2.val : ℤ)) =
        (f (act u q).1).1 * a ^ ((act u q).2.val : ℤ) := by
    intro u
    induction u using FreeGroup.induction_on with
    | one =>
      intro ⟨k, r⟩
      constructor
      · simp only [one_mul, map_one, Equiv.Perm.coe_one, id_eq, map_mul,
          MonoidHom.mem_ker.mp (f k).2, map_zpow, heps_a]
        change Multiplicative.ofAdd ((r.val : ℤ) • (1 : ZMod d)) = _
        simp
      · simp
    | of b =>
      intro ⟨k, r⟩
      cases b with
      | false =>
        by_cases hr : r.val + 1 < d
        · have hact_eq : act (FreeGroup.of false) (k, r) =
              (cyclicShiftAut d k, ⟨r.val + 1, hr⟩) := by
            simp [act, cyclicPermA, hr]
          rw [hact_eq]
          have he : eps (a * ((f k).1 * a ^ (r.val : ℤ))) =
              Multiplicative.ofAdd (((r.val + 1 : ℕ) : ZMod d)) := by
            rw [map_mul, map_mul, MonoidHom.mem_ker.mp (f k).2, one_mul, map_zpow, heps_a]
            change Multiplicative.ofAdd ((1 : ZMod d) + (r.val : ℤ) • (1 : ZMod d)) = _
            simp [add_comm]
          have hg : a * ((f k).1 * a ^ (r.val : ℤ)) =
              (f (cyclicShiftAut d k)).1 * a ^ ((r.val + 1 : ℕ) : ℤ) := by
            have hconj := hf_conj k
            have ha1 : a * a ^ (r.val : ℤ) = a ^ ((r.val + 1 : ℕ) : ℤ) := by
              rw [← zpow_one_add]; congr 1; omega
            calc
              a * ((f k).1 * a ^ (r.val : ℤ))
                  = (a * (f k).1 * a⁻¹) * (a * a ^ (r.val : ℤ)) := by group
              _ = (f (cyclicShiftAut d k)).1 * a ^ ((r.val + 1 : ℕ) : ℤ) := by rw [hconj, ha1]
          exact ⟨he, hg⟩
        · have hrd : r.val + 1 = d := by omega
          have hact_eq : act (FreeGroup.of false) (k, r) =
              (cyclicShiftAut d k * FreeGroup.of none, ⟨0, NeZero.pos d⟩) := by
            simp [act, cyclicPermA, hr]
          rw [hact_eq]
          simp only [Nat.cast_zero, zpow_zero, mul_one]
          have he : eps (a * ((f k).1 * a ^ (r.val : ℤ))) = Multiplicative.ofAdd (0 : ZMod d) := by
            rw [map_mul, map_mul, MonoidHom.mem_ker.mp (f k).2, one_mul, map_zpow, heps_a]
            change Multiplicative.ofAdd ((1 : ZMod d) + (r.val : ℤ) • (1 : ZMod d)) = _
            have hadd : (1 : ZMod d) + (r.val : ZMod d) = ((r.val + 1 : ℕ) : ZMod d) := by
              push_cast; ring
            simp [hadd, hrd]
          have hg : a * ((f k).1 * a ^ (r.val : ℤ)) =
              (f (cyclicShiftAut d k * FreeGroup.of none)).1 := by
            have hconj := hf_conj k
            have ha1 : a * a ^ (r.val : ℤ) = a ^ d := by
              rw [← zpow_one_add, ← zpow_natCast]; congr 1; omega
            have hfnone : (f (FreeGroup.of none)).1 = a ^ d := by simp [f]
            calc
              a * ((f k).1 * a ^ (r.val : ℤ))
                  = (a * (f k).1 * a⁻¹) * (a * a ^ (r.val : ℤ)) := by group
              _ = (f (cyclicShiftAut d k)).1 * (f (FreeGroup.of none)).1 := by
                    rw [hconj, ha1, hfnone]
              _ = (f (cyclicShiftAut d k * FreeGroup.of none)).1 := by
                    rw [map_mul]; rfl
          exact ⟨he, hg⟩
      | true =>
        have hact_eq : act (FreeGroup.of true) (k, r) =
            (FreeGroup.of (some ⟨0, NeZero.pos d⟩) * k, r) := by
          simp [act, cyclicPermL]
        rw [hact_eq]
        have he : eps (x * ((f k).1 * a ^ (r.val : ℤ))) =
            Multiplicative.ofAdd (r.val : ZMod d) := by
          rw [map_mul, map_mul, heps_x, MonoidHom.mem_ker.mp (f k).2, one_mul, one_mul,
              map_zpow, heps_a]
          change Multiplicative.ofAdd ((r.val : ℤ) • (1 : ZMod d)) = _
          simp
        have hg : x * ((f k).1 * a ^ (r.val : ℤ)) =
            (f (FreeGroup.of (some ⟨0, NeZero.pos d⟩) * k)).1 * a ^ (r.val : ℤ) := by
          have hf0 : (f (FreeGroup.of (some ⟨0, NeZero.pos d⟩))).1 = x := by simp [f]
          rw [map_mul, Subgroup.coe_mul, hf0, mul_assoc]
        exact ⟨he, hg⟩
    | inv_of b _ =>
      intro ⟨k, r⟩
      cases b with
      | false =>
        by_cases hr : 0 < r.val
        · have hact_eq : act (FreeGroup.of false)⁻¹ (k, r) =
              ((cyclicShiftAut d).symm k, ⟨r.val - 1, by omega⟩) := by
            rw [map_inv, hact_a]
            change (cyclicPermA d).symm (k, r) = _
            simp only [cyclicPermA, Equiv.coe_fn_symm_mk, hr, dite_true]
          rw [hact_eq]
          have he : eps (a⁻¹ * ((f k).1 * a ^ (r.val : ℤ))) =
              Multiplicative.ofAdd (((r.val - 1 : ℕ) : ZMod d)) := by
            rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp (f k).2, one_mul,
                map_zpow, heps_a]
            change Multiplicative.ofAdd (-(1 : ZMod d) + (r.val : ℤ) • (1 : ZMod d)) = _
            rw [zsmul_eq_mul, mul_one, Int.cast_natCast, Nat.cast_sub hr, Nat.cast_one]
            ring_nf
          have hg : a⁻¹ * ((f k).1 * a ^ (r.val : ℤ)) =
              (f ((cyclicShiftAut d).symm k)).1 * a ^ ((r.val - 1 : ℕ) : ℤ) := by
            have hconj := hf_conj_inv k
            have ha1 : a⁻¹ * a ^ (r.val : ℤ) = a ^ ((r.val - 1 : ℕ) : ℤ) := by
              rw [← zpow_neg_one a, ← zpow_add]; congr 1; omega
            calc
              a⁻¹ * ((f k).1 * a ^ (r.val : ℤ))
                  = (a⁻¹ * (f k).1 * a) * (a⁻¹ * a ^ (r.val : ℤ)) := by group
              _ = (f ((cyclicShiftAut d).symm k)).1 * a ^ ((r.val - 1 : ℕ) : ℤ) := by
                    rw [hconj, ha1]
          exact ⟨he, hg⟩
        · have hr0 : r.val = 0 := by omega
          have hact_eq : act (FreeGroup.of false)⁻¹ (k, r) =
              ((cyclicShiftAut d).symm (k * (FreeGroup.of none)⁻¹),
                ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩) := by
            rw [map_inv, hact_a]
            change (cyclicPermA d).symm (k, r) = _
            simp only [cyclicPermA, Equiv.coe_fn_symm_mk, hr, dite_false]
          rw [hact_eq, hr0, Nat.cast_zero, zpow_zero, mul_one]
          have he : eps (a⁻¹ * (f k).1) = Multiplicative.ofAdd (((d - 1 : ℕ) : ZMod d)) := by
            rw [map_mul, map_inv, MonoidHom.mem_ker.mp (f k).2, mul_one, heps_a]
            have hd : 1 ≤ d := NeZero.pos d
            change Multiplicative.ofAdd (-(1 : ZMod d)) = _
            rw [Nat.cast_sub hd, Nat.cast_one, ZMod.natCast_self, zero_sub]
          have hg : a⁻¹ * (f k).1 =
              (f ((cyclicShiftAut d).symm (k * (FreeGroup.of none)⁻¹))).1 *
                a ^ ((d - 1 : ℕ) : ℤ) := by
            have hconj := hf_conj_inv (k * (FreeGroup.of none)⁻¹)
            have hfnone : (f (FreeGroup.of none)).1 = a ^ d := by simp [f]
            have hnone : (f (k * (FreeGroup.of none)⁻¹)).1 = (f k).1 * (a ^ d)⁻¹ := by
              rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, hfnone]
            have ha1 : a * a ^ ((d - 1 : ℕ) : ℤ) = a ^ d := by
              rw [← zpow_one_add, ← zpow_natCast]; congr 1
              have := NeZero.pos d; omega
            rw [← hconj, hnone]
            calc
              a⁻¹ * (f k).1
                  = a⁻¹ * (f k).1 * ((a ^ d)⁻¹ * (a * a ^ ((d - 1 : ℕ) : ℤ))) := by
                      rw [ha1, inv_mul_cancel, mul_one]
              _ = a⁻¹ * ((f k).1 * (a ^ d)⁻¹) * a * a ^ ((d - 1 : ℕ) : ℤ) := by group
          exact ⟨he, hg⟩
      | true =>
        have hact_eq : act (FreeGroup.of true)⁻¹ (k, r) =
            ((FreeGroup.of (some ⟨0, NeZero.pos d⟩))⁻¹ * k, r) := by
          rw [map_inv, hact_x]
          change (cyclicPermL d (FreeGroup.of (some ⟨0, NeZero.pos d⟩))).symm (k, r) = _
          simp [cyclicPermL]
        rw [hact_eq]
        have he : eps (x⁻¹ * ((f k).1 * a ^ (r.val : ℤ))) =
            Multiplicative.ofAdd (r.val : ZMod d) := by
          rw [map_mul, map_mul, map_inv, heps_x, inv_one, MonoidHom.mem_ker.mp (f k).2,
              one_mul, one_mul, map_zpow, heps_a]
          change Multiplicative.ofAdd ((r.val : ℤ) • (1 : ZMod d)) = _
          simp
        have hg : x⁻¹ * ((f k).1 * a ^ (r.val : ℤ)) =
            (f ((FreeGroup.of (some ⟨0, NeZero.pos d⟩))⁻¹ * k)).1 * a ^ (r.val : ℤ) := by
          have hf0 : (f (FreeGroup.of (some ⟨0, NeZero.pos d⟩))).1 = x := by simp [f]
          rw [map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, hf0, mul_assoc]
        exact ⟨he, hg⟩
    | mul u1 u2 ihu1 ihu2 =>
      intro q
      have h2 := ihu2 q
      have h1 := ihu1 (act u2 q)
      have hact_u : act (u1 * u2) q = act u1 (act u2 q) := by rw [map_mul]; rfl
      rw [hact_u, mul_assoc, h2.2]
      exact h1
  have hf_surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have hc := hstep g (1, ⟨0, NeZero.pos d⟩)
    simp only [map_one, OneMemClass.coe_one, Nat.cast_zero, zpow_zero, mul_one] at hc
    set p := act g (1, ⟨0, NeZero.pos d⟩)
    have hp0 : (p.2.val : ZMod d) = 0 := by
      have h1 : eps g = 1 := MonoidHom.mem_ker.mp hg
      rw [h1] at hc
      exact Multiplicative.ofAdd.injective hc.1.symm
    have hr0 : p.2.val = 0 := by
      have hdvd : d ∣ p.2.val := (ZMod.natCast_eq_zero_iff p.2.val d).mp hp0
      exact Nat.eq_zero_of_dvd_of_lt hdvd p.2.isLt
    refine ⟨p.1, Subtype.ext ?_⟩
    have h2 := hc.2
    rw [hr0, Nat.cast_zero, zpow_zero, mul_one] at h2
    exact h2.symm
  let e : FreeGroup (Option (Fin d)) ≃* eps.ker := MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  let q_free : FreeGroup (Option (Fin d)) →* FreeGroup (Fin d) :=
    FreeGroup.lift fun
      | none => 1
      | some j => FreeGroup.of j
  let q : eps.ker →* FreeGroup (Fin d) := q_free.comp e.symm.toMonoidHom
  refine ⟨e, q, by simp [e, f, a], fun j => by simp [e, f, a, x], ?_, ?_, ?_⟩
  · intro w
    have hq_free_surj : Function.Surjective q_free := by
      let s : FreeGroup (Fin d) →* FreeGroup (Option (Fin d)) :=
        FreeGroup.lift (fun j => FreeGroup.of (some j))
      intro y
      refine ⟨s y, ?_⟩
      have hcomp : q_free.comp s = MonoidHom.id (FreeGroup (Fin d)) := by
        apply FreeGroup.ext_hom
        intro j
        simp [q_free, s]
      exact congrArg (fun φ => φ y) hcomp
    obtain ⟨u, hu⟩ := hq_free_surj w
    exact ⟨e u, by simp [q, hu]⟩
  · have hq_free_ker : q_free.ker = Subgroup.normalClosure {FreeGroup.of none} := by
      let s : FreeGroup (Fin d) →* FreeGroup (Option (Fin d)) :=
        FreeGroup.lift (fun j => FreeGroup.of (some j))
      have hker := freeGroup_ker_eq_normalClosure (fun o : Option (Fin d) => o = none)
        (fun o => match o with | none => (1 : FreeGroup (Fin d)) | some j => FreeGroup.of j)
        s
        (by intro o ho; subst ho; rfl)
        (by intro o ho; cases o with | none => exact absurd rfl ho | some j => simp [s])
      have hset : {w : FreeGroup (Option (Fin d)) |
          ∃ o : Option (Fin d), o = none ∧ w = FreeGroup.of o} = {FreeGroup.of none} := by
        ext w; simp
      rw [hset] at hker
      exact hker
    have hmap_norm : (Subgroup.map e.toMonoidHom
        (Subgroup.normalClosure {FreeGroup.of none})).Normal :=
      Subgroup.Normal.map (inferInstance : (Subgroup.normalClosure {FreeGroup.of none}).Normal)
        e.toMonoidHom e.surjective
    have hmap : Subgroup.map e.toMonoidHom (Subgroup.normalClosure {FreeGroup.of none}) =
        Subgroup.normalClosure {e (FreeGroup.of none)} := by
      apply le_antisymm
      · rw [Subgroup.map_le_iff_le_comap]
        apply Subgroup.normalClosure_le_normal
        rintro _ rfl
        exact Subgroup.subset_normalClosure rfl
      · apply Subgroup.normalClosure_le_normal
        rintro _ rfl
        exact Subgroup.mem_map_of_mem e.toMonoidHom (Subgroup.subset_normalClosure rfl)
    ext u
    simp only [q, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hmem : q_free (e.symm u) = 1 ↔ e.symm u ∈ Subgroup.normalClosure {FreeGroup.of none} := by
      rw [← hq_free_ker, MonoidHom.mem_ker]
    rw [hmem, ← hmap]
    constructor
    · intro hu
      exact ⟨e.symm u, hu, by simp⟩
    · rintro ⟨v, hv, hvu⟩
      have : v = e.symm u := by
        apply e.injective
        simpa using hvu
      rwa [← this]
  · intro h s
    let g : FreeGroup Bool := a ^ (h : ℤ) * (a ^ (s : ℤ) * x * a ^ (-(s : ℤ))) * a ^ (-(h : ℤ))
    have hg_eq : g = a ^ ((h + s : ℕ) : ℤ) * x * a ^ (-((h + s : ℕ) : ℤ)) := by
      dsimp [g]
      rw [zpow_add, neg_add, zpow_add]
      group
    have hg : g ∈ eps.ker := by
      rw [hg_eq]
      exact hconj_ker ((h + s : ℕ) : ℤ)
    refine ⟨hg, ?_⟩
    set q0 : ℕ := (h + s) / d
    set r0 : Fin d := ⟨(h + s) % d, Nat.mod_lt _ (NeZero.pos d)⟩
    have hdiv : h + s = d * q0 + r0.val := (Nat.div_add_mod (h + s) d).symm
    let w : FreeGroup (Option (Fin d)) :=
      (FreeGroup.of none) ^ (q0 : ℤ) * FreeGroup.of (some r0) * (FreeGroup.of none) ^ (-(q0 : ℤ))
    have hew : e w = ⟨g, hg⟩ := by
      apply Subtype.ext
      change (f w).1 = g
      rw [hg_eq]
      simp only [w, f, map_mul, map_zpow, FreeGroup.lift_apply_of, Subgroup.coe_mul,
        Subgroup.coe_zpow]
      have hpow1 : (a ^ d) ^ (q0 : ℤ) * a ^ (r0.val : ℤ) = a ^ ((h + s : ℕ) : ℤ) := by
        rw [← zpow_natCast a d, ← zpow_mul, ← zpow_add]
        congr 1
        have : ((h + s : ℕ) : ℤ) = (d : ℤ) * (q0 : ℤ) + (r0.val : ℤ) := by exact_mod_cast hdiv
        linarith
      have hpow2 : a ^ (-(r0.val : ℤ)) * (a ^ d) ^ (-(q0 : ℤ)) = a ^ (-((h + s : ℕ) : ℤ)) := by
        rw [← zpow_natCast a d, ← zpow_mul, ← zpow_add]
        congr 1
        have : ((h + s : ℕ) : ℤ) = (d : ℤ) * (q0 : ℤ) + (r0.val : ℤ) := by exact_mod_cast hdiv
        linarith
      calc
        (a ^ d) ^ (q0 : ℤ) * (a ^ (r0.val : ℤ) * x * a ^ (-(r0.val : ℤ))) * (a ^ d) ^ (-(q0 : ℤ))
            = ((a ^ d) ^ (q0 : ℤ) * a ^ (r0.val : ℤ)) * x *
                (a ^ (-(r0.val : ℤ)) * (a ^ d) ^ (-(q0 : ℤ))) := by group
        _ = a ^ ((h + s : ℕ) : ℤ) * x * a ^ (-((h + s : ℕ) : ℤ)) := by rw [hpow1, hpow2]
    rw [← hew]
    simp [q, w, q_free]

/-! ### Lemmas 4.4 and 5.1: Sidon Sheet Projection, Alexander-One Kernel, & Split Unlink -/

/-- Section 4.4 (Sidon sheet projection `F(x[0], ..., x[d-1]) → F_I` recovers the exact chamber
marking in `ℬ_0` and isolates at most one component in every `ℬ_h`, `h ≠ 0`). -/
theorem lem_4_4_sidon_sheet_projection_recovery_proved :
    ∀ (r : ℕ),
      let d := sidonModulus r
      ∃ π : FreeGroup (Fin d) →* FreeGroup (Fin r),
        (∀ i : Fin r,
          π (FreeGroup.of ⟨sidonShift i.val % d, Nat.mod_lt _ (Nat.two_pow_pos (r + 1))⟩) =
            FreeGroup.of i) ∧
        (∀ u : Fin d, (∀ i : Fin r, (u.val : ZMod d) ≠ (sidonShift i.val : ZMod d)) →
          π (FreeGroup.of u) = 1) ∧
        (∀ (h : ZMod d), h ≠ 0 →
          Set.Subsingleton {p : Fin r × Fin r |
            h + (sidonShift p.2.val : ZMod d) = (sidonShift p.1.val : ZMod d)}) := by
  intro r
  classical
  let d := sidonModulus r
  have hinj_shift : ∀ i1 i2 : Fin r,
      (sidonShift i1.val : ZMod d) = (sidonShift i2.val : ZMod d) → i1 = i2 := by
    intro i1 i2 heq
    have h0 : (((sidonShift i1.val : ℤ) - (sidonShift i2.val : ℤ) : ℤ) : ZMod d) = 0 := by
      push_cast; rw [heq, sub_self]
    exact (thm_4_1_sidon_differences_distinct_mod_d_proved.2.2.2.1 r i2 i1).mp h0
  let π : FreeGroup (Fin d) →* FreeGroup (Fin r) :=
    FreeGroup.lift fun u =>
      if h : ∃ i : Fin r, (u.val : ZMod d) = (sidonShift i.val : ZMod d) then
        FreeGroup.of (Classical.choose h)
      else
        1
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i
    let u : Fin d := ⟨sidonShift i.val % d, Nat.mod_lt _ (Nat.two_pow_pos (r + 1))⟩
    have hu : (u.val : ZMod d) = (sidonShift i.val : ZMod d) := by
      simp [u, ZMod.natCast_mod]
    have hex : ∃ j : Fin r, (u.val : ZMod d) = (sidonShift j.val : ZMod d) := ⟨i, hu⟩
    change π (FreeGroup.of u) = FreeGroup.of i
    simp only [π, FreeGroup.lift_apply_of, hex, dite_true]
    have hch : Classical.choose hex = i := hinj_shift _ _ ((Classical.choose_spec hex).symm.trans hu)
    rw [hch]
  · intro u hu
    have hnot : ¬ ∃ i : Fin r, (u.val : ZMod d) = (sidonShift i.val : ZMod d) := by
      rintro ⟨i, hi⟩
      exact hu i hi
    simp only [π, FreeGroup.lift_apply_of, hnot, dite_false]
  · intro h hh p1 hp1 p2 hp2
    have hsub := thm_4_1_sidon_differences_distinct_mod_d_proved.2.2.2.2 r h hh
    have hp1' : (((sidonShift p1.1.val : ℤ) - (sidonShift p1.2.val : ℤ) : ℤ) : ZMod d) = h := by
      push_cast
      have : h + (sidonShift p1.2.val : ZMod d) = (sidonShift p1.1.val : ZMod d) := hp1
      rw [← this]
      ring
    have hp2' : (((sidonShift p2.1.val : ℤ) - (sidonShift p2.2.val : ℤ) : ℤ) : ZMod d) = h := by
      push_cast
      have : h + (sidonShift p2.2.val : ZMod d) = (sidonShift p2.1.val : ZMod d) := hp2
      rw [← this]
      ring
    exact hsub hp1' hp2'

/-- Section 4.4 (every component of a good boundary link has Alexander polynomial one, i.e.,
perfect commutator kernel): killing `r - 1` other meridians preserves perfection of the kernel. -/
theorem lem_4_4_component_alexander_one_perfect_kernel_proved :
    ∀ (G : Type) [Group G] (r : ℕ) (i : Fin r)
      (φ : G →* FreeGroup (Fin r))
      (N_other : Subgroup G) [N_other.Normal],
      Function.Surjective φ →
      ⁅φ.ker, φ.ker⁆ = φ.ker →
      Subgroup.map φ N_other = Subgroup.normalClosure {w | ∃ j : Fin r, j ≠ i ∧ w = FreeGroup.of j} →
      ∃ φi : (G ⧸ N_other) →* Multiplicative ℤ,
        Function.Surjective φi ∧ ⁅φi.ker, φi.ker⁆ = φi.ker := by
  intro G _ r i φ N_other _ hsurj hperf hmapN
  let pi : FreeGroup (Fin r) →* Multiplicative ℤ :=
    FreeGroup.lift (fun j => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1)
  let s : Multiplicative ℤ →* FreeGroup (Fin r) :=
    { toFun := fun z => (FreeGroup.of i) ^ (Multiplicative.toAdd z)
      map_one' := by simp
      map_mul' := fun z1 z2 => by
        change (FreeGroup.of i) ^ (Multiplicative.toAdd z1 + Multiplicative.toAdd z2) = _
        rw [zpow_add] }
  have hpi_ker : pi.ker = Subgroup.normalClosure {w | ∃ j : Fin r, j ≠ i ∧ w = FreeGroup.of j} := by
    exact freeGroup_ker_eq_normalClosure (fun j : Fin r => j ≠ i)
      (fun j => if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) s
      (by intro j hj; simp [hj])
      (by
        intro j hj
        have hji : j = i := not_not.mp hj
        subst hji
        simp [s])
  have hpi_surj : Function.Surjective pi := by
    intro z
    refine ⟨s z, ?_⟩
    simp only [s, MonoidHom.coe_mk, OneHom.coe_mk, map_zpow, pi, FreeGroup.lift_apply_of, ite_true]
    change Multiplicative.ofAdd ((Multiplicative.toAdd z) • (1 : ℤ)) = z
    simp
  have hN_le : N_other ≤ (pi.comp φ).ker := by
    intro n hn
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hpi_ker, ← hmapN]
    exact Subgroup.mem_map_of_mem φ hn
  let φi : (G ⧸ N_other) →* Multiplicative ℤ := QuotientGroup.lift N_other (pi.comp φ) hN_le
  refine ⟨φi, ?_, ?_⟩
  · intro z
    obtain ⟨w, hw⟩ := hpi_surj z
    obtain ⟨g, hg⟩ := hsurj w
    refine ⟨QuotientGroup.mk g, ?_⟩
    simp [φi, hg, hw]
  · have hker_eq : φi.ker = Subgroup.map (QuotientGroup.mk' N_other) φ.ker := by
      apply le_antisymm
      · intro qx hqx
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qx
        have hpx : φ x ∈ pi.ker := by
          rw [MonoidHom.mem_ker]
          simpa [φi] using MonoidHom.mem_ker.mp hqx
        rw [hpi_ker, ← hmapN] at hpx
        obtain ⟨n, hn, hfn⟩ := Subgroup.mem_map.mp hpx
        refine ⟨x * n⁻¹, ?_, ?_⟩
        · show x * n⁻¹ ∈ φ.ker
          rw [MonoidHom.mem_ker, map_mul, map_inv, hfn, mul_inv_cancel]
        · simp only [QuotientGroup.mk'_apply, QuotientGroup.eq, mul_inv_rev, inv_inv]
          have hmem : n * x⁻¹ * x = n := by group
          rw [hmem]
          exact hn
      · rintro _ ⟨x, hx, rfl⟩
        rw [MonoidHom.mem_ker]
        simp [φi, MonoidHom.mem_ker.mp hx]
    rw [hker_eq, ← Subgroup.map_commutator, hperf]

/-- Section 4.4 (extending a marking across a Freedman `Δ = 1` cap via meridional abelianization):
any homomorphism `ψ : G_K →* F` vanishing on `commutator G_K` factors uniquely through
`G_K ⧸ commutator G_K`. -/
theorem lem_4_4_perfect_commutator_factors_through_abelianization_proved :
    ∀ (G_K F : Type) [Group G_K] [Group F] (ψ : G_K →* F),
      commutator G_K ≤ ψ.ker →
      ∃! ψ_ab : (G_K ⧸ commutator G_K) →* F,
        ψ_ab.comp (QuotientGroup.mk' (commutator G_K)) = ψ := by
  intro G_K F _ _ ψ hle
  refine ⟨QuotientGroup.lift (commutator G_K) ψ hle, ?_, ?_⟩
  · ext g
    rfl
  · intro f hf
    ext g
    have h1 := congrArg (fun φ => φ g) hf
    simpa using h1

/-- Section 5.1 Step 3 (split unlink projection `F_n → F_2` for all `n ≥ 2`):
for every `n ≥ 2`, the projection keeping generators `0, 1` and killing `j ≥ 2` is a split
surjection whose kernel is the normal closure of `{of j | 2 ≤ j.val}`. -/
theorem lem_5_1_split_unlink_projection_proved :
    ∀ (n : ℕ), 2 ≤ n →
      ∃ (π : FreeGroup (Fin n) →* FreeGroup (Fin 2))
        (ι : FreeGroup (Fin 2) →* FreeGroup (Fin n)),
        π.comp ι = MonoidHom.id (FreeGroup (Fin 2)) ∧
        Function.Surjective π ∧
        π.ker = Subgroup.normalClosure {w | ∃ j : Fin n, 2 ≤ j.val ∧ w = FreeGroup.of j} := by
  intro n hn
  let f : Fin n → FreeGroup (Fin 2) := fun j =>
    if h : j.val < 2 then FreeGroup.of ⟨j.val, h⟩ else 1
  let π : FreeGroup (Fin n) →* FreeGroup (Fin 2) := FreeGroup.lift f
  let ι : FreeGroup (Fin 2) →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun i => FreeGroup.of ⟨i.val, by omega⟩)
  have hcomp : π.comp ι = MonoidHom.id (FreeGroup (Fin 2)) := by
    apply FreeGroup.ext_hom
    intro i
    change π (ι (FreeGroup.of i)) = FreeGroup.of i
    simp only [ι, FreeGroup.lift_apply_of, π, f, i.isLt, dite_true, Fin.eta]
  refine ⟨π, ι, hcomp, ?_, ?_⟩
  · intro y
    exact ⟨ι y, congrArg (fun φ => φ y) hcomp⟩
  · exact freeGroup_ker_eq_normalClosure (fun j : Fin n => 2 ≤ j.val) f ι
      (by
        intro j hj
        have hnot : ¬ (j.val < 2) := by omega
        simp only [f, hnot, dite_false])
      (by
        intro j hj
        have hlt : j.val < 2 := by omega
        simp only [f, hlt, dite_true, ι, FreeGroup.lift_apply_of, Fin.eta])

end SurgeryFalse4D
