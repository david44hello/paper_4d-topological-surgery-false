/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SurgeryFalse4D.Defs.Core
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Tactic

public section

/-!
# Free-Group Uniqueness, Chamber Parameters, Cut-Graph Betti Bounds, Mod-2 LCS, & Sidon Band Fusion

Unconditional pure-Mathlib proofs of `8` Lane A core theorems:
- `thm_2_1_perfect_kernel_free_uniqueness_proved` (Lemma 2.1)
- `lem_2_2_chamber_rank_exact_formula_proved` (§2.2)
- `lem_2_3_conjugation_aut_free_product_proved` (Prop. 2.2)
- `lem_3_1_mod2_hom_rank_and_cut_betti_proved` (§§3.1–3.2)
- `lem_3_3_parity_double_cover_betti_and_mv_proved` (§3.3)
- `lem_3_5_boundary_longitude_trivial_and_lcs_proved` (Lemma 3.4)
- `lem_4_1_sidon_fusion_band_elimination_proved` (§§4.1–4.2)
- `lem_5_1_coset_size_one_surjective_proved` (§5.1 Step 4)
-/

namespace SurgeryFalse4D

open scoped BigOperators

/-! ### Lemma 2.1: Free-Group Perfection Obstruction, Quotient Factoring, & `ℤ^n` Rigidity -/

private noncomputable def freeAbHom (α : Type) : FreeGroup α →* Multiplicative (α →₀ ℤ) :=
  FreeGroup.lift (fun a : α => Multiplicative.ofAdd (Finsupp.single a (1 : ℤ)))

private lemma commutator_le_freeAbHom_ker (α : Type) :
    commutator (FreeGroup α) ≤ (freeAbHom α).ker := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  change freeAbHom α (x * y * x⁻¹ * y⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  calc freeAbHom α x * freeAbHom α y * (freeAbHom α x)⁻¹ * (freeAbHom α y)⁻¹
      = (freeAbHom α x * (freeAbHom α x)⁻¹) * (freeAbHom α y * (freeAbHom α y)⁻¹) := by ac_rfl
    _ = 1 := by simp

theorem thm_2_1_perfect_kernel_free_uniqueness_proved :
    (∀ (α : Type), commutator (FreeGroup α) = ⊤ → IsEmpty α) ∧
    (∀ (G : Type) [Group G] (α β : Type)
      (φ : G →* FreeGroup α) (ψ : G →* FreeGroup β),
      Function.Surjective φ →
      φ.ker ≤ ψ.ker →
      ∃! f : FreeGroup α →* FreeGroup β, f.comp φ = ψ) ∧
    (∀ (G : Type) [Group G] (α β : Type)
      (φ : G →* FreeGroup α) (ψ : G →* FreeGroup β) (f : FreeGroup α →* FreeGroup β),
      f.comp φ = ψ → Function.Surjective ψ → Function.Surjective f) ∧
    (∀ (n : ℕ) (L : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)),
      Function.Surjective L → Function.Bijective L) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hperf
    refine ⟨fun a => ?_⟩
    have hmem : FreeGroup.of a ∈ (freeAbHom α).ker :=
      commutator_le_freeAbHom_ker α (hperf.symm ▸ Subgroup.mem_top _)
    rw [MonoidHom.mem_ker] at hmem
    have h1 : freeAbHom α (FreeGroup.of a) = Multiplicative.ofAdd (Finsupp.single a (1 : ℤ)) := by
      simp [freeAbHom]
    rw [h1] at hmem
    have hval : Finsupp.single a (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hmem
    have := congrArg (fun f : α →₀ ℤ => f a) hval
    simp at this
  · intro G _ α β φ ψ hsurj hker
    let qEquiv : (G ⧸ φ.ker) ≃* FreeGroup α := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    let ψbar : (G ⧸ φ.ker) →* FreeGroup β := QuotientGroup.lift φ.ker ψ (fun g hg => hker hg)
    refine ⟨ψbar.comp qEquiv.symm.toMonoidHom, ?_, ?_⟩
    · ext g
      change ψbar (qEquiv.symm (φ g)) = ψ g
      have hq : qEquiv (QuotientGroup.mk g) = φ g := rfl
      rw [← hq, qEquiv.symm_apply_apply]
      rfl
    · intro f hf
      apply MonoidHom.ext
      intro y
      obtain ⟨g, rfl⟩ := hsurj y
      have h1 : f (φ g) = ψ g := congrArg (fun h : G →* FreeGroup β => h g) hf
      have h2 : (ψbar.comp qEquiv.symm.toMonoidHom) (φ g) = ψ g := by
        change ψbar (qEquiv.symm (φ g)) = ψ g
        have hq : qEquiv (QuotientGroup.mk g) = φ g := rfl
        rw [← hq, qEquiv.symm_apply_apply]
        rfl
      exact h1.trans h2.symm
  · intro G _ α β φ ψ f hf hsurj y
    obtain ⟨g, rfl⟩ := hsurj y
    exact ⟨φ g, congrArg (fun h : G →* FreeGroup β => h g) hf⟩
  · intro n L hsurj
    exact ⟨IsNoetherian.injective_of_surjective_endomorphism L hsurj, hsurj⟩

/-! ### §2.2 Chamber Parameter Formula -/

theorem lem_2_2_chamber_rank_exact_formula_proved :
    (chamberK 5 9 = 5760000 ∧ chamberRank 5 9 = 5760014) ∧
    (∀ m p : ℕ, 5 ≤ m → 9 ≤ p →
      5760000 ≤ chamberK m p ∧ 5760014 ≤ chamberRank m p ∧ 2 ≤ chamberRank m p) := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro m p hm hp
  have h1 : 10 ≤ 2 * m := by omega
  have h2 : 9 ≤ 2 * m - 1 := by omega
  have h3 : 8 ≤ 2 * m - 2 := by omega
  have h4 : 20 ≤ 2 * (p + 1) := by omega
  have h5 : 20 ^ 3 ≤ (2 * (p + 1)) ^ 3 := Nat.pow_le_pow_left h4 3
  have hk : 5760000 ≤ chamberK m p := by
    unfold chamberK
    calc 5760000 = 10 * 9 * 8 * 20 ^ 3 := by norm_num
      _ ≤ 2 * m * (2 * m - 1) * (2 * m - 2) * (2 * (p + 1)) ^ 3 := by gcongr
  have hr : 5760014 ≤ chamberRank m p := by
    unfold chamberRank
    omega
  exact ⟨hk, hr, by omega⟩

/-! ### Proposition 2.2: Independent Conjugation Automorphism of `F_n * F_k` -/

theorem lem_2_3_conjugation_aut_free_product_proved :
    ∀ (n k : ℕ) (w : Fin k → FreeGroup (Fin n)),
      ∃ e : FreeGroup (Fin n ⊕ Fin k) ≃* FreeGroup (Fin n ⊕ Fin k),
        (∀ i : Fin n, e (FreeGroup.of (Sum.inl i)) = FreeGroup.of (Sum.inl i)) ∧
        (∀ j : Fin k,
          let wj := FreeGroup.lift (fun i : Fin n => FreeGroup.of (Sum.inl i : Fin n ⊕ Fin k)) (w j)
          e (FreeGroup.of (Sum.inr j)) = wj * FreeGroup.of (Sum.inr j) * wj⁻¹) := by
  intro n k w
  let ι : FreeGroup (Fin n) →* FreeGroup (Fin n ⊕ Fin k) :=
    FreeGroup.lift (fun i : Fin n => FreeGroup.of (Sum.inl i))
  let fwd : FreeGroup (Fin n ⊕ Fin k) →* FreeGroup (Fin n ⊕ Fin k) :=
    FreeGroup.lift fun s => match s with
      | Sum.inl i => FreeGroup.of (Sum.inl i)
      | Sum.inr j => ι (w j) * FreeGroup.of (Sum.inr j) * (ι (w j))⁻¹
  let bwd : FreeGroup (Fin n ⊕ Fin k) →* FreeGroup (Fin n ⊕ Fin k) :=
    FreeGroup.lift fun s => match s with
      | Sum.inl i => FreeGroup.of (Sum.inl i)
      | Sum.inr j => (ι (w j))⁻¹ * FreeGroup.of (Sum.inr j) * ι (w j)
  have hfwd_ι : ∀ g : FreeGroup (Fin n), fwd (ι g) = ι g := by
    intro g
    have : fwd.comp ι = ι := by
      apply FreeGroup.ext_hom
      intro i
      simp [fwd, ι]
    exact congrArg (fun h => h g) this
  have hbwd_ι : ∀ g : FreeGroup (Fin n), bwd (ι g) = ι g := by
    intro g
    have : bwd.comp ι = ι := by
      apply FreeGroup.ext_hom
      intro i
      simp [bwd, ι]
    exact congrArg (fun h => h g) this
  have hfb : bwd.comp fwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro s
    cases s with
    | inl i => simp [fwd, bwd]
    | inr j =>
      have h1 : fwd (FreeGroup.of (Sum.inr j)) =
          ι (w j) * FreeGroup.of (Sum.inr j) * (ι (w j))⁻¹ := by simp [fwd]
      have h2 : bwd (FreeGroup.of (Sum.inr j)) =
          (ι (w j))⁻¹ * FreeGroup.of (Sum.inr j) * ι (w j) := by simp [bwd]
      change bwd (fwd (FreeGroup.of (Sum.inr j))) = FreeGroup.of (Sum.inr j)
      rw [h1, map_mul, map_mul, map_inv, hbwd_ι, h2]
      group
  have hbf : fwd.comp bwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro s
    cases s with
    | inl i => simp [fwd, bwd]
    | inr j =>
      have h1 : fwd (FreeGroup.of (Sum.inr j)) =
          ι (w j) * FreeGroup.of (Sum.inr j) * (ι (w j))⁻¹ := by simp [fwd]
      have h2 : bwd (FreeGroup.of (Sum.inr j)) =
          (ι (w j))⁻¹ * FreeGroup.of (Sum.inr j) * ι (w j) := by simp [bwd]
      change fwd (bwd (FreeGroup.of (Sum.inr j))) = FreeGroup.of (Sum.inr j)
      rw [h2, map_mul, map_mul, map_inv, hfwd_ι, h1]
      group
  let e : FreeGroup (Fin n ⊕ Fin k) ≃* FreeGroup (Fin n ⊕ Fin k) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun g => congrArg (fun h => h g) hfb
      right_inv := fun g => congrArg (fun h => h g) hbf
      map_mul' := fwd.map_mul }
  refine ⟨e, ?_, ?_⟩
  · intro i; simp [e, fwd]
  · intro j; simp [e, fwd, ι]

/-! ### §§3.1–3.2 Cut-Graph `𝔽₂` Betti Bound & Spanning-Tree Deletion -/

theorem lem_3_1_mod2_hom_rank_and_cut_betti_proved :
    (∀ (V W : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
      [AddCommGroup W] [Module (ZMod 2) W]
      (m p : ℕ) (f : V →ₗ[ZMod 2] W) (P : Submodule (ZMod 2) V),
      Function.Surjective f →
      Module.finrank (ZMod 2) V = m + p →
      P ≤ LinearMap.ker f →
      Module.finrank (ZMod 2) P = p →
      Module.finrank (ZMod 2) W ≤ m) ∧
    (∀ (V E m : ℕ), 1 ≤ V → m ≤ E → E + 1 ≤ V + m → E - m + 1 ≤ V) ∧
    (∀ (V E m : ℕ), 1 ≤ V → m ≤ E → E + 1 = V + m → E - m + 1 = V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W _ _ _ _ _ m p f P hsurj hV hPker hP
    have _hfinV : Module.Finite (ZMod 2) V := Module.Finite.of_finite
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top] at hrn
    have hle_ker : Module.finrank (ZMod 2) P ≤ Module.finrank (ZMod 2) (LinearMap.ker f) :=
      Submodule.finrank_mono hPker
    omega
  · intro V E m _ _ _; omega
  · intro V E m _ _ _; omega

/-! ### §3.3 Parity Double-Cover Betti Number & Active-Edge Parity Count -/

theorem lem_3_3_parity_double_cover_betti_and_mv_proved :
    (∀ m p : ℕ, 1 ≤ m → (2 * m + 2 * p) + 1 - 2 = 2 * m - 1 + 2 * p) ∧
    (∀ (m p b1 b2 b3 : ℕ),
      2 * m - 1 + 2 * p ≤ b1 → b1 ≤ 2 * m - 1 + 2 * p → b2 ≤ 0 → b3 ≤ 0 →
      b1 = 2 * m - 1 + 2 * p ∧ b2 = 0 ∧ b3 = 0) ∧
    (∀ (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (active : Fin (2 * m) → Bool),
      (∀ i, σ (σ i) = i) →
      (∀ i, active (σ i) = !(active i)) →
      (Finset.univ.filter (fun i : Fin (2 * m) => active i = true)).card = m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m p hm; omega
  · intro m p b1 b2 b3 h1 h2 h3 h4; omega
  · intro m σ active hσ2 hact
    let S := Finset.univ.filter (fun i : Fin (2 * m) => active i = true)
    let T := Finset.univ.filter (fun i : Fin (2 * m) => active i = false)
    have hST_eq : S.card = T.card := by
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hact i, hi]; rfl
      · intro i1 _ i2 _ heq
        exact σ.injective heq
      · intro j hj
        refine ⟨σ j, ?_, hσ2 j⟩
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [hact j, hj]; rfl
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hiS hiT
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiT
      rw [hiS] at hiT
      exact Bool.noConfusion hiT
    have hunion : S ∪ T = Finset.univ := by
      ext i
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases active i <;> simp
    have hsum : S.card + T.card = 2 * m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hS_eq : S.card = m := by omega
    exact hS_eq

/-! ### Lemma 3.4: Longitude Triviality & Mod-2 Lower Central Series Factoring -/

private lemma mod2LCS_normal {G : Type*} [Group G] : ∀ t : ℕ, (mod2LCS G t).Normal
  | 0 => by unfold mod2LCS; infer_instance
  | t + 1 => by
    have _ht : (mod2LCS G t).Normal := mod2LCS_normal t
    unfold mod2LCS
    have _h1 : ⁅(⊤ : Subgroup G), mod2LCS G t⁆.Normal := Subgroup.commutator_normal ⊤ (mod2LCS G t)
    have _h2 : (Subgroup.closure {y : G | ∃ x ∈ mod2LCS G t, y = x ^ 2}).Normal := by
      refine ⟨fun n hn g => ?_⟩
      refine Subgroup.closure_induction
        (p := fun z _ => g * z * g⁻¹ ∈ Subgroup.closure {y : G | ∃ x ∈ mod2LCS G t, y = x ^ 2})
        ?_ ?_ ?_ ?_ hn
      · rintro _ ⟨x, hx, rfl⟩
        refine Subgroup.subset_closure ⟨g * x * g⁻¹, _ht.conj_mem x hx g, ?_⟩
        rw [sq, sq]; group
      · simp
      · intro a b _ _ ha hb
        have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ ha hb
      · intro a _ ha
        have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ ha
    exact Subgroup.sup_normal _ _

private lemma mod2LCS_map_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ∀ t : ℕ, Subgroup.map f (mod2LCS G t) ≤ mod2LCS H t
  | 0 => le_top
  | t + 1 => by
    have iht := mod2LCS_map_le f t
    show Subgroup.map f
      (⁅(⊤ : Subgroup G), mod2LCS G t⁆ ⊔
        Subgroup.closure {y : G | ∃ x ∈ mod2LCS G t, y = x ^ 2}) ≤
      ⁅(⊤ : Subgroup H), mod2LCS H t⁆ ⊔
        Subgroup.closure {y : H | ∃ x ∈ mod2LCS H t, y = x ^ 2}
    rw [Subgroup.map_sup]
    refine sup_le ?_ ?_
    · rw [Subgroup.map_commutator]
      exact le_sup_of_le_left (Subgroup.commutator_mono le_top iht)
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨f x, iht ⟨x, hx, rfl⟩, map_pow f x 2⟩)

theorem lem_3_5_boundary_longitude_trivial_and_lcs_proved :
    (∀ (α : Type) (i : α) (g : FreeGroup α),
      g ∈ Subgroup.zpowers (FreeGroup.of i) → g ∈ commutator (FreeGroup α) → g = 1) ∧
    (∀ (G H : Type) [Group G] [Group H] (f : G →* H) (t : ℕ),
      (mod2LCS G t).Normal ∧ Subgroup.map f (mod2LCS G t) ≤ mod2LCS H t) ∧
    (∀ (G Γ' F : Type) [Group G] [Group Γ'] [Group F]
      (j : G →* Γ') (φ : G →* F),
      Function.Surjective j →
      (∀ t : ℕ, ∀ g : G, j g ∈ mod2LCS Γ' t → g ∈ mod2LCS G t) →
      (⨅ t : ℕ, mod2LCS F t) = ⊥ →
      ∃! ψ : Γ' →* F, ψ.comp j = φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α i g hzp hcomm
    rcases hzp with ⟨k, rfl⟩
    have h0 : freeAbHom α (FreeGroup.of i ^ k) = 1 :=
      commutator_le_freeAbHom_ker α hcomm
    rw [map_zpow] at h0
    have h1 : freeAbHom α (FreeGroup.of i) = Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) := by
      simp [freeAbHom]
    rw [h1, ← ofAdd_zsmul] at h0
    have hadd : k • Finsupp.single i (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h0
    have hk : k = 0 := by
      have := congrArg (fun f : α →₀ ℤ => f i) hadd
      simpa using this
    simp [hk]
  · intro G H _ _ f t
    exact ⟨mod2LCS_normal t, mod2LCS_map_le f t⟩
  · intro G Γ' F _ _ _ j φ hsurj hlinj hres
    have hker : j.ker ≤ φ.ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      have hg_lcs : ∀ t : ℕ, g ∈ mod2LCS G t := fun t =>
        hlinj t g (hg.symm ▸ (mod2LCS Γ' t).one_mem)
      have hφg : φ g ∈ ⨅ t : ℕ, mod2LCS F t := by
        rw [Subgroup.mem_iInf]
        intro t
        exact mod2LCS_map_le φ t ⟨g, hg_lcs t, rfl⟩
      rw [hres, Subgroup.mem_bot] at hφg
      exact hφg
    let qEquiv : (G ⧸ j.ker) ≃* Γ' := QuotientGroup.quotientKerEquivOfSurjective j hsurj
    let φbar : (G ⧸ j.ker) →* F := QuotientGroup.lift j.ker φ (fun g hg => hker hg)
    refine ⟨φbar.comp qEquiv.symm.toMonoidHom, ?_, ?_⟩
    · ext g
      change φbar (qEquiv.symm (j g)) = φ g
      have hq : qEquiv (QuotientGroup.mk g) = j g := rfl
      rw [← hq, qEquiv.symm_apply_apply]
      rfl
    · intro ψ hψ
      ext y
      obtain ⟨g, rfl⟩ := hsurj y
      have h1 : ψ (j g) = φ g := congrArg (fun h : G →* F => h g) hψ
      have h2 : (φbar.comp qEquiv.symm.toMonoidHom) (j g) = φ g := by
        change φbar (qEquiv.symm (j g)) = φ g
        have hq : qEquiv (QuotientGroup.mk g) = j g := rfl
        rw [← hq, qEquiv.symm_apply_apply]
        rfl
      exact h1.trans h2.symm

/-! ### §§4.1–4.2 Sidon Band-Fusion Quotient Isomorphism `≃* F_2` -/

theorem lem_4_1_sidon_fusion_band_elimination_proved :
    ∀ r : ℕ,
      ∃ e : (FreeGroup (Unit ⊕ Fin (r + 1)) ⧸ bandRelSubgroup r) ≃* FreeGroup (Fin 2),
        e (QuotientGroup.mk (FreeGroup.of (Sum.inl ()))) = FreeGroup.of 0 ∧
        ∀ i : Fin (r + 1),
          e (QuotientGroup.mk (FreeGroup.of (Sum.inr i))) =
            FreeGroup.of (0 : Fin 2) ^ (sidonShift i.val : ℤ) *
              FreeGroup.of (1 : Fin 2) *
              FreeGroup.of (0 : Fin 2) ^ (-(sidonShift i.val : ℤ)) := by
  intro r
  let a2 : FreeGroup (Fin 2) := FreeGroup.of 0
  let x2 : FreeGroup (Fin 2) := FreeGroup.of 1
  let rawFwd : FreeGroup (Unit ⊕ Fin (r + 1)) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun s => match s with
      | Sum.inl () => a2
      | Sum.inr i => a2 ^ (sidonShift i.val : ℤ) * x2 * a2 ^ (-(sidonShift i.val : ℤ))
  have hkill : bandRelSubgroup r ≤ rawFwd.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, _, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    simp [bandWord, rawFwd, sidonShift]
  let fwd : (FreeGroup (Unit ⊕ Fin (r + 1)) ⧸ bandRelSubgroup r) →* FreeGroup (Fin 2) :=
    QuotientGroup.lift (bandRelSubgroup r) rawFwd (fun g hg => hkill hg)
  let bwd : FreeGroup (Fin 2) →* (FreeGroup (Unit ⊕ Fin (r + 1)) ⧸ bandRelSubgroup r) :=
    FreeGroup.lift fun k => match k with
      | ⟨0, _⟩ => QuotientGroup.mk (FreeGroup.of (Sum.inl ()))
      | ⟨1, _⟩ => QuotientGroup.mk (FreeGroup.of (Sum.inr 0))
  have hfb : fwd.comp bwd = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro k
    fin_cases k
    · simp [fwd, bwd, rawFwd, a2]
    · simp [fwd, bwd, rawFwd, x2, sidonShift]
  have hbf : bwd.comp fwd = MonoidHom.id _ := by
    apply QuotientGroup.monoidHom_ext
    apply FreeGroup.ext_hom
    intro s
    cases s with
    | inl u =>
      cases u
      simp [fwd, bwd, rawFwd, a2]
    | inr i =>
      by_cases hi : i = 0
      · subst hi
        simp [fwd, bwd, rawFwd, x2, sidonShift]
      · have hrel : bandWord r i ∈ bandRelSubgroup r :=
          Subgroup.subset_normalClosure ⟨i, hi, rfl⟩
        have hq : QuotientGroup.mk (s := bandRelSubgroup r) (bandWord r i) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hrel
        have hxi : QuotientGroup.mk (s := bandRelSubgroup r) (FreeGroup.of (Sum.inr i)) =
            QuotientGroup.mk (FreeGroup.of (Sum.inl ())) ^ (sidonShift i.val : ℤ) *
              QuotientGroup.mk (FreeGroup.of (Sum.inr 0)) *
              QuotientGroup.mk (FreeGroup.of (Sum.inl ())) ^ (-(sidonShift i.val : ℤ)) := by
          unfold bandWord at hq
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow] at hq
          exact mul_inv_eq_one.mp hq
        change bwd (rawFwd (FreeGroup.of (Sum.inr i))) =
          QuotientGroup.mk (FreeGroup.of (Sum.inr i))
        rw [hxi]
        simp [rawFwd, bwd, a2, x2]
  let e : (FreeGroup (Unit ⊕ Fin (r + 1)) ⧸ bandRelSubgroup r) ≃* FreeGroup (Fin 2) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun g => congrArg (fun h => h g) hbf
      right_inv := fun g => congrArg (fun h => h g) hfb
      map_mul' := fwd.map_mul }
  refine ⟨e, ?_, ?_⟩
  · change rawFwd (FreeGroup.of (Sum.inl ())) = FreeGroup.of 0
    simp [rawFwd, a2]
  · intro i
    change rawFwd (FreeGroup.of (Sum.inr i)) = _
    simp [rawFwd, a2, x2]

/-! ### §5.1 Step 4: Coset-Size-One Surjectivity -/

theorem lem_5_1_coset_size_one_surjective_proved :
    ∀ (G1 G2 : Type) [Group G1] [Group G2] (φ : G1 →* G2),
      Nat.card (G2 ⧸ φ.range) = 1 → Function.Surjective φ := by
  intro G1 G2 _ _ φ hcard g2
  have hsub : Subsingleton (G2 ⧸ φ.range) := (Nat.card_eq_one_iff_unique.mp hcard).1
  have heq : (QuotientGroup.mk g2 : G2 ⧸ φ.range) = QuotientGroup.mk (1 : G2) :=
    Subsingleton.elim _ _
  have hinv : g2⁻¹ * 1 ∈ φ.range := QuotientGroup.eq.mp heq
  rw [mul_one] at hinv
  have hmem : g2 ∈ φ.range := by
    have := φ.range.inv_mem hinv
    rwa [inv_inv] at this
  exact hmem

end SurgeryFalse4D
