/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic

/-!
# Series-Parallel Extension Counts, $W_7$ Witness, and Beta-Mode Inequality Chain

Pure-kernel formalization of ordinal/parallel sum extension-count formulas, inductive `SPPoset`
syntax, and the Beta-mode inequality chain (`all_a_ge_4_beta_mode_bound`).
Generated and checked by AI systems.

1. **Ordinal & Parallel Sum Extension-Count & Module-Invariance Formulas**:
   - `extCount_ordinalSum`: $e(P \oplus Q) = e(P) \cdot e(Q)$, plus exact `pairBefore` scaling and
     `pairBalance` invariance inside $P$.
   - `extCount_parallelSum`: $e(P + Q) = \binom{|P| + |Q|}{|P|} \, e(P) \, e(Q)$ via shuffle-slot
     bijection `Finset.orderIsoOfFin`, plus `pairBalance_parallelSum_inl` and
     `posetBalance_le_parallelSum_left`.
2. **Inductive Series-Parallel Posets (`SPPoset`)**:
   - Constructors `atom`, `parallelSum`, `ordinalSum`, finite carrier `SPPoset.Carrier`,
     interpretation `SPPoset.toFinPoset`, exact extension count formulas, Narayana cow recurrence
     `narayanaA`, and the $n = 7$ witness `spWitness7` ($(T \oplus T) + \mathbf{1}$) with
     `extCount_spWitness7 = 63`.
3. **Beta-Mode & Binomial Inequality Chain**:
   - All-$m \ge 0$ induction `central_binom_sq_bound`: $\binom{2m}{m}^2 (3m + 1) \le 16^m$.
   - Odd-to-even reduction `betaMode_odd_le_even`, Euler-Bernoulli sandwich
     `one_add_inv_pow_lt_succ`, off-center mode ratio `betaMode_step_ratio`, 3-step window bound
     `betaMode_window_le`, and the $a \ge 61$ analytic bound (`4900 < 7371`,
     `analytic_beta_mode_bound_ge_61`).
   - Certified Stage I integer verification across all $4 \le a \le 60$ at $b_{\min} = \max(a, 31)$
     (`stage1_beta_mode_bound_4_to_60`), unified all-$a \ge 4$ theorem `all_a_ge_4_beta_mode_bound`,
     and base cases $a = 1, 2, 3$.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u v

section OrdinalSumFormulas

variable {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

theorem ordinalSum_inl_val_lt (P : FinPoset V₁) (Q : FinPoset V₂)
    (σ : LinearExtension (P.ordinalSum Q)) (x : V₁) :
    (σ.val (Sum.inl x)).val < Fintype.card V₁ := by
  have hcard : Fintype.card (V₁ ⊕ V₂) = Fintype.card V₁ + Fintype.card V₂ := Fintype.card_sum
  let k := (σ.val (Sum.inl x)).val
  have hk_lt : k < Fintype.card V₁ + Fintype.card V₂ := by
    have := (σ.val (Sum.inl x)).isLt
    omega
  -- Every `y : V₂` maps to a distinct index in `Ico (k + 1) (card V₁ + card V₂)`.
  have hsub : (Finset.univ : Finset V₂).image (fun y => (σ.val (Sum.inr y)).val) ⊆
      Finset.Ico (k + 1) (Fintype.card V₁ + Fintype.card V₂) := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨y, _, rfl⟩
    have hlt_xy : (P.ordinalSum Q).lt (Sum.inl x) (Sum.inr y) := trivial
    have hσlt : k < (σ.val (Sum.inr y)).val := σ.property (Sum.inl x) (Sum.inr y) hlt_xy
    have hσhi : (σ.val (Sum.inr y)).val < Fintype.card V₁ + Fintype.card V₂ := by
      have := (σ.val (Sum.inr y)).isLt
      omega
    exact Finset.mem_Ico.mpr ⟨hσlt, hσhi⟩
  have himg_card : ((Finset.univ : Finset V₂).image (fun y => (σ.val (Sum.inr y)).val)).card =
      Fintype.card V₂ := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h =>
      Sum.inr.inj (σ.val.injective (Fin.ext h))), Finset.card_univ]
  have hle := Finset.card_le_card hsub
  rw [himg_card, Nat.card_Ico] at hle
  omega

theorem ordinalSum_card_le_inr_val (P : FinPoset V₁) (Q : FinPoset V₂)
    (σ : LinearExtension (P.ordinalSum Q)) (y : V₂) :
    Fintype.card V₁ ≤ (σ.val (Sum.inr y)).val := by
  let k := (σ.val (Sum.inr y)).val
  have hsub : (Finset.univ : Finset V₁).image (fun x => (σ.val (Sum.inl x)).val) ⊆
      Finset.range k := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨x, _, rfl⟩
    have hlt_xy : (P.ordinalSum Q).lt (Sum.inl x) (Sum.inr y) := trivial
    exact Finset.mem_range.mpr (σ.property (Sum.inl x) (Sum.inr y) hlt_xy)
  have himg_card : ((Finset.univ : Finset V₁).image (fun x => (σ.val (Sum.inl x)).val)).card =
      Fintype.card V₁ := by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h =>
      Sum.inl.inj (σ.val.injective (Fin.ext h))), Finset.card_univ]
  have hle := Finset.card_le_card hsub
  rw [himg_card, Finset.card_range] at hle
  exact hle

/-- Combine linear extensions of `P` and `Q` into an equivalence `V₁ ⊕ V₂ ≃ Fin (|V₁| + |V₂|)`. -/
def ordinalSumCombineEquiv (σ₁ : V₁ ≃ Fin (Fintype.card V₁))
    (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) :
    V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂)) :=
  ((Equiv.sumCongr σ₁ σ₂).trans finSumFinEquiv).trans (finCongr Fintype.card_sum.symm)

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem ordinalSumCombineEquiv_inl (σ₁ : V₁ ≃ Fin (Fintype.card V₁))
    (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) (x : V₁) :
    (ordinalSumCombineEquiv σ₁ σ₂ (Sum.inl x)).val = (σ₁ x).val := by
  simp [ordinalSumCombineEquiv]

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem ordinalSumCombineEquiv_inr (σ₁ : V₁ ≃ Fin (Fintype.card V₁))
    (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) (y : V₂) :
    (ordinalSumCombineEquiv σ₁ σ₂ (Sum.inr y)).val = Fintype.card V₁ + (σ₂ y).val := by
  simp [ordinalSumCombineEquiv]

theorem ordinalSumCombine_isLinearExtension (P : FinPoset V₁) (Q : FinPoset V₂)
    (σ₁ : LinearExtension P) (σ₂ : LinearExtension Q) :
    IsLinearExtension (P.ordinalSum Q) (ordinalSumCombineEquiv σ₁.val σ₂.val) := by
  rintro (x₁ | y₁) (x₂ | y₂) hlt
  · rw [Fin.lt_def, ordinalSumCombineEquiv_inl, ordinalSumCombineEquiv_inl]
    exact σ₁.property x₁ x₂ hlt
  · rw [Fin.lt_def, ordinalSumCombineEquiv_inl, ordinalSumCombineEquiv_inr]
    have := (σ₁.val x₁).isLt
    omega
  · exact False.elim hlt
  · rw [Fin.lt_def, ordinalSumCombineEquiv_inr, ordinalSumCombineEquiv_inr]
    have h2 : (σ₂.val y₁).val < (σ₂.val y₂).val := σ₂.property y₁ y₂ hlt
    omega

theorem bijective_of_injective_of_card_eq {α : Type*} {β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β] {f : α → β}
    (hinj : Function.Injective f) (hcard : Fintype.card α = Fintype.card β) :
    Function.Bijective f := by
  refine ⟨hinj, fun b => ?_⟩
  have himg : (Finset.univ.image f).card = (Finset.univ : Finset β).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ, hcard]
  have heq : Finset.univ.image f = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (le_of_eq himg.symm)
  have hb : b ∈ Finset.univ.image f := heq ▸ Finset.mem_univ b
  rcases Finset.mem_image.mp hb with ⟨a, _, hab⟩
  exact ⟨a, hab⟩

theorem ordinalSum_inr_sub_lt (P : FinPoset V₁) (Q : FinPoset V₂)
    (σ : LinearExtension (P.ordinalSum Q)) (y : V₂) :
    (σ.val (Sum.inr y)).val - Fintype.card V₁ < Fintype.card V₂ := by
  have hge := ordinalSum_card_le_inr_val P Q σ y
  have hlt : (σ.val (Sum.inr y)).val < Fintype.card (V₁ ⊕ V₂) := (σ.val (Sum.inr y)).isLt
  have hsum : Fintype.card (V₁ ⊕ V₂) = Fintype.card V₁ + Fintype.card V₂ := Fintype.card_sum
  omega

/-- **Ordinal Sum Extension-Count Formula**: $e(P \oplus Q) = e(P) \cdot e(Q)$. -/
theorem extCount_ordinalSum (P : FinPoset V₁) (Q : FinPoset V₂) :
    extCount (P.ordinalSum Q) = extCount P * extCount Q := by
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount,
    ← card_linearExtension_eq_extCount, ← Fintype.card_prod]
  symm
  have hbij : Function.Bijective
      (fun p : LinearExtension P × LinearExtension Q =>
        (⟨ordinalSumCombineEquiv p.1.val p.2.val,
          ordinalSumCombine_isLinearExtension P Q p.1 p.2⟩ : LinearExtension (P.ordinalSum Q))) := by
    refine ⟨fun p₁ p₂ heq => ?_, fun σ => ?_⟩
    · have hv := congrArg Subtype.val heq
      ext z : 3
      · have h := congrArg (fun τ => (τ (Sum.inl z)).val) hv
        exact Fin.ext (by simpa [ordinalSumCombineEquiv_inl] using h)
      · have h := congrArg (fun τ => (τ (Sum.inr z)).val) hv
        exact Fin.ext (by simp only [ordinalSumCombineEquiv_inr] at h; omega)
    · let fL : V₁ → Fin (Fintype.card V₁) :=
        fun x => ⟨(σ.val (Sum.inl x)).val, ordinalSum_inl_val_lt P Q σ x⟩
      have hfL_inj : Function.Injective fL := by
        intro x₁ x₂ h
        have hv : (fL x₁).val = (fL x₂).val := congrArg Fin.val h
        change (σ.val (Sum.inl x₁)).val = (σ.val (Sum.inl x₂)).val at hv
        exact Sum.inl.inj (σ.val.injective (Fin.ext hv))
      let σL : V₁ ≃ Fin (Fintype.card V₁) :=
        Equiv.ofBijective fL (bijective_of_injective_of_card_eq hfL_inj (Fintype.card_fin _).symm)
      let fR : V₂ → Fin (Fintype.card V₂) :=
        fun y => ⟨(σ.val (Sum.inr y)).val - Fintype.card V₁, ordinalSum_inr_sub_lt P Q σ y⟩
      have hfR_inj : Function.Injective fR := by
        intro y₁ y₂ h
        have h1 := ordinalSum_card_le_inr_val P Q σ y₁
        have h2 := ordinalSum_card_le_inr_val P Q σ y₂
        have hv : (σ.val (Sum.inr y₁)).val - Fintype.card V₁ =
            (σ.val (Sum.inr y₂)).val - Fintype.card V₁ := congrArg Fin.val h
        exact Sum.inr.inj (σ.val.injective (Fin.ext (by omega)))
      let σR : V₂ ≃ Fin (Fintype.card V₂) :=
        Equiv.ofBijective fR (bijective_of_injective_of_card_eq hfR_inj (Fintype.card_fin _).symm)
      refine ⟨(⟨σL, fun a b hab => σ.property (Sum.inl a) (Sum.inl b) hab⟩,
               ⟨σR, fun a b hab => by
                  have h1 := ordinalSum_card_le_inr_val P Q σ a
                  have h2 := ordinalSum_card_le_inr_val P Q σ b
                  have hlt : (σ.val (Sum.inr a)).val < (σ.val (Sum.inr b)).val :=
                    σ.property (Sum.inr a) (Sum.inr b) hab
                  change (σ.val (Sum.inr a)).val - Fintype.card V₁ <
                    (σ.val (Sum.inr b)).val - Fintype.card V₁
                  omega⟩), ?_⟩
      apply Subtype.ext
      ext u
      rcases u with x | y
      · change (ordinalSumCombineEquiv σL σR (Sum.inl x)).val = (σ.val (Sum.inl x)).val
        rw [ordinalSumCombineEquiv_inl]
        rfl
      · change (ordinalSumCombineEquiv σL σR (Sum.inr y)).val = (σ.val (Sum.inr y)).val
        rw [ordinalSumCombineEquiv_inr]
        have hge := ordinalSum_card_le_inr_val P Q σ y
        change Fintype.card V₁ + ((σ.val (Sum.inr y)).val - Fintype.card V₁) =
          (σ.val (Sum.inr y)).val
        omega
  exact Fintype.card_congr (Equiv.ofBijective _ hbij)

/-- In $P \oplus Q$, internal `pairBefore` on $P$ scales by $e(Q)$. -/
theorem pairBefore_ordinalSum_inl (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    pairBefore (P.ordinalSum Q) (Sum.inl x) (Sum.inl y) = pairBefore P x y * extCount Q := by
  unfold pairBefore extCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => ordinalSumCombineEquiv p.1 p.2)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hσ1, hlt⟩
      have hσ2 := mem_linearExtensions.mp hp2
      refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
        (ordinalSumCombine_isLinearExtension P Q ⟨p.1, mem_linearExtensions.mp hσ1⟩ ⟨p.2, hσ2⟩), ?_⟩
      rw [Fin.lt_def, ordinalSumCombineEquiv_inl, ordinalSumCombineEquiv_inl]
      exact hlt)
    (fun p₁ _ p₂ _ heq => by
      ext z
      · have h := congrArg (fun τ => (τ (Sum.inl z)).val) heq
        simpa [ordinalSumCombineEquiv_inl] using h
      · have h := congrArg (fun τ => (τ (Sum.inr z)).val) heq
        simp only [ordinalSumCombineEquiv_inr] at h
        omega)
    (fun σ hσ => by
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hlt⟩
      let σExt : LinearExtension (P.ordinalSum Q) := ⟨σ, mem_linearExtensions.mp hσ_mem⟩
      let fL : V₁ → Fin (Fintype.card V₁) :=
        fun a => ⟨(σ (Sum.inl a)).val, ordinalSum_inl_val_lt P Q σExt a⟩
      have hfL_inj : Function.Injective fL := by
        intro a₁ a₂ h
        have hv : (fL a₁).val = (fL a₂).val := congrArg Fin.val h
        change (σ (Sum.inl a₁)).val = (σ (Sum.inl a₂)).val at hv
        exact Sum.inl.inj (σ.injective (Fin.ext hv))
      let σL : V₁ ≃ Fin (Fintype.card V₁) :=
        Equiv.ofBijective fL (bijective_of_injective_of_card_eq hfL_inj (Fintype.card_fin _).symm)
      let fR : V₂ → Fin (Fintype.card V₂) :=
        fun b => ⟨(σ (Sum.inr b)).val - Fintype.card V₁, ordinalSum_inr_sub_lt P Q σExt b⟩
      have hfR_inj : Function.Injective fR := by
        intro b₁ b₂ h
        have h1 : Fintype.card V₁ ≤ (σ (Sum.inr b₁)).val := ordinalSum_card_le_inr_val P Q σExt b₁
        have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b₂)).val := ordinalSum_card_le_inr_val P Q σExt b₂
        have hv : (σ (Sum.inr b₁)).val - Fintype.card V₁ =
            (σ (Sum.inr b₂)).val - Fintype.card V₁ := congrArg Fin.val h
        exact Sum.inr.inj (σ.injective (Fin.ext (by omega)))
      let σR : V₂ ≃ Fin (Fintype.card V₂) :=
        Equiv.ofBijective fR (bijective_of_injective_of_card_eq hfR_inj (Fintype.card_fin _).symm)
      refine ⟨(σL, σR), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_linearExtensions.mpr fun a b hab => σExt.property (Sum.inl a) (Sum.inl b) hab, hlt⟩,
        mem_linearExtensions.mpr fun a b hab => by
          have h1 : Fintype.card V₁ ≤ (σ (Sum.inr a)).val := ordinalSum_card_le_inr_val P Q σExt a
          have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
          have hlt_ab : (σ (Sum.inr a)).val < (σ (Sum.inr b)).val :=
            σExt.property (Sum.inr a) (Sum.inr b) hab
          change (σ (Sum.inr a)).val - Fintype.card V₁ < (σ (Sum.inr b)).val - Fintype.card V₁
          omega⟩, ?_⟩
      ext u
      rcases u with a | b
      · rw [ordinalSumCombineEquiv_inl]; rfl
      · rw [ordinalSumCombineEquiv_inr]
        have hge : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
        change Fintype.card V₁ + ((σ (Sum.inr b)).val - Fintype.card V₁) = (σ (Sum.inr b)).val
        omega)

theorem pairBalance_ordinalSum_inl (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    pairBalance (P.ordinalSum Q) (Sum.inl x) (Sum.inl y) = pairBalance P x y := by
  have hQ : (extCount Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero Q)
  unfold pairBalance pairProb
  rw [pairBefore_ordinalSum_inl, pairBefore_ordinalSum_inl, extCount_ordinalSum]
  push_cast
  rw [mul_div_mul_right _ _ hQ, mul_div_mul_right _ _ hQ]

end OrdinalSumFormulas

section ParallelSumFormulas

variable {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

theorem card_compl_of_card_fin {a b : ℕ} (S : Finset (Fin (a + b))) (hS : S.card = a) :
    Sᶜ.card = b := by
  have := Finset.card_compl S
  rw [Fintype.card_fin, hS] at this
  omega

/-- Shuffle equivalence `V₁ ⊕ V₂ ≃ Fin (|V₁| + |V₂|)` placing `V₁` into `S` via `σ₁` and `V₂`
into `Sᶜ` via `σ₂` in order-preserving fashion. -/
def parallelShuffleEquiv
    (S : {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁})
    (σ₁ : V₁ ≃ Fin (Fintype.card V₁)) (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) :
    V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂)) :=
  let eL : V₁ ≃ {k // k ∈ S.val} := σ₁.trans (S.val.orderIsoOfFin S.property).toEquiv
  let eR : V₂ ≃ {k // k ∉ S.val} :=
    (σ₂.trans (S.valᶜ.orderIsoOfFin (card_compl_of_card_fin S.val S.property)).toEquiv).trans
      (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl))
  ((Equiv.sumCongr eL eR).trans (Equiv.sumCompl (fun k => k ∈ S.val))).trans
    (finCongr Fintype.card_sum.symm)

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelShuffleEquiv_inl
    (S : {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁})
    (σ₁ : V₁ ≃ Fin (Fintype.card V₁)) (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) (x : V₁) :
    (parallelShuffleEquiv S σ₁ σ₂ (Sum.inl x)).val =
      ((S.val.orderIsoOfFin S.property) (σ₁ x)).val.val := rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelShuffleEquiv_inr
    (S : {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁})
    (σ₁ : V₁ ≃ Fin (Fintype.card V₁)) (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) (y : V₂) :
    (parallelShuffleEquiv S σ₁ σ₂ (Sum.inr y)).val =
      ((S.valᶜ.orderIsoOfFin (card_compl_of_card_fin S.val S.property)) (σ₂ y)).val.val := rfl

theorem parallelShuffle_isLinearExtension (P : FinPoset V₁) (Q : FinPoset V₂)
    (S : {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁})
    (σ₁ : LinearExtension P) (σ₂ : LinearExtension Q) :
    IsLinearExtension (P.parallelSum Q) (parallelShuffleEquiv S σ₁.val σ₂.val) := by
  rintro (x₁ | y₁) (x₂ | y₂) hlt
  · rw [Fin.lt_def, parallelShuffleEquiv_inl, parallelShuffleEquiv_inl]
    exact (S.val.orderIsoOfFin S.property).strictMono (σ₁.property x₁ x₂ hlt)
  · exact False.elim hlt
  · exact False.elim hlt
  · rw [Fin.lt_def, parallelShuffleEquiv_inr, parallelShuffleEquiv_inr]
    exact (S.valᶜ.orderIsoOfFin _).strictMono (σ₂.property y₁ y₂ hlt)

/-- Extract the slot subset $S(\sigma) \subseteq \mathrm{Fin}(|V_1| + |V_2|)$ occupied by $V_1$. -/
def parallelLeftSlots (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) :
    {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁} :=
  ⟨(Finset.univ : Finset V₁).image (fun x => (finCongr Fintype.card_sum) (σ (Sum.inl x))), by
    rw [Finset.card_image_of_injective _ (fun x₁ x₂ h =>
      Sum.inl.inj (σ.injective ((finCongr Fintype.card_sum).injective h))), Finset.card_univ]⟩

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelExtractLeft_sub_bijective (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) :
    Function.Bijective (fun x : V₁ =>
      (⟨(finCongr Fintype.card_sum) (σ (Sum.inl x)),
        Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : {k // k ∈ (parallelLeftSlots σ).val})) := by
  refine ⟨fun x₁ x₂ h => ?_, fun k => ?_⟩
  · have hv := congrArg Subtype.val h
    exact Sum.inl.inj (σ.injective ((finCongr Fintype.card_sum).injective hv))
  · rcases Finset.mem_image.mp k.property with ⟨x, _, hx⟩
    exact ⟨x, Subtype.ext hx⟩

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelExtractRight_mem_compl (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) (y : V₂) :
    (finCongr Fintype.card_sum) (σ (Sum.inr y)) ∈ (parallelLeftSlots σ).valᶜ := by
  rw [Finset.mem_compl]
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
  have h1 := σ.injective ((finCongr Fintype.card_sum).injective hx)
  cases h1

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelExtractRight_sub_bijective (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) :
    Function.Bijective (fun y : V₂ =>
      (⟨(finCongr Fintype.card_sum) (σ (Sum.inr y)),
        parallelExtractRight_mem_compl σ y⟩ : {k // k ∈ (parallelLeftSlots σ).valᶜ})) := by
  apply bijective_of_injective_of_card_eq
  · intro y₁ y₂ h
    have hv := congrArg Subtype.val h
    exact Sum.inr.inj (σ.injective ((finCongr Fintype.card_sum).injective hv))
  · rw [Fintype.card_coe, card_compl_of_card_fin _ (parallelLeftSlots σ).property]

/-- Extract the induced bijection on $V_1$ from $\sigma : V_1 \oplus V_2 \simeq \mathrm{Fin}(|V_1| + |V_2|)$. -/
noncomputable def parallelExtractLeft (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) :
    V₁ ≃ Fin (Fintype.card V₁) :=
  let S := parallelLeftSlots σ
  (Equiv.ofBijective _ (parallelExtractLeft_sub_bijective σ)).trans
    (S.val.orderIsoOfFin S.property).symm.toEquiv

/-- Extract the induced bijection on $V_2$ from $\sigma : V_1 \oplus V_2 \simeq \mathrm{Fin}(|V_1| + |V_2|)$. -/
noncomputable def parallelExtractRight (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) :
    V₂ ≃ Fin (Fintype.card V₂) :=
  let S := parallelLeftSlots σ
  (Equiv.ofBijective _ (parallelExtractRight_sub_bijective σ)).trans
    (S.valᶜ.orderIsoOfFin (card_compl_of_card_fin S.val S.property)).symm.toEquiv

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelExtractLeft_orderIso (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) (x : V₁) :
    ((parallelLeftSlots σ).val.orderIsoOfFin (parallelLeftSlots σ).property)
      (parallelExtractLeft σ x) =
      ⟨(finCongr Fintype.card_sum) (σ (Sum.inl x)),
        Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ := by
  unfold parallelExtractLeft
  exact OrderIso.apply_symm_apply _ _

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelExtractRight_orderIso (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) (y : V₂) :
    ((parallelLeftSlots σ).valᶜ.orderIsoOfFin
      (card_compl_of_card_fin _ (parallelLeftSlots σ).property))
      (parallelExtractRight σ y) =
      ⟨(finCongr Fintype.card_sum) (σ (Sum.inr y)),
        parallelExtractRight_mem_compl σ y⟩ := by
  unfold parallelExtractRight
  exact OrderIso.apply_symm_apply _ _

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelLeftSlots_shuffle
    (S : {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁})
    (σ₁ : V₁ ≃ Fin (Fintype.card V₁)) (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) :
    parallelLeftSlots (parallelShuffleEquiv S σ₁ σ₂) = S := by
  ext k
  simp only [parallelLeftSlots, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx⟩
    rw [← hx]
    exact ((S.val.orderIsoOfFin S.property) (σ₁ x)).property
  · intro hk
    let idx := (S.val.orderIsoOfFin S.property).symm ⟨k, hk⟩
    refine ⟨σ₁.symm idx, ?_⟩
    ext
    change ((S.val.orderIsoOfFin S.property) (σ₁ (σ₁.symm idx))).val.val = k.val
    rw [Equiv.apply_symm_apply, OrderIso.apply_symm_apply]

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelShuffle_extract (σ : V₁ ⊕ V₂ ≃ Fin (Fintype.card (V₁ ⊕ V₂))) :
    parallelShuffleEquiv (parallelLeftSlots σ)
      (parallelExtractLeft σ) (parallelExtractRight σ) = σ := by
  ext u
  rcases u with x | y
  · rw [parallelShuffleEquiv_inl, parallelExtractLeft_orderIso]
    rfl
  · rw [parallelShuffleEquiv_inr, parallelExtractRight_orderIso]
    rfl

omit [DecidableEq V₁] [DecidableEq V₂] in
theorem parallelExtract_shuffle
    (S : {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁})
    (σ₁ : V₁ ≃ Fin (Fintype.card V₁)) (σ₂ : V₂ ≃ Fin (Fintype.card V₂)) :
    parallelExtractLeft (parallelShuffleEquiv S σ₁ σ₂) = σ₁ ∧
    parallelExtractRight (parallelShuffleEquiv S σ₁ σ₂) = σ₂ := by
  constructor
  · ext x
    have hlt_iff : ∀ x₁ x₂ : V₁,
        parallelExtractLeft (parallelShuffleEquiv S σ₁ σ₂) x₁ <
        parallelExtractLeft (parallelShuffleEquiv S σ₁ σ₂) x₂ ↔ σ₁ x₁ < σ₁ x₂ := by
      intro x₁ x₂
      rw [← ((parallelLeftSlots (parallelShuffleEquiv S σ₁ σ₂)).val.orderIsoOfFin
        (parallelLeftSlots (parallelShuffleEquiv S σ₁ σ₂)).property).lt_iff_lt,
        parallelExtractLeft_orderIso, parallelExtractLeft_orderIso]
      change (parallelShuffleEquiv S σ₁ σ₂ (Sum.inl x₁)).val <
        (parallelShuffleEquiv S σ₁ σ₂ (Sum.inl x₂)).val ↔ σ₁ x₁ < σ₁ x₂
      rw [parallelShuffleEquiv_inl, parallelShuffleEquiv_inl]
      exact (S.val.orderIsoOfFin S.property).lt_iff_lt
    -- Two bijections `V₁ ≃ Fin a` with the same strict order `f x₁ < f x₂ ↔ g x₁ < g x₂` are equal!
    -- Because `(f x).val = #{z | f z < f x} = #{z | g z < g x} = (g x).val`!
    let f := parallelExtractLeft (parallelShuffleEquiv S σ₁ σ₂)
    have hcard_f : (Finset.univ.filter (fun z : V₁ => f z < f x)).card = (f x).val := by
      rw [← Finset.card_range (f x).val]
      refine Finset.card_bij (fun z _ => (f z).val)
        (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (fun z₁ _ z₂ _ h => f.injective (Fin.ext h))
        (fun k hk => ⟨f.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (f x).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]
            exact Finset.mem_range.mp hk⟩, by simp⟩)
    have hcard_g : (Finset.univ.filter (fun z : V₁ => σ₁ z < σ₁ x)).card = (σ₁ x).val := by
      rw [← Finset.card_range (σ₁ x).val]
      refine Finset.card_bij (fun z _ => (σ₁ z).val)
        (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (fun z₁ _ z₂ _ h => σ₁.injective (Fin.ext h))
        (fun k hk => ⟨σ₁.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (σ₁ x).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]
            exact Finset.mem_range.mp hk⟩, by simp⟩)
    have hfilt : Finset.univ.filter (fun z : V₁ => f z < f x) =
        Finset.univ.filter (fun z : V₁ => σ₁ z < σ₁ x) := by
      ext z; simp [f, hlt_iff]
    rw [← hcard_f, hfilt, hcard_g]
  · ext y
    have hlt_iff : ∀ y₁ y₂ : V₂,
        parallelExtractRight (parallelShuffleEquiv S σ₁ σ₂) y₁ <
        parallelExtractRight (parallelShuffleEquiv S σ₁ σ₂) y₂ ↔ σ₂ y₁ < σ₂ y₂ := by
      intro y₁ y₂
      rw [← ((parallelLeftSlots (parallelShuffleEquiv S σ₁ σ₂)).valᶜ.orderIsoOfFin
        (card_compl_of_card_fin _ (parallelLeftSlots (parallelShuffleEquiv S σ₁ σ₂)).property)).lt_iff_lt,
        parallelExtractRight_orderIso, parallelExtractRight_orderIso]
      change (parallelShuffleEquiv S σ₁ σ₂ (Sum.inr y₁)).val <
        (parallelShuffleEquiv S σ₁ σ₂ (Sum.inr y₂)).val ↔ σ₂ y₁ < σ₂ y₂
      rw [parallelShuffleEquiv_inr, parallelShuffleEquiv_inr]
      exact (S.valᶜ.orderIsoOfFin _).lt_iff_lt
    let f := parallelExtractRight (parallelShuffleEquiv S σ₁ σ₂)
    have hcard_f : (Finset.univ.filter (fun z : V₂ => f z < f y)).card = (f y).val := by
      rw [← Finset.card_range (f y).val]
      refine Finset.card_bij (fun z _ => (f z).val)
        (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (fun z₁ _ z₂ _ h => f.injective (Fin.ext h))
        (fun k hk => ⟨f.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (f y).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]
            exact Finset.mem_range.mp hk⟩, by simp⟩)
    have hcard_g : (Finset.univ.filter (fun z : V₂ => σ₂ z < σ₂ y)).card = (σ₂ y).val := by
      rw [← Finset.card_range (σ₂ y).val]
      refine Finset.card_bij (fun z _ => (σ₂ z).val)
        (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
        (fun z₁ _ z₂ _ h => σ₂.injective (Fin.ext h))
        (fun k hk => ⟨σ₂.symm ⟨k, lt_trans (Finset.mem_range.mp hk) (σ₂ y).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Equiv.apply_symm_apply]
            exact Finset.mem_range.mp hk⟩, by simp⟩)
    have hfilt : Finset.univ.filter (fun z : V₂ => f z < f y) =
        Finset.univ.filter (fun z : V₂ => σ₂ z < σ₂ y) := by
      ext z; simp [f, hlt_iff]
    rw [← hcard_f, hfilt, hcard_g]

/-- **Parallel Sum Extension-Count Formula**:
$e(P + Q) = \binom{|P| + |Q|}{|P|} \, e(P) \, e(Q)$. -/
theorem extCount_parallelSum (P : FinPoset V₁) (Q : FinPoset V₂) :
    extCount (P.parallelSum Q) =
      (Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      extCount P * extCount Q := by
  let Slots := {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) // S.card = Fintype.card V₁}
  have hslots : Fintype.card Slots =
      (Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) := by
    let ePow : Slots ≃
        {S : Finset (Fin (Fintype.card V₁ + Fintype.card V₂)) //
          S ∈ (Finset.univ : Finset (Fin (Fintype.card V₁ + Fintype.card V₂))).powersetCard
            (Fintype.card V₁)} :=
      { toFun := fun S => ⟨S.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩⟩
        invFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr ePow, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  rw [← hslots, ← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount,
    ← card_linearExtension_eq_extCount, mul_assoc, ← Fintype.card_prod, ← Fintype.card_prod]
  symm
  refine Fintype.card_congr
    { toFun := fun t => ⟨parallelShuffleEquiv t.1 t.2.1.val t.2.2.val,
        parallelShuffle_isLinearExtension P Q t.1 t.2.1 t.2.2⟩
      invFun := fun σ =>
        (parallelLeftSlots σ.val,
         (⟨parallelExtractLeft σ.val, fun a b hab => by
            rw [← ((parallelLeftSlots σ.val).val.orderIsoOfFin (parallelLeftSlots σ.val).property).lt_iff_lt,
              parallelExtractLeft_orderIso, parallelExtractLeft_orderIso]
            exact σ.property (Sum.inl a) (Sum.inl b) hab⟩,
          ⟨parallelExtractRight σ.val, fun a b hab => by
            rw [← ((parallelLeftSlots σ.val).valᶜ.orderIsoOfFin
              (card_compl_of_card_fin _ (parallelLeftSlots σ.val).property)).lt_iff_lt,
              parallelExtractRight_orderIso, parallelExtractRight_orderIso]
            exact σ.property (Sum.inr a) (Sum.inr b) hab⟩))
      left_inv := fun t => by
        rcases parallelExtract_shuffle t.1 t.2.1.val t.2.2.val with ⟨hL, hR⟩
        ext : 1
        · exact parallelLeftSlots_shuffle t.1 t.2.1.val t.2.2.val
        · ext : 1
          · exact Subtype.ext hL
          · exact Subtype.ext hR
      right_inv := fun σ => Subtype.ext (parallelShuffle_extract σ.val) }

/-- **Proposition 2.1 on Parallel Sums (`pairBefore_parallelSum_inl`)**:
In $P + Q$, internal ordering on $P$ is independent of the shuffle slots and of $Q$:
`pairBefore (P.parallelSum Q) (inl x) (inl y) = choose (|P| + |Q|) |P| * pairBefore P x y * extCount Q`. -/
theorem pairBefore_parallelSum_inl (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inl y) =
      (Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      pairBefore P x y * extCount Q := by
  let Slots : Finset (Finset (Fin (Fintype.card V₁ + Fintype.card V₂))) :=
    Finset.univ.powersetCard (Fintype.card V₁)
  have hslots : Slots.card = (Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) := by
    simp [Slots]
  rw [← hslots]
  unfold pairBefore extCount
  rw [← Finset.card_product, ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun t ht =>
      let hS : t.1.1.card = Fintype.card V₁ :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1).2
      parallelShuffleEquiv ⟨t.1.1, hS⟩ t.1.2 t.2)
    (fun t ht => by
      rcases Finset.mem_product.mp ht with ⟨ht1, hσ2⟩
      rcases Finset.mem_product.mp ht1 with ⟨hS_mem, hσ1_f⟩
      rcases Finset.mem_filter.mp hσ1_f with ⟨hσ1, hlt⟩
      have hS : t.1.1.card = Fintype.card V₁ := (Finset.mem_powersetCard.mp hS_mem).2
      refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
        (parallelShuffle_isLinearExtension P Q ⟨t.1.1, hS⟩
          ⟨t.1.2, mem_linearExtensions.mp hσ1⟩ ⟨t.2, mem_linearExtensions.mp hσ2⟩), ?_⟩
      rw [Fin.lt_def, parallelShuffleEquiv_inl, parallelShuffleEquiv_inl]
      exact (t.1.1.orderIsoOfFin hS).strictMono hlt)
    (fun t₁ ht₁ t₂ ht₂ heq => by
      have hS1 : t₁.1.1.card = Fintype.card V₁ :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp ht₁).1).1).2
      have hS2 : t₂.1.1.card = Fintype.card V₁ :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp ht₂).1).1).2
      have hslots_eq : (⟨t₁.1.1, hS1⟩ : {S // S.card = _}) = ⟨t₂.1.1, hS2⟩ := by
        rw [← parallelLeftSlots_shuffle ⟨t₁.1.1, hS1⟩ t₁.1.2 t₁.2,
            ← parallelLeftSlots_shuffle ⟨t₂.1.1, hS2⟩ t₂.1.2 t₂.2, heq]
      have hL_eq : t₁.1.2 = t₂.1.2 := by
        rw [← (parallelExtract_shuffle ⟨t₁.1.1, hS1⟩ t₁.1.2 t₁.2).1,
            ← (parallelExtract_shuffle ⟨t₂.1.1, hS2⟩ t₂.1.2 t₂.2).1, heq]
      have hR_eq : t₁.2 = t₂.2 := by
        rw [← (parallelExtract_shuffle ⟨t₁.1.1, hS1⟩ t₁.1.2 t₁.2).2,
            ← (parallelExtract_shuffle ⟨t₂.1.1, hS2⟩ t₂.1.2 t₂.2).2, heq]
      ext : 1
      · ext : 1
        · exact congrArg Subtype.val hslots_eq
        · exact hL_eq
      · exact hR_eq)
    (fun σ hσ => by
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hlt⟩
      have hσ_le := mem_linearExtensions.mp hσ_mem
      let S := parallelLeftSlots σ
      let σL := parallelExtractLeft σ
      let σR := parallelExtractRight σ
      refine ⟨((S.val, σL), σR), ?_, parallelShuffle_extract σ⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩,
         Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => ?_, ?_⟩⟩,
        mem_linearExtensions.mpr fun a b hab => ?_⟩
      · dsimp only [σL]
        rw [← ((parallelLeftSlots σ).val.orderIsoOfFin (parallelLeftSlots σ).property).lt_iff_lt,
          parallelExtractLeft_orderIso, parallelExtractLeft_orderIso]
        exact hσ_le (Sum.inl a) (Sum.inl b) hab
      · dsimp only [σL]
        rw [← ((parallelLeftSlots σ).val.orderIsoOfFin (parallelLeftSlots σ).property).lt_iff_lt,
          parallelExtractLeft_orderIso, parallelExtractLeft_orderIso]
        exact hlt
      · dsimp only [σR]
        rw [← ((parallelLeftSlots σ).valᶜ.orderIsoOfFin
          (card_compl_of_card_fin _ (parallelLeftSlots σ).property)).lt_iff_lt,
          parallelExtractRight_orderIso, parallelExtractRight_orderIso]
        exact hσ_le (Sum.inr a) (Sum.inr b) hab)

/-- **Proposition 2.1 (`pairBalance_parallelSum_inl`)**:
Internal pair balances of $P$ are preserved identically inside $P + Q$. -/
theorem pairBalance_parallelSum_inl (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    pairBalance (P.parallelSum Q) (Sum.inl x) (Sum.inl y) = pairBalance P x y := by
  have hchoose_pos : 0 < (Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) :=
    Nat.choose_pos (by omega)
  have hc_ne : ((Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hchoose_pos)
  have hQ_ne : (extCount Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero Q)
  unfold pairBalance pairProb
  rw [pairBefore_parallelSum_inl, pairBefore_parallelSum_inl, extCount_parallelSum]
  have h1 : (((Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      pairBefore P x y * extCount Q : ℕ) : ℚ) /
      (((Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      extCount P * extCount Q : ℕ) : ℚ) =
      (pairBefore P x y : ℚ) / (extCount P : ℚ) := by
    push_cast
    field_simp
  have h2 : (((Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      pairBefore P y x * extCount Q : ℕ) : ℚ) /
      (((Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      extCount P * extCount Q : ℕ) : ℚ) =
      (pairBefore P y x : ℚ) / (extCount P : ℚ) := by
    push_cast
    field_simp
  rw [h1, h2]

theorem posetBalance_le_parallelSum_left (P : FinPoset V₁) (Q : FinPoset V₂) :
    posetBalance P ≤ posetBalance (P.parallelSum Q) := by
  rw [posetBalance_le_iff P (posetBalance_nonneg (P.parallelSum Q))]
  intro x y hinc
  rw [← pairBalance_parallelSum_inl P Q x y]
  exact le_posetBalance_of_incomp (P.parallelSum Q)
    ⟨fun h => hinc.1 (Sum.inl.inj h), hinc.2.1, hinc.2.2⟩

end ParallelSumFormulas

section SPPosetSyntax

/-- Inductive syntax of finite **series-parallel posets** generated from singletons (`atom`)
under disjoint parallel union (`parallelSum`) and series ordinal sum (`ordinalSum`). -/
inductive SPPoset : Type where
  | atom : SPPoset
  | parallelSum : SPPoset → SPPoset → SPPoset
  | ordinalSum : SPPoset → SPPoset → SPPoset
  deriving DecidableEq, Repr

/-- Number of vertices $|S| \ge 1$ of an `SPPoset`. -/
def SPPoset.size : SPPoset → ℕ
  | .atom => 1
  | .parallelSum P Q => P.size + Q.size
  | .ordinalSum P Q => P.size + Q.size

theorem SPPoset.size_pos (S : SPPoset) : 0 < S.size := by
  induction S with
  | atom => decide
  | parallelSum _ _ ih1 _ => dsimp [SPPoset.size]; omega
  | ordinalSum _ _ ih1 _ => dsimp [SPPoset.size]; omega

/-- Finite carrier type of an `SPPoset`. -/
def SPPoset.Carrier : SPPoset → Type
  | .atom => Fin 1
  | .parallelSum P Q => P.Carrier ⊕ Q.Carrier
  | .ordinalSum P Q => P.Carrier ⊕ Q.Carrier

instance instFintypeSPCarrier : (S : SPPoset) → Fintype S.Carrier
  | .atom => inferInstanceAs (Fintype (Fin 1))
  | .parallelSum P Q =>
      letI := instFintypeSPCarrier P
      letI := instFintypeSPCarrier Q
      inferInstanceAs (Fintype (P.Carrier ⊕ Q.Carrier))
  | .ordinalSum P Q =>
      letI := instFintypeSPCarrier P
      letI := instFintypeSPCarrier Q
      inferInstanceAs (Fintype (P.Carrier ⊕ Q.Carrier))

instance instDecidableEqSPCarrier : (S : SPPoset) → DecidableEq S.Carrier
  | .atom => inferInstanceAs (DecidableEq (Fin 1))
  | .parallelSum P Q =>
      letI := instDecidableEqSPCarrier P
      letI := instDecidableEqSPCarrier Q
      inferInstanceAs (DecidableEq (P.Carrier ⊕ Q.Carrier))
  | .ordinalSum P Q =>
      letI := instDecidableEqSPCarrier P
      letI := instDecidableEqSPCarrier Q
      inferInstanceAs (DecidableEq (P.Carrier ⊕ Q.Carrier))

theorem SPPoset.card_carrier (S : SPPoset) : Fintype.card S.Carrier = S.size := by
  induction S with
  | atom => rfl
  | parallelSum P Q ih1 ih2 =>
      change Fintype.card (P.Carrier ⊕ Q.Carrier) = P.size + Q.size
      rw [Fintype.card_sum, ih1, ih2]
  | ordinalSum P Q ih1 ih2 =>
      change Fintype.card (P.Carrier ⊕ Q.Carrier) = P.size + Q.size
      rw [Fintype.card_sum, ih1, ih2]

/-- Interpretation of an `SPPoset` into a genuine `FinPoset S.Carrier`. -/
def SPPoset.toFinPoset : (S : SPPoset) → FinPoset S.Carrier
  | .atom => FinPoset.singleton
  | .parallelSum P Q => P.toFinPoset.parallelSum Q.toFinPoset
  | .ordinalSum P Q => P.toFinPoset.ordinalSum Q.toFinPoset

theorem SPPoset.extCount_atom : extCount SPPoset.atom.toFinPoset = 1 := by
  change extCount FinPoset.singleton = 1
  have hle : extCount FinPoset.singleton ≤ 1 := by
    rw [← card_linearExtension_eq_extCount]
    refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun σ₁ σ₂ => ?_⟩
    ext x : 2
    have h1 : (σ₁.val x).val < 1 := (σ₁.val x).isLt
    have h2 : (σ₂.val x).val < 1 := (σ₂.val x).isLt
    omega
  have hpos := extCount_pos FinPoset.singleton
  omega

/-- **SP Parallel-Sum Extension Formula**:
`extCount (P.parallelSum Q).toFinPoset = (P.size + Q.size).choose P.size * extCount P * extCount Q`. -/
theorem SPPoset.extCount_parallelSum (P Q : SPPoset) :
    extCount (P.parallelSum Q).toFinPoset =
      (P.size + Q.size).choose P.size * extCount P.toFinPoset * extCount Q.toFinPoset := by
  change extCount (P.toFinPoset.parallelSum Q.toFinPoset) = _
  rw [_root_.PosetBalance.extCount_parallelSum, P.card_carrier, Q.card_carrier]

/-- **SP Ordinal-Sum Extension Formula**:
`extCount (P.ordinalSum Q).toFinPoset = extCount P * extCount Q`. -/
theorem SPPoset.extCount_ordinalSum (P Q : SPPoset) :
    extCount (P.ordinalSum Q).toFinPoset =
      extCount P.toFinPoset * extCount Q.toFinPoset := by
  change extCount (P.toFinPoset.ordinalSum Q.toFinPoset) = _
  exact _root_.PosetBalance.extCount_ordinalSum P.toFinPoset Q.toFinPoset

/-- Tight $\frac{1}{3}$ series-parallel building block $T = \mathbf{1} + (\mathbf{1} \oplus \mathbf{1})$. -/
def spT : SPPoset :=
  .parallelSum .atom (.ordinalSum .atom .atom)

/-- Sharp $\frac{8}{21}$ second-minimum series-parallel witness $(T \oplus T) + \mathbf{1}$ ($n = 7$). -/
def spWitness7 : SPPoset :=
  .parallelSum (.ordinalSum spT spT) .atom

theorem extCount_spT : extCount spT.toFinPoset = 3 := by
  unfold spT
  rw [SPPoset.extCount_parallelSum, SPPoset.extCount_ordinalSum, SPPoset.extCount_atom]
  rfl

/-- Inductive derivation `extCount spWitness7 = 63` without any permutation or subset search. -/
theorem extCount_spWitness7 : extCount spWitness7.toFinPoset = 63 := by
  unfold spWitness7
  rw [SPPoset.extCount_parallelSum, SPPoset.extCount_ordinalSum, extCount_spT, SPPoset.extCount_atom]
  change (spT.size + spT.size + 1).choose (spT.size + spT.size) * (3 * 3) * 1 = 63
  have hs : spT.size = 3 := rfl
  rw [hs]
  norm_num

/-- Narayana cow sequence `A000930` counting ordinal compositions into $\mathbf{1}$ and $T$. -/
def narayanaA : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaA (n + 2) + narayanaA n

end SPPosetSyntax

section BetaModeInequalityChain

theorem choose_succ_succ_mul (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 := Nat.choose_succ_succ (n + 1) (k + 1)
      have hc2 := Nat.choose_succ_succ n k
      calc (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1)
          = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by rw [hc1]
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1) +
            (n + 1).choose (k + 2) * (k + 2) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) +
            (n + 1) * n.choose (k + 1) := by rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by rw [← hc2]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

/-- **Central Binomial Induction (`Theorem 2.2` Step (i))**:
For **all** $m \ge 0$, $\binom{2m}{m}^2 (3m + 1) \le 16^m$. -/
theorem central_binom_sq_bound (m : ℕ) :
    (2 * m).choose m ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep1 : (2 * m + 2).choose (m + 1) * (m + 1) =
        (2 * m + 2) * (2 * m + 1).choose m :=
      choose_succ_succ_mul (2 * m + 1) m
    have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
      have := Nat.choose_symm_add (a := m) (b := m + 1)
      simpa [Nat.add_assoc, two_mul] using this
    have hstep2 : (2 * m + 1).choose (m + 1) * (m + 1) =
        (2 * m + 1) * (2 * m).choose m :=
      choose_succ_succ_mul (2 * m) m
    have hbinom : (2 * (m + 1)).choose (m + 1) * (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have hm_pos : 0 < m + 1 := Nat.succ_pos m
      have hmul : (2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1) =
          (2 * (2 * m + 1) * (2 * m).choose m) * (m + 1) := by
        calc (2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1)
            = (2 * m + 2).choose (m + 1) * (m + 1) * (m + 1) := by ring_nf
          _ = (2 * m + 2) * ((2 * m + 1).choose m * (m + 1)) := by rw [hstep1]; ring
          _ = (2 * m + 2) * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [hsymm]
          _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).choose m) := by rw [hstep2]
          _ = (2 * (2 * m + 1) * (2 * m).choose m) * (m + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
    have hpoly : 4 * (2 * m + 1) ^ 2 * (3 * (m + 1) + 1) ≤
        16 * (m + 1) ^ 2 * (3 * m + 1) := by
      nlinarith
    have hpos : 0 < (m + 1) ^ 2 * (3 * m + 1) := by positivity
    have hscaled : ((2 * (m + 1)).choose (m + 1) ^ 2 * (3 * (m + 1) + 1)) *
        ((m + 1) ^ 2 * (3 * m + 1)) ≤
        16 ^ (m + 1) * ((m + 1) ^ 2 * (3 * m + 1)) := by
      calc ((2 * (m + 1)).choose (m + 1) ^ 2 * (3 * (m + 1) + 1)) * ((m + 1) ^ 2 * (3 * m + 1))
          = ((2 * (m + 1)).choose (m + 1) * (m + 1)) ^ 2 * (3 * (m + 1) + 1) * (3 * m + 1) := by ring
        _ = ((2 * m).choose m ^ 2 * (3 * m + 1)) * (4 * (2 * m + 1) ^ 2 * (3 * (m + 1) + 1)) := by
            rw [hbinom]; ring
        _ ≤ 16 ^ m * (16 * (m + 1) ^ 2 * (3 * m + 1)) :=
            Nat.mul_le_mul ih hpoly
        _ = 16 ^ (m + 1) * ((m + 1) ^ 2 * (3 * m + 1)) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hscaled hpos

/-- Exact rational Beta-density mode $g_n(r) = \binom{n}{r} \bigl(\frac{r}{n}\bigr)^r \bigl(\frac{n - r}{n}\bigr)^{n - r}$. -/
def betaMode (n r : ℕ) : ℚ :=
  (n.choose r : ℚ) * ((r : ℚ) / (n : ℚ)) ^ r * (((n - r : ℕ) : ℚ) / (n : ℚ)) ^ (n - r)

theorem betaMode_nonneg (n r : ℕ) : 0 ≤ betaMode n r := by
  unfold betaMode
  positivity

theorem betaMode_symm {n r : ℕ} (hr : r ≤ n) :
    betaMode n (n - r) = betaMode n r := by
  unfold betaMode
  have hsub : n - (n - r) = r := Nat.sub_sub_self hr
  have hch : n.choose (n - r) = n.choose r := Nat.choose_symm hr
  rw [hsub, hch]
  ring

theorem betaMode_even_sq_bound (m : ℕ) (hm : 1 ≤ m) :
    betaMode (2 * m) m ^ 2 * (3 * (m : ℚ) + 1) ≤ 1 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf : ((m : ℚ) / ((2 * m : ℕ) : ℚ)) = 1 / 2 := by
    push_cast; field_simp
  have hsub : 2 * m - m = m := by omega
  have hval : betaMode (2 * m) m = ((2 * m).choose m : ℚ) / (4 : ℚ) ^ m := by
    unfold betaMode
    rw [hsub, hhalf, mul_assoc]
    have h4 : ((1 / 2 : ℚ) ^ m) * ((1 / 2 : ℚ) ^ m) = 1 / (4 : ℚ) ^ m := by
      rw [← mul_pow]
      have h14 : (1 / 2 : ℚ) * (1 / 2 : ℚ) = 1 / (4 : ℚ) := by norm_num
      rw [h14, one_div_pow]
    rw [h4]
    ring
  rw [hval]
  have h16_pos : (0 : ℚ) < (16 : ℚ) ^ m := by positivity
  have hcb : (((2 * m).choose m ^ 2 * (3 * m + 1) : ℕ) : ℚ) ≤ ((16 ^ m : ℕ) : ℚ) := by
    exact_mod_cast central_binom_sq_bound m
  have hlhs : (((2 * m).choose m : ℚ) / (4 : ℚ) ^ m) ^ 2 * (3 * (m : ℚ) + 1) =
      (((2 * m).choose m ^ 2 * (3 * m + 1) : ℕ) : ℚ) / (16 : ℚ) ^ m := by
    have h4sq : ((4 : ℚ) ^ m) ^ 2 = (16 : ℚ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    push_cast
    rw [div_pow, h4sq]
    ring
  rw [hlhs, div_le_one h16_pos]
  simpa using hcb

/-- **Theorem 2.2 Step (ii) (Odd-Order Mode Reduction)**:
For all $m \ge 1$, $g_{2m + 1}(m) \le g_{2m}(m)$ because
$g_{2m + 1}(m) / g_{2m}(m) = \bigl(\frac{4m(m + 1)}{(2m + 1)^2}\bigr)^m < 1$. -/
theorem betaMode_odd_le_even (m : ℕ) (hm : 1 ≤ m) :
    betaMode (2 * m + 1) m ≤ betaMode (2 * m) m := by
  have hstep : (2 * m + 1).choose (m + 1) * (m + 1) = (2 * m + 1) * (2 * m).choose m :=
    choose_succ_succ_mul (2 * m) m
  have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    have := Nat.choose_symm_add (a := m) (b := m + 1)
    simpa [Nat.add_assoc, two_mul] using this
  have hch_q : ((2 * m + 1).choose m : ℚ) * (m + 1 : ℚ) =
      (2 * m + 1 : ℚ) * ((2 * m).choose m : ℚ) := by
    rw [hsymm]
    exact_mod_cast hstep
  have hpos_den : (0 : ℚ) < ((2 * m + 1 : ℚ) ^ (2 * m + 1)) * (4 : ℚ) ^ m := by positivity
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf : ((m : ℚ) / ((2 * m : ℕ) : ℚ)) = 1 / 2 := by
    push_cast; field_simp
  have hsub_even : 2 * m - m = m := by omega
  have hsub_odd : 2 * m + 1 - m = m + 1 := by omega
  have heven : betaMode (2 * m) m = ((2 * m).choose m : ℚ) / (4 : ℚ) ^ m := by
    unfold betaMode
    rw [hsub_even, hhalf, mul_assoc]
    have h4 : ((1 / 2 : ℚ) ^ m) * ((1 / 2 : ℚ) ^ m) = 1 / (4 : ℚ) ^ m := by
      rw [← mul_pow]
      have h14 : (1 / 2 : ℚ) * (1 / 2 : ℚ) = 1 / (4 : ℚ) := by norm_num
      rw [h14, one_div_pow]
    rw [h4]; ring
  have hlhs_scaled : betaMode (2 * m + 1) m * (((2 * m + 1 : ℚ) ^ (2 * m + 1)) * (4 : ℚ) ^ m) =
      ((2 * m).choose m : ℚ) * (2 * m + 1 : ℚ) * (4 * (m : ℚ) * (m + 1 : ℚ)) ^ m := by
    unfold betaMode
    rw [hsub_odd]
    have hcast1 : ((2 * m + 1 : ℕ) : ℚ) = 2 * (m : ℚ) + 1 := by push_cast; ring
    have hcast2 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    have hden_ne : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
    have hdiv1 : ((m : ℚ) / (2 * (m : ℚ) + 1)) ^ m * (((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ^ (m + 1) *
        (2 * (m : ℚ) + 1) ^ (2 * m + 1) = (m : ℚ) ^ m * ((m : ℚ) + 1) ^ (m + 1) := by
      rw [div_pow, div_pow, show 2 * m + 1 = m + (m + 1) by omega,
        pow_add (2 * (m : ℚ) + 1) m (m + 1)]
      field_simp
    calc ((2 * m + 1).choose m : ℚ) * ((m : ℚ) / (2 * (m : ℚ) + 1)) ^ m *
            (((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ^ (m + 1) *
            ((2 * (m : ℚ) + 1) ^ (2 * m + 1) * (4 : ℚ) ^ m)
        = ((2 * m + 1).choose m : ℚ) *
            (((m : ℚ) / (2 * (m : ℚ) + 1)) ^ m * (((m : ℚ) + 1) / (2 * (m : ℚ) + 1)) ^ (m + 1) *
              (2 * (m : ℚ) + 1) ^ (2 * m + 1)) * (4 : ℚ) ^ m := by ring
      _ = (((2 * m + 1).choose m : ℚ) * ((m : ℚ) + 1)) *
            ((4 : ℚ) ^ m * (m : ℚ) ^ m * ((m : ℚ) + 1) ^ m) := by
            rw [hdiv1, pow_succ ((m : ℚ) + 1) m]; ring
      _ = ((2 * m).choose m : ℚ) * (2 * (m : ℚ) + 1) * (4 * (m : ℚ) * ((m : ℚ) + 1)) ^ m := by
            rw [hch_q, ← mul_pow, ← mul_pow]; ring
  have hrhs_scaled : betaMode (2 * m) m * (((2 * m + 1 : ℚ) ^ (2 * m + 1)) * (4 : ℚ) ^ m) =
      ((2 * m).choose m : ℚ) * (2 * (m : ℚ) + 1) * ((2 * (m : ℚ) + 1) ^ 2) ^ m := by
    rw [heven]
    have h4ne : (4 : ℚ) ^ m ≠ 0 := by positivity
    have hexp : (2 * (m : ℚ) + 1) ^ (2 * m + 1) =
        (2 * (m : ℚ) + 1) * ((2 * (m : ℚ) + 1) ^ 2) ^ m := by
      rw [pow_succ', pow_mul]
    calc ((2 * m).choose m : ℚ) / (4 : ℚ) ^ m * ((2 * (m : ℚ) + 1) ^ (2 * m + 1) * (4 : ℚ) ^ m)
        = ((2 * m).choose m : ℚ) * (2 * (m : ℚ) + 1) ^ (2 * m + 1) := by field_simp
      _ = ((2 * m).choose m : ℚ) * (2 * (m : ℚ) + 1) * ((2 * (m : ℚ) + 1) ^ 2) ^ m := by
          rw [hexp]; ring
  have hpow_le : (4 * (m : ℚ) * ((m : ℚ) + 1)) ^ m ≤ ((2 * (m : ℚ) + 1) ^ 2) ^ m := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [show (2 * (m : ℚ) + 1) ^ 2 - 4 * (m : ℚ) * ((m : ℚ) + 1) = 1 by ring]
  have hscaled_le : betaMode (2 * m + 1) m * (((2 * m + 1 : ℚ) ^ (2 * m + 1)) * (4 : ℚ) ^ m) ≤
      betaMode (2 * m) m * (((2 * m + 1 : ℚ) ^ (2 * m + 1)) * (4 : ℚ) ^ m) := by
    rw [hlhs_scaled, hrhs_scaled]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact le_of_mul_le_mul_right hscaled_le hpos_den

/-- Unified midpoint squared bound $g_n(\lfloor n / 2 \rfloor)^2 (3 \lfloor n / 2 \rfloor + 1) \le 1$
for all $n \ge 2$ (both even and odd). -/
theorem betaMode_mid_sq_bound (n : ℕ) (hn : 2 ≤ n) :
    betaMode n (n / 2) ^ 2 * (3 * ((n / 2 : ℕ) : ℚ) + 1) ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    exact betaMode_even_sq_bound k (by omega)
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hle := betaMode_odd_le_even k (by omega)
    have hnn := betaMode_nonneg (2 * k + 1) k
    have hsq : betaMode (2 * k + 1) k ^ 2 ≤ betaMode (2 * k) k ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    have h3pos : (0 : ℚ) ≤ 3 * (k : ℚ) + 1 := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right hsq h3pos) (betaMode_even_sq_bound k (by omega))

/-- Elementary Bernoulli inequality $(1 + x)^n \ge 1 + n x$ on $\mathbb{Q}$ for $x \ge -1$. -/
theorem bernoulli_rat {x : ℚ} (hx : -1 ≤ x) (n : ℕ) :
    1 + (n : ℚ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + (m : ℚ) * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (m : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
    push_cast
    nlinarith

theorem one_add_inv_pow_mono {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℚ)) ^ k ≤ (1 + 1 / (k + 1 : ℚ)) ^ (k + 1) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by linarith
  have hbase_pos : (0 : ℚ) < 1 + 1 / (k : ℚ) := by positivity
  let z : ℚ := -1 / ((k : ℚ) + 1) ^ 2
  have hz_ge : -1 ≤ z := by
    change (-1 : ℚ) ≤ (-1 : ℚ) / ((k : ℚ) + 1) ^ 2
    have hpos_sq : (0 : ℚ) < ((k : ℚ) + 1) ^ 2 := by positivity
    rw [le_div_iff₀ hpos_sq]
    nlinarith
  have hbern := bernoulli_rat hz_ge (k + 1)
  have hratio : (1 + 1 / ((k : ℚ) + 1)) / (1 + 1 / (k : ℚ)) = 1 + z := by
    dsimp [z]
    field_simp
    ring
  have hlhs_bern : 1 + ((k + 1 : ℕ) : ℚ) * z = (k : ℚ) / ((k : ℚ) + 1) := by
    dsimp [z]
    push_cast
    field_simp
    ring
  rw [ ← hratio, hlhs_bern, div_pow] at hbern
  have hpos_den : (0 : ℚ) < (1 + 1 / (k : ℚ)) ^ (k + 1) := pow_pos hbase_pos (k + 1)
  have hmul := (le_div_iff₀ hpos_den).mp hbern
  have hprod : (k : ℚ) / ((k : ℚ) + 1) * (1 + 1 / (k : ℚ)) ^ (k + 1) =
      (1 + 1 / (k : ℚ)) ^ k := by
    rw [pow_succ']
    have hcancel : (k : ℚ) / ((k : ℚ) + 1) * (1 + 1 / (k : ℚ)) = 1 := by
      field_simp
    calc (k : ℚ) / ((k : ℚ) + 1) * ((1 + 1 / (k : ℚ)) * (1 + 1 / (k : ℚ)) ^ k)
        = ((k : ℚ) / ((k : ℚ) + 1) * (1 + 1 / (k : ℚ))) * (1 + 1 / (k : ℚ)) ^ k := by ring
      _ = (1 + 1 / (k : ℚ)) ^ k := by rw [hcancel, one_mul]
  rw [hprod] at hmul
  simpa using hmul

theorem one_add_inv_pow_succ_anti {j : ℕ} (hj : 1 ≤ j) :
    (1 + 1 / (j + 1 : ℚ)) ^ (j + 2) ≤ (1 + 1 / (j : ℚ)) ^ (j + 1) := by
  have hj_pos : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
  have hj2_pos : (0 : ℚ) < (j : ℚ) + 2 := by linarith
  have hbase_pos : (0 : ℚ) < 1 + 1 / ((j : ℚ) + 1) := by positivity
  let z : ℚ := 1 / ((j : ℚ) * ((j : ℚ) + 2))
  have hz_ge : -1 ≤ z := by dsimp [z]; linarith [show (0 : ℚ) < 1 / ((j : ℚ) * ((j : ℚ) + 2)) by positivity]
  have hbern := bernoulli_rat hz_ge (j + 2)
  have hratio : (1 + 1 / (j : ℚ)) / (1 + 1 / ((j : ℚ) + 1)) = 1 + z := by
    dsimp [z]
    field_simp
    ring
  have hlhs_bern : 1 + ((j + 2 : ℕ) : ℚ) * z = 1 + 1 / (j : ℚ) := by
    dsimp [z]
    push_cast
    field_simp
  rw [← hratio, hlhs_bern, div_pow] at hbern
  have hpos_den : (0 : ℚ) < (1 + 1 / ((j : ℚ) + 1)) ^ (j + 2) := pow_pos hbase_pos (j + 2)
  have hmul := (le_div_iff₀ hpos_den).mp hbern
  rw [pow_succ' (1 + 1 / (j : ℚ)) (j + 1)] at hmul
  have h1j_pos : (0 : ℚ) < 1 + 1 / (j : ℚ) := by positivity
  exact le_of_mul_le_mul_left hmul h1j_pos

/-- **Euler Sandwich Inequality**: $(1 + \frac{1}{k})^k < (1 + \frac{1}{j})^{j + 1}$ for all $k, j \ge 1$. -/
theorem one_add_inv_pow_lt_succ {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (1 + 1 / (k : ℚ)) ^ k < (1 + 1 / (j : ℚ)) ^ (j + 1) := by
  have hmono_iter : ∀ d : ℕ, (1 + 1 / (k : ℚ)) ^ k ≤ (1 + 1 / ((k + d : ℕ) : ℚ)) ^ (k + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans ih ?_
      have hstep := one_add_inv_pow_mono (k := k + d) (by omega)
      convert hstep using 2
      push_cast; ring
  have hanti_iter : ∀ d : ℕ, (1 + 1 / ((j + d : ℕ) : ℚ)) ^ (j + d + 1) ≤ (1 + 1 / (j : ℚ)) ^ (j + 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      refine le_trans ?_ ih
      have hstep := one_add_inv_pow_succ_anti (j := j + d) (by omega)
      convert hstep using 2
      push_cast; ring
  let M := max k j
  have hM_pos : 1 ≤ M := le_trans hk (le_max_left k j)
  have h1 : (1 + 1 / (k : ℚ)) ^ k ≤ (1 + 1 / (M : ℚ)) ^ M := by
    have hkM : k + (M - k) = M := Nat.add_sub_of_le (le_max_left k j)
    simpa [hkM] using hmono_iter (M - k)
  have h2 : (1 + 1 / (M : ℚ)) ^ M < (1 + 1 / (M : ℚ)) ^ (M + 1) := by
    rw [pow_succ]
    have hMp : (0 : ℚ) < (1 + 1 / (M : ℚ)) ^ M := by
      have : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
      positivity
    have hgt1 : (1 : ℚ) < 1 + 1 / (M : ℚ) := by
      have : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
      linarith [one_div_pos.mpr this]
    nlinarith
  have h3 : (1 + 1 / (M : ℚ)) ^ (M + 1) ≤ (1 + 1 / (j : ℚ)) ^ (j + 1) := by
    have hjM : j + (M - j) = M := Nat.add_sub_of_le (le_max_right k j)
    simpa [hjM] using hanti_iter (M - j)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

/-- **Off-Center Beta-Mode Ratio (`Theorem 2.2` Step (iii))**:
For $2 \le r$ and $2 r \le n$, $(r - 1) \, g_n(r - 1) \le r \, g_n(r)$. -/
theorem betaMode_step_ratio {n r : ℕ} (hr2 : 2 ≤ r) (hrn : 2 * r ≤ n) :
    ((r - 1 : ℕ) : ℚ) * betaMode n (r - 1) ≤ (r : ℚ) * betaMode n r := by
  have hn_pos : (0 : ℚ) < (n : ℚ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  -- Cross-multiply by `n ^ n` to eliminate divisions inside `betaMode`:
  have hscale : ∀ k : ℕ, k ≤ n →
      betaMode n k * (n : ℚ) ^ n =
        (n.choose k : ℚ) * (k : ℚ) ^ k * ((n - k : ℕ) : ℚ) ^ (n - k) := by
    intro k hk
    unfold betaMode
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (n : ℚ) ^ n = (n : ℚ) ^ k * (n : ℚ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [div_pow, div_pow, hexp]
    field_simp
  have hch_id : n.choose (r - 1) * (n - (r - 1)) = n.choose r * r := by
    have hr_eq : (r - 1) + 1 = r := by omega
    have h := Nat.choose_succ_right_eq n (r - 1)
    rw [hr_eq] at h
    exact h.symm
  have hch_q : ((n.choose (r - 1) : ℚ) * ((n - (r - 1) : ℕ) : ℚ)) =
      (n.choose r : ℚ) * (r : ℚ) := by exact_mod_cast hch_id
  -- Euler sandwich gives `((n - r + 1) / (n - r)) ^ (n - r) ≤ (r / (r - 1)) ^ r`,
  -- i.e. `(r - 1) ^ r * (n - r + 1) ^ (n - r) ≤ r ^ r * (n - r) ^ (n - r)`!
  have heuler := one_add_inv_pow_lt_succ (k := n - r) (j := r - 1) (by omega) (by omega)
  have h1 : (1 + 1 / ((n - r : ℕ) : ℚ)) = ((n - (r - 1) : ℕ) : ℚ) / ((n - r : ℕ) : ℚ) := by
    have hnr_pos : (0 : ℚ) < ((n - r : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hsub1 : ((n - (r - 1) : ℕ) : ℚ) = ((n - r : ℕ) : ℚ) + 1 := by
      have : n - (r - 1) = (n - r) + 1 := by omega
      exact_mod_cast this
    rw [hsub1]; field_simp
  have h2 : (1 + 1 / ((r - 1 : ℕ) : ℚ)) = (r : ℚ) / ((r - 1 : ℕ) : ℚ) := by
    have hr1_pos : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hadd1 : (r : ℚ) = ((r - 1 : ℕ) : ℚ) + 1 := by
      have : r = (r - 1) + 1 := by omega
      exact_mod_cast this
    rw [hadd1]; field_simp
  have hr_exp : (r - 1) + 1 = r := by omega
  rw [h1, h2, hr_exp, div_pow, div_pow] at heuler
  have hpos1 : (0 : ℚ) < ((n - r : ℕ) : ℚ) ^ (n - r) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hpos2 : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) ^ r :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hpow_cross : ((r - 1 : ℕ) : ℚ) ^ r * ((n - (r - 1) : ℕ) : ℚ) ^ (n - r) ≤
      (r : ℚ) ^ r * ((n - r : ℕ) : ℚ) ^ (n - r) := by
    have hlt := (div_lt_div_iff₀ hpos1 hpos2).mp heuler
    linarith
  have hlhs : (((r - 1 : ℕ) : ℚ) * betaMode n (r - 1)) * (n : ℚ) ^ n =
      ((n.choose r : ℚ) * (r : ℚ)) * (((r - 1 : ℕ) : ℚ) ^ r * ((n - (r - 1) : ℕ) : ℚ) ^ (n - r)) := by
    rw [mul_assoc, hscale (r - 1) (by omega)]
    have hexp_nr : n - (r - 1) = (n - r) + 1 := by omega
    conv_lhs =>
      rw [show ((r - 1 : ℕ) : ℚ) * ((n.choose (r - 1) : ℚ) * ((r - 1 : ℕ) : ℚ) ^ (r - 1) *
          ((n - (r - 1) : ℕ) : ℚ) ^ (n - (r - 1))) =
        ((n.choose (r - 1) : ℚ) * ((n - (r - 1) : ℕ) : ℚ) ^ (n - (r - 1))) *
          (((r - 1 : ℕ) : ℚ) * ((r - 1 : ℕ) : ℚ) ^ (r - 1)) by ring]
    rw [← pow_succ' ((r - 1 : ℕ) : ℚ) (r - 1), hr_exp]
    conv_lhs => rw [show n - (r - 1) = (n - r) + 1 from hexp_nr]
    rw [pow_succ ((n - r + 1 : ℕ) : ℚ) (n - r)]
    have hcast_eq : ((n - r + 1 : ℕ) : ℚ) = ((n - (r - 1) : ℕ) : ℚ) := by
      exact_mod_cast hexp_nr.symm
    rw [hcast_eq]
    calc ((n.choose (r - 1) : ℚ) * (((n - (r - 1) : ℕ) : ℚ) ^ (n - r) * ((n - (r - 1) : ℕ) : ℚ))) *
            ((r - 1 : ℕ) : ℚ) ^ r
        = ((n.choose (r - 1) : ℚ) * ((n - (r - 1) : ℕ) : ℚ)) *
            (((r - 1 : ℕ) : ℚ) ^ r * ((n - (r - 1) : ℕ) : ℚ) ^ (n - r)) := by ring
      _ = ((n.choose r : ℚ) * (r : ℚ)) *
            (((r - 1 : ℕ) : ℚ) ^ r * ((n - (r - 1) : ℕ) : ℚ) ^ (n - r)) := by rw [hch_q]
  have hrhs : ((r : ℚ) * betaMode n r) * (n : ℚ) ^ n =
      ((n.choose r : ℚ) * (r : ℚ)) * ((r : ℚ) ^ r * ((n - r : ℕ) : ℚ) ^ (n - r)) := by
    rw [mul_assoc, hscale r (by omega)]; ring
  have hscaled_le : (((r - 1 : ℕ) : ℚ) * betaMode n (r - 1)) * (n : ℚ) ^ n ≤
      ((r : ℚ) * betaMode n r) * (n : ℚ) ^ n := by
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hpow_cross (by positivity)
  exact le_of_mul_le_mul_right hscaled_le hn_pos

/-- Telescoping `betaMode_step_ratio` across any lower index $1 \le r \le \lfloor n / 2 \rfloor$:
$r \, g_n(r) \le \lfloor n / 2 \rfloor \, g_n(\lfloor n / 2 \rfloor)$. -/
theorem betaMode_telescope_le_mid {n r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ n / 2) :
    (r : ℚ) * betaMode n r ≤ ((n / 2 : ℕ) : ℚ) * betaMode n (n / 2) := by
  have hiter : ∀ d : ℕ, d < n / 2 →
      ((n / 2 - d : ℕ) : ℚ) * betaMode n (n / 2 - d) ≤
        ((n / 2 : ℕ) : ℚ) * betaMode n (n / 2) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hstep := betaMode_step_ratio (n := n) (r := n / 2 - d) (by omega) (by omega)
      have hsub : n / 2 - d - 1 = n / 2 - (d + 1) := by omega
      rw [hsub] at hstep
      exact le_trans hstep (ih (by omega))
  have h := hiter (n / 2 - r) (by omega)
  have hr_eq : n / 2 - (n / 2 - r) = r := by omega
  rwa [hr_eq] at h

/-- **3-Step Off-Center Window Bound (`Theorem 2.2` Step (iii))**:
For all $n \ge 8$ and all $r$ with $\lfloor n / 2 \rfloor - 3 \le r$ and
$n - r \ge \lfloor n / 2 \rfloor - 3$,
$(\lfloor n / 2 \rfloor - 3) \, g_n(r) \le \lfloor n / 2 \rfloor \, g_n(\lfloor n / 2 \rfloor)$. -/
theorem betaMode_window_le {n r : ℕ} (hn : 8 ≤ n)
    (hr_lo : n / 2 - 3 ≤ r) (hr_hi : n / 2 - 3 ≤ n - r) (hr_le_n : r ≤ n) :
    ((n / 2 - 3 : ℕ) : ℚ) * betaMode n r ≤ ((n / 2 : ℕ) : ℚ) * betaMode n (n / 2) := by
  by_cases hrm : r ≤ n / 2
  · have h1 : ((n / 2 - 3 : ℕ) : ℚ) * betaMode n r ≤ (r : ℚ) * betaMode n r :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lo) (betaMode_nonneg n r)
    exact le_trans h1 (betaMode_telescope_le_mid (by omega) hrm)
  · have hnr_le : n - r ≤ n / 2 := by omega
    rw [← betaMode_symm hr_le_n]
    have h1 : ((n / 2 - 3 : ℕ) : ℚ) * betaMode n (n - r) ≤ ((n - r : ℕ) : ℚ) * betaMode n (n - r) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_hi) (betaMode_nonneg n (n - r))
    exact le_trans h1 (betaMode_telescope_le_mid (by omega) hnr_le)

/-- Exact constant check $70^2 = 4900 < 7371 = 81 \times 91$ closing `Theorem 2.2` Step (iv) for $a \ge 61$. -/
theorem beta_analytic_constant_4900_lt_7371 : 70 ^ 2 < 81 * 91 ∧ 70 ^ 2 = 4900 ∧ 81 * 91 = 7371 := by
  norm_num

/-- **Analytic $a \ge 61$ Beta-Mode Bound (`Theorem 2.2` Step (iv))**:
For all $a \ge 61$, $b \ge a$, and $r$ in the mid-rank window of $n = a - 1$,
$7 a \, g_{a - 1}(r) < b + 1$. -/
theorem analytic_beta_mode_bound_ge_61 {a b r : ℕ}
    (ha : 61 ≤ a) (hab : a ≤ b)
    (hr_lo : (a - 1) / 2 - 3 ≤ r) (hr_hi : (a - 1) / 2 - 3 ≤ (a - 1) - r)
    (hr_le : r ≤ a - 1) :
    7 * (a : ℚ) * betaMode (a - 1) r < (b + 1 : ℚ) := by
  let n := a - 1
  let m := n / 2
  have hn8 : 8 ≤ n := by dsimp [n]; omega
  have hm30 : 30 ≤ m := by dsimp [m, n]; omega
  have hwin := betaMode_window_le (n := n) (r := r) hn8 hr_lo hr_hi hr_le
  have hmid := betaMode_mid_sq_bound n (by omega)
  change ((m - 3 : ℕ) : ℚ) * betaMode n r ≤ (m : ℚ) * betaMode n m at hwin
  change betaMode n m ^ 2 * (3 * (m : ℚ) + 1) ≤ 1 at hmid
  have hm3_pos : (0 : ℚ) < ((m - 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h3m_pos : (0 : ℚ) < 3 * (m : ℚ) + 1 := by positivity
  -- Bound `(7 * a * betaMode n r) ^ 2 < (a + 1) ^ 2 ≤ (b + 1) ^ 2`:
  -- Multiply by `(m - 3) ^ 2 * (3m + 1)`:
  have hsq_win : ((m - 3 : ℕ) : ℚ) ^ 2 * betaMode n r ^ 2 ≤
      (m : ℚ) ^ 2 * betaMode n m ^ 2 := by
    have hnn : 0 ≤ ((m - 3 : ℕ) : ℚ) * betaMode n r :=
      mul_nonneg (le_of_lt hm3_pos) (betaMode_nonneg n r)
    calc ((m - 3 : ℕ) : ℚ) ^ 2 * betaMode n r ^ 2
        = (((m - 3 : ℕ) : ℚ) * betaMode n r) ^ 2 := by ring
      _ ≤ ((m : ℚ) * betaMode n m) ^ 2 := pow_le_pow_left₀ hnn hwin 2
      _ = (m : ℚ) ^ 2 * betaMode n m ^ 2 := by ring
  -- Key integer inequality: `49 * m ^ 2 < (m - 3) ^ 2 * (3 * m + 1)` for all `m ≥ 30`!
  -- Check at m = 30: `49 * 900 = 44100 < 729 * 91 = 66339` (i.e. `4900 < 7371`, `44100 / 9 = 4900 < 7371 = 66339 / 9`!)!
  have hpoly_nat : 49 * m ^ 2 < (m - 3) ^ 2 * (3 * m + 1) := by
    let d := m - 30
    have hm_eq : m = d + 30 := by dsimp [d]; omega
    have hgoal : 49 * (d + 30) ^ 2 < (d + 27) ^ 2 * (3 * (d + 30) + 1) := by nlinarith
    have hm3 : d + 30 - 3 = d + 27 := by omega
    change 49 * m ^ 2 < (m - 3) ^ 2 * (3 * m + 1)
    rw [hm_eq, hm3]
    exact hgoal
  have hpoly_q : 49 * (m : ℚ) ^ 2 < ((m - 3 : ℕ) : ℚ) ^ 2 * (3 * (m : ℚ) + 1) := by
    exact_mod_cast hpoly_nat
  have hab_sq : (a : ℚ) ^ 2 ≤ (b + 1 : ℚ) ^ 2 := by
    have : (a : ℚ) ≤ (b + 1 : ℚ) := by
      have : a ≤ b + 1 := by omega
      exact_mod_cast this
    exact pow_le_pow_left₀ (Nat.cast_nonneg a) this 2
  have hmain_sq : (7 * (a : ℚ) * betaMode n r) ^ 2 * (((m - 3 : ℕ) : ℚ) ^ 2 * (3 * (m : ℚ) + 1)) <
      (b + 1 : ℚ) ^ 2 * (((m - 3 : ℕ) : ℚ) ^ 2 * (3 * (m : ℚ) + 1)) := by
    have ha_pos : (0 : ℚ) < (a : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    calc (7 * (a : ℚ) * betaMode n r) ^ 2 * (((m - 3 : ℕ) : ℚ) ^ 2 * (3 * (m : ℚ) + 1))
        = 49 * (a : ℚ) ^ 2 * (((m - 3 : ℕ) : ℚ) ^ 2 * betaMode n r ^ 2) * (3 * (m : ℚ) + 1) := by ring
      _ ≤ 49 * (a : ℚ) ^ 2 * ((m : ℚ) ^ 2 * betaMode n m ^ 2) * (3 * (m : ℚ) + 1) := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hsq_win (by positivity)
          · exact le_of_lt h3m_pos
      _ = 49 * (a : ℚ) ^ 2 * (m : ℚ) ^ 2 * (betaMode n m ^ 2 * (3 * (m : ℚ) + 1)) := by ring
      _ ≤ 49 * (a : ℚ) ^ 2 * (m : ℚ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = (a : ℚ) ^ 2 * (49 * (m : ℚ) ^ 2) := by ring
      _ < (a : ℚ) ^ 2 * (((m - 3 : ℕ) : ℚ) ^ 2 * (3 * (m : ℚ) + 1)) :=
          mul_lt_mul_of_pos_left hpoly_q ha_pos
      _ ≤ (b + 1 : ℚ) ^ 2 * (((m - 3 : ℕ) : ℚ) ^ 2 * (3 * (m : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_right hab_sq (by positivity)
  have hsq_lt : (7 * (a : ℚ) * betaMode n r) ^ 2 < (b + 1 : ℚ) ^ 2 :=
    lt_of_mul_lt_mul_right hmain_sq (by positivity)
  by_contra hge
  have hge' : (b + 1 : ℚ) ≤ 7 * (a : ℚ) * betaMode n r := le_of_not_gt hge
  have hb_pos : (0 : ℚ) ≤ (b + 1 : ℚ) := by positivity
  have hsq_ge : (b + 1 : ℚ) ^ 2 ≤ (7 * (a : ℚ) * betaMode n r) ^ 2 :=
    pow_le_pow_left₀ hb_pos hge' 2
  linarith

/-- $n$-th row of Pascal's triangle for fast pure-kernel Stage I verification (`4 ≤ a ≤ 60`). -/
def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let r := pascalRow n
    List.zipWith (· + ·) (0 :: r) (r ++ [0])

theorem length_pascalRow (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [pascalRow, ih]

theorem pascalRow_getD_eq_choose : ∀ (n k : ℕ), (pascalRow n).getD k 0 = n.choose k
  | 0, 0 => rfl
  | 0, k + 1 => by simp [pascalRow]
  | n + 1, 0 => by
    simp only [pascalRow, Nat.choose_zero_right]
    cases h : pascalRow n with
    | nil =>
      have hl := length_pascalRow n
      rw [h] at hl; simp at hl
    | cons hd tl =>
      have h0 : hd = n.choose 0 := by
        have := pascalRow_getD_eq_choose n 0
        simpa [h] using this
      simp [h0]
  | n + 1, k + 1 => by
    rw [Nat.choose_succ_succ]
    -- Prove `(List.zipWith (· + ·) l1 l2).getD idx 0 = l1.getD idx 0 + l2.getD idx 0` when `l1.length = l2.length`!
    have hzip : ∀ (l₁ l₂ : List ℕ) (idx : ℕ), l₁.length = l₂.length →
        (List.zipWith (· + ·) l₁ l₂).getD idx 0 = l₁.getD idx 0 + l₂.getD idx 0 := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ idx hl
        cases l₂ with
        | nil => simp
        | cons _ _ => simp at hl
      | cons x₁ t₁ ih1 =>
        intro l₂ idx hl
        cases l₂ with
        | nil => simp at hl
        | cons x₂ t₂ =>
          cases idx with
          | zero => simp
          | succ j =>
            simp only [List.zipWith_cons_cons, List.getD_cons_succ]
            exact ih1 t₂ j (Nat.succ.inj hl)
    have hlen : (0 :: pascalRow n).length = (pascalRow n ++ [0]).length := by
      simp [length_pascalRow]
    have happ : ∀ (l : List ℕ) (idx : ℕ),
        (l ++ [0]).getD idx 0 = l.getD idx 0 := by
      intro l
      induction l with
      | nil =>
        intro idx; cases idx <;> simp
      | cons hd tl iht =>
        intro idx
        cases idx with
        | zero => simp
        | succ j => simpa using iht j
    simp only [pascalRow]
    rw [hzip _ _ (k + 1) hlen, List.getD_cons_succ, happ,
      pascalRow_getD_eq_choose n k, pascalRow_getD_eq_choose n (k + 1)]

/-- Pure-kernel `Bool` verifier of Stage I (`4 ≤ a ≤ 60`, `b_min = max a 31`) across all mid-window ranks. -/
def stage1BetaCheck : Bool :=
  (List.range 57).all fun idx =>
    let a := idx + 4
    let bMin := max a 31
    let mid := (a + 1) / 2
    let lo := max 2 (mid - 2)
    let hi := min (a - 1) (mid + 2)
    let row := pascalRow (a - 1)
    (List.range (hi + 1 - lo)).all fun d =>
      let i := lo + d
      let c := row.getD (i - 1) 0
      7 * a * c * ((i - 1) ^ (i - 1)) * ((a - i) ^ (a - i)) ≤
        (bMin + 1) * ((a - 1) ^ (a - 1))

theorem stage1BetaCheck_true : stage1BetaCheck = true := by decide

/-- **Stage I Exact Integer & Rational Verification (`4 ≤ a ≤ 60`, `b ≥ max a 31`)**:
Every $4 \le a \le 60$, $b \ge \max(a, 31)$, and mid-window rank $i$ satisfies
$7 a \binom{a - 1}{i - 1} (i - 1)^{i - 1} (a - i)^{a - i} \le (b + 1) (a - 1)^{a - 1}$ and
$7 a \, g_{a - 1}(i - 1) \le b + 1$. -/
theorem stage1_beta_mode_bound_4_to_60 {a b i : ℕ}
    (ha_lo : 4 ≤ a) (ha_hi : a ≤ 60) (hb : max a 31 ≤ b)
    (hi_lo : max 2 ((a + 1) / 2 - 2) ≤ i)
    (hi_hi : i ≤ min (a - 1) ((a + 1) / 2 + 2)) :
    7 * a * (a - 1).choose (i - 1) * (i - 1) ^ (i - 1) * (a - i) ^ (a - i) ≤
      (b + 1) * (a - 1) ^ (a - 1) ∧
    7 * (a : ℚ) * betaMode (a - 1) (i - 1) ≤ (b + 1 : ℚ) := by
  have hchk := stage1BetaCheck_true
  unfold stage1BetaCheck at hchk
  rw [List.all_eq_true] at hchk
  have hidx_mem : a - 4 ∈ List.range 57 := List.mem_range.mpr (by omega)
  have ha_sub : (a - 4) + 4 = a := by omega
  have hinner := hchk (a - 4) hidx_mem
  simp only [ha_sub, List.all_eq_true, decide_eq_true_eq] at hinner
  let lo := max 2 ((a + 1) / 2 - 2)
  let hi := min (a - 1) ((a + 1) / 2 + 2)
  have hd_mem : i - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by dsimp [lo, hi]; omega)
  have hi_eq : lo + (i - lo) = i := by dsimp [lo]; omega
  have hineq := hinner (i - lo) hd_mem
  rw [hi_eq, pascalRow_getD_eq_choose (a - 1) (i - 1)] at hineq
  have hnat : 7 * a * (a - 1).choose (i - 1) * (i - 1) ^ (i - 1) * (a - i) ^ (a - i) ≤
      (b + 1) * (a - 1) ^ (a - 1) :=
    le_trans hineq (Nat.mul_le_mul_right _ (by omega))
  refine ⟨hnat, ?_⟩
  have hpos_den : (0 : ℚ) < ((a - 1 : ℕ) : ℚ) ^ (a - 1) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  have hi_ge2 : 2 ≤ i := le_trans (le_max_left _ _) hi_lo
  have hi_le_a1 : i ≤ a - 1 := le_trans hi_hi (min_le_left _ _)
  have hsub_ai : (a - 1) - (i - 1) = a - i := by omega
  have hscale : 7 * (a : ℚ) * betaMode (a - 1) (i - 1) * ((a - 1 : ℕ) : ℚ) ^ (a - 1) =
      ((7 * a * (a - 1).choose (i - 1) * (i - 1) ^ (i - 1) * (a - i) ^ (a - i) : ℕ) : ℚ) := by
    unfold betaMode
    have hne : ((a - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub_ai, div_pow, div_pow,
      show a - 1 = (i - 1) + (a - i) by omega,
      pow_add (((i - 1) + (a - i) : ℕ) : ℚ) (i - 1) (a - i)]
    have hcast_eq : (((i - 1) + (a - i) : ℕ) : ℚ) = ((a - 1 : ℕ) : ℚ) := by
      congr 1; omega
    rw [hcast_eq]
    push_cast
    field_simp
  have hq : ((7 * a * (a - 1).choose (i - 1) * (i - 1) ^ (i - 1) * (a - i) ^ (a - i) : ℕ) : ℚ) ≤
      (((b + 1) * (a - 1) ^ (a - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [← hscale] at hq
  have hrhs_q : (((b + 1) * (a - 1) ^ (a - 1) : ℕ) : ℚ) =
      (b + 1 : ℚ) * ((a - 1 : ℕ) : ℚ) ^ (a - 1) := by push_cast; ring
  rw [hrhs_q] at hq
  exact le_of_mul_le_mul_right hq hpos_den

/-- **Unified All-$a \ge 4$, All-$b \ge \max(a, 31)$ Beta-Mode Bound (`Theorem 2.2`)**:
Combines exact integer verification on $4 \le a \le 60$ with the analytic central-binomial +
Euler-Bernoulli bound on $a \ge 61$. -/
theorem all_a_ge_4_beta_mode_bound {a b i : ℕ}
    (ha : 4 ≤ a) (hb : max a 31 ≤ b)
    (hi_lo : max 2 ((a + 1) / 2 - 2) ≤ i)
    (hi_hi : i ≤ min (a - 1) ((a + 1) / 2 + 2)) :
    7 * (a : ℚ) * betaMode (a - 1) (i - 1) ≤ (b + 1 : ℚ) := by
  by_cases ha60 : a ≤ 60
  · exact (stage1_beta_mode_bound_4_to_60 ha ha60 hb hi_lo hi_hi).2
  · have ha61 : 61 ≤ a := by omega
    have hab : a ≤ b := le_trans (le_max_left a 31) hb
    have hlo1 : (a - 1) / 2 - 3 ≤ i - 1 := by
      have : (a + 1) / 2 - 2 ≤ i := le_trans (le_max_right _ _) hi_lo
      omega
    have hhi1 : (a - 1) / 2 - 3 ≤ (a - 1) - (i - 1) := by
      have : i ≤ (a + 1) / 2 + 2 := le_trans hi_hi (min_le_right _ _)
      omega
    have hle1 : i - 1 ≤ a - 1 := by
      have : i ≤ a - 1 := le_trans hi_hi (min_le_left _ _)
      omega
    exact le_of_lt (analytic_beta_mode_bound_ge_61 ha61 hab hlo1 hhi1 hle1)

/-- **Base Case $a = 1$ (`Theorem 2.2` Singleton + $\mathcal{T}$ Height Gap)**:
When $|h - \frac{b + 1}{2}| \le \frac{5}{6}$:
1. For all $b \ge 7$, $\min(\frac{h}{b + 1}, 1 - \frac{h}{b + 1}) \ge \frac{19}{48} > \frac{8}{21}$;
2. At $b = 6$, $\min(\frac{h}{7}, 1 - \frac{h}{7}) \ge \frac{8}{21}$, with equality at $h = \frac{8}{3}$
   and $h = \frac{13}{3}$ (attained by $(T \oplus T) + \mathbf{1}$). -/
theorem case_a1_singleton_gap_bound :
    (∀ (b : ℕ) (h : ℚ), 7 ≤ b → |h - (b + 1 : ℚ) / 2| ≤ 5 / 6 →
      (8 : ℚ) / 21 < (19 : ℚ) / 48 ∧
      (19 : ℚ) / 48 ≤ min (h / (b + 1 : ℚ)) (1 - h / (b + 1 : ℚ))) ∧
    (∀ (h : ℚ), |h - 7 / 2| ≤ 5 / 6 →
      (8 : ℚ) / 21 ≤ min (h / 7) (1 - h / 7)) := by
  refine ⟨fun b h hb hgap => ?_, fun h hgap => ?_⟩
  · refine ⟨by norm_num, ?_⟩
    rw [abs_le] at hgap
    have hb8 : (8 : ℚ) ≤ (b + 1 : ℚ) := by
      have : 8 ≤ b + 1 := by omega
      exact_mod_cast this
    have hb_pos : (0 : ℚ) < (b + 1 : ℚ) := by linarith
    -- `h / (b + 1) ≥ 1 / 2 - 5 / (6 * (b + 1)) ≥ 1 / 2 - 5 / 48 = 19 / 48`
    rw [le_min_iff]
    constructor
    · rw [le_div_iff₀ hb_pos]; linarith
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hb_pos]; linarith
  · rw [abs_le] at hgap
    rw [le_min_iff]
    constructor <;> linarith

/-- **Base Cases $a = 2, 3$ (`Theorem 2.2` Shuffle Step Bounds)**:
- At $a = 2$, $\frac{2(b + 1 - j)}{(b + 1)(b + 2)} < \frac{1}{7}$ for all $b \ge 13$ and $0 \le j \le b$;
- At $a = 3$, $\frac{6(j + 1)(b + 1 - j)}{(b + 1)(b + 2)(b + 3)} < \frac{1}{7}$ for all $b \ge 10$ and $0 \le j \le b$. -/
theorem case_a2_a3_chain_step_bounds :
    (∀ b j : ℕ, 13 ≤ b → j ≤ b →
      2 * (b + 1 - j) * 7 < (b + 1) * (b + 2)) ∧
    (∀ b j : ℕ, 10 ≤ b → j ≤ b →
      6 * (j + 1) * (b + 1 - j) * 7 < (b + 1) * (b + 2) * (b + 3)) := by
  refine ⟨fun b j hb hj => by
    have hsub : b + 1 - j ≤ b + 1 := Nat.sub_le _ _
    nlinarith, fun b j hb hj => ?_⟩
  -- AM-GM: `4 * (j + 1) * (b + 1 - j) ≤ (b + 2) ^ 2` since `(b + 2)^2 - 4(j+1)(b+1-j) = (b - 2j)^2 ≥ 0`!
  have hamgm : 4 * (j + 1) * (b + 1 - j) ≤ (b + 2) ^ 2 := by
    have hj1 : j ≤ b + 1 := by omega
    zify [hj1]
    have hsq : (0 : ℤ) ≤ ((b : ℤ) - 2 * (j : ℤ)) ^ 2 := sq_nonneg _
    linarith
  -- Multiply desired inequality by 4: `168 * (j+1)*(b+1-j) ≤ 42 * (b+2)^2 < 4 * (b+1)*(b+2)*(b+3)` for `b ≥ 10`!
  have hlin : 42 * (b + 2) ^ 2 < 4 * ((b + 1) * (b + 2) * (b + 3)) := by
    let d := b - 10
    have hb_eq : b = d + 10 := by dsimp [d]; omega
    rw [hb_eq]
    nlinarith
  nlinarith

end BetaModeInequalityChain

end PosetBalance


