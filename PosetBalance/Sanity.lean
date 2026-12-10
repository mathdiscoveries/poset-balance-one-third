/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Kernel-Checked Sanity Tests, Non-Vacuity Witnesses, and Negative Mutations

Every test in this file is a named `theorem` with zero `sorry` and zero `native_decide`:
1. Canonical `∃ ..., True` non-vacuity witnesses for all parameterized `Challenge.lean` theorems.
   Of the four external theorem-parameter declarations registered in `fidelity.json`, two are
   cited external-literature declarations (`KahnSaksRangeBound`, stripped rather than calibrated,
   and `ACPPOrderPolytopeHyp`, stripped in the registered cited-stripped witnesses for
   `acpp_canopy_cond_height_loss`, `acpp_canopy_antichain_pair_transfer`,
   `acpp_large_width_canopy_lower_bound`, `global_bft_tower_conditional_assembly`, and
   `global_base_bft_tower_conditional_assembly`) and two are explicit conditional hypotheses
   (`ACPPExtremalTripleHyp` and `AK25bQuantitativeHyp`, both retained in the registered
   non-vacuity witnesses; `ak25b_quantitative_range_bridge_cited_nonvacuous` and the `_cited_ak_`
   and `_cited_` variants on the global assemblies are auxiliary tests that omit those hypotheses,
   distinct from the registered witnesses in `fidelity.json`).
2. Affirmative and negative calibration theorems for `Challenge.lean` definitions and the three
   calibrated external predicates (`ACPPExtremalTripleHyp`, `ACPPOrderPolytopeHyp`,
   `AK25bQuantitativeHyp`), including abstract-predicate satisfiability calibration tests for
   `ACPPOrderPolytopeHyp` on `FinPoset.chain 2` and `posetT` (using constant `dev` and `win` maps
   rather than computing the geometric order-polytope quantities from the cited literature).
3. Six negative-mutation checks paired with the paper's named checks (`mut-eta7-num`,
   `mut-tower-2level`, `mut-sp-gap-9-21`, `mut-slot-d2-7`, `mut-packing-hamming`, `mut-fib-interior`;
   each scoped as stated on its theorem) plus `mut_tower_dagger_2level_rejected` and `mut_sDagger_three_40_rejected`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance.Sanity

open PosetBalance

/-! ## Canonical Non-Vacuity Witnesses (`∃ ..., True`) for Parameterized Compared Theorems -/

theorem lt_irrefl_nonvacuous :
    ∃ (V : Type) (P : FinPoset V) (x : V), True :=
  ⟨Fin 1, FinPoset.singleton, 0, trivial⟩

theorem lt_trans_nonvacuous :
    ∃ (V : Type) (P : FinPoset V) (x : V) (y : V) (z : V)
      (_ : P.lt x y) (_ : P.lt y z), True :=
  ⟨Fin 3, FinPoset.chain 3, 0, 1, 2, show (0 : Fin 3) < 1 by decide,
    show (1 : Fin 3) < 2 by decide, trivial⟩

theorem isStrictPosetBool_irrefl_nonvacuous :
    ∃ (n : ℕ) (ltB : Fin n → Fin n → Bool) (_ : isStrictPosetBool ltB = true) (i : Fin n),
      True :=
  ⟨5, ltBoolF5, isStrictPosetBool_F5, 0, trivial⟩

theorem isStrictPosetBool_trans_nonvacuous :
    ∃ (n : ℕ) (ltB : Fin n → Fin n → Bool) (_ : isStrictPosetBool ltB = true)
      (i : Fin n) (j : Fin n) (k : Fin n) (_ : ltB i j = true) (_ : ltB j k = true),
      True :=
  ⟨5, ltBoolF5, isStrictPosetBool_F5, 0, 2, 4, by decide, by decide, trivial⟩

theorem min_incomparability_average_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V) (D : ℕ)
      (_ : 2 ≤ (minElems P).card) (_ : ∀ w ∈ minElems P, incompDeg P w ≤ D) (v₁ : V),
      True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, 2, by decide, by decide, 0, trivial⟩

theorem one_neighborhood_deletion_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V) (D : ℕ)
      (_ : 2 ≤ D) (_ : ∀ v : V, incompDeg P v ≤ D)
      (x : V) (y : V) (w : V) (_ : P.incomp x y) (_ : 0 < tripleBefore P y w x),
      True :=
  ⟨Fin 5, inferInstance, inferInstance, posetF5, 2, le_rfl, by decide, 2, 1, 3, by decide,
    by rw [tripleBefore_posetF5_1_3_2]; decide, trivial⟩

theorem acpp_sharpened_eta_bound_nonvacuous :
    ∃ (D : ℕ) (_ : 7 ≤ D) (δ : ℝ) (_ : Theorem11Case D δ), True :=
  ⟨7, le_rfl, 1 / 3, Theorem11Case.caseA le_rfl, trivial⟩

theorem turan_karamata_chain_slot_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V) (D : ℕ)
      (_ : 3 ≤ D) (_ : ∀ v : V, incompDeg P v ≤ D)
      (x : V) (y : V) (w : V) (_ : P.incomp x y) (_ : 0 < tripleBefore P y w x),
      True :=
  ⟨Fin 5, inferInstance, inferInstance, posetF5, 3, le_rfl, by decide, 2, 1, 3, by decide,
    by rw [tripleBefore_posetF5_1_3_2]; decide, trivial⟩

theorem sDagger_strict_lt_totalSlotBound_nonvacuous :
    ∃ (D : ℕ) (_ : 3 ≤ D), True :=
  ⟨3, le_rfl, trivial⟩

theorem etaDagger_strictAnti_nonvacuous :
    ∃ (D₁ : ℕ) (D₂ : ℕ) (_ : 3 ≤ D₁) (_ : D₁ < D₂), True :=
  ⟨3, 4, le_rfl, by decide, trivial⟩

theorem acpp_sharpened_eta_dagger_bound_nonvacuous :
    ∃ (D : ℕ) (_ : 7 ≤ D) (δ : ℝ) (_ : Theorem11CaseDagger D δ), True :=
  ⟨7, le_rfl, 1 / 3, Theorem11CaseDagger.caseA le_rfl, trivial⟩

theorem weighted_telescoping_antichain_sum_nonvacuous :
    ∃ (b : ℕ) (_ : 2 ≤ b) (a : Fin b → ℝ), True :=
  ⟨2, le_rfl, fun _ => 1, trivial⟩

theorem extCount_ordinalSum_nonvacuous :
    ∃ (V₁ : Type) (V₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (_ : Fintype V₂) (_ : DecidableEq V₂) (P : FinPoset V₁) (Q : FinPoset V₂),
      True :=
  ⟨Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
    FinPoset.singleton, FinPoset.singleton, trivial⟩

theorem extCount_parallelSum_nonvacuous :
    ∃ (V₁ : Type) (V₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (_ : Fintype V₂) (_ : DecidableEq V₂) (P : FinPoset V₁) (Q : FinPoset V₂),
      True :=
  ⟨Fin 1, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
    FinPoset.singleton, FinPoset.singleton, trivial⟩

theorem pairBalance_ordinalSum_inl_nonvacuous :
    ∃ (V₁ : Type) (V₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (_ : Fintype V₂) (_ : DecidableEq V₂) (P : FinPoset V₁) (Q : FinPoset V₂)
      (x : V₁) (y : V₁), True :=
  ⟨Fin 3, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
    posetT, FinPoset.singleton, 0, 1, trivial⟩

theorem pairBalance_parallelSum_inl_nonvacuous :
    ∃ (V₁ : Type) (V₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (_ : Fintype V₂) (_ : DecidableEq V₂) (P : FinPoset V₁) (Q : FinPoset V₂)
      (x : V₁) (y : V₁), True :=
  ⟨Fin 3, Fin 1, inferInstance, inferInstance, inferInstance, inferInstance,
    posetT, FinPoset.singleton, 0, 1, trivial⟩

theorem all_a_ge_4_beta_mode_bound_nonvacuous :
    ∃ (a : ℕ) (b : ℕ) (i : ℕ) (_ : 4 ≤ a) (_ : max a 31 ≤ b)
      (_ : max 2 ((a + 1) / 2 - 2) ≤ i) (_ : i ≤ min (a - 1) ((a + 1) / 2 + 2)),
      True :=
  ⟨4, 31, 2, le_rfl, by decide, by decide, by decide, trivial⟩

theorem series_parallel_gap_theorem_nonvacuous :
    ∃ (P : SPPoset) (_ : ¬ P.IsChain), True :=
  ⟨spT, (fun h => by cases h), trivial⟩

theorem sp_half_is_accumulation_point_nonvacuous :
    ∃ (ε : ℚ) (_ : 0 < ε), True :=
  ⟨1, by norm_num, trivial⟩

theorem tFamilyCompositions_count_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨7, trivial⟩

theorem contested_upset_packing_theorem_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V)
      (_ : 2 ^ ((contestedMin P).card + 1) < ((contestedMin P).card + 2) * (minElems P).card),
      True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, by decide, trivial⟩

theorem chordlessCycle_majInc_iff_majFull_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V) (k : ℕ) (v : Fin k → V),
      True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, 3, id, trivial⟩

theorem exists_directedCycle_majInc_iff_majFull_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, trivial⟩

theorem no_four_cycle_majInc_of_three_chain_cover_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V)
      (_ : ∃ (c : V → Fin 3), IsChainColoring P 3 c), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT,
    ⟨id, fun _x _y hxy h => False.elim (hxy h)⟩, trivial⟩

theorem vajda_lucas_identity_nonvacuous :
    ∃ (n : ℕ) (i : ℕ) (_ : 2 * i + 2 ≤ n), True :=
  ⟨6, 2, by decide, trivial⟩

theorem posetBalance_fibPoset_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨6, by decide, trivial⟩

private theorem rankProb_singleton_zero :
    rankProb FinPoset.singleton (0 : Fin 1) ⟨0, by rw [Fintype.card_fin]; decide⟩ = 1 := by
  have hs := sum_rankProb_eq_one FinPoset.singleton (0 : Fin 1)
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 1)))) =
      {⟨0, by rw [Fintype.card_fin]; decide⟩} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by dsimp; have := k.isLt; simp only [Fintype.card_fin] at this; omega)
  rw [huniv, Finset.sum_singleton] at hs
  exact hs

private theorem rankVar_singleton_zero :
    rankVar FinPoset.singleton (0 : Fin 1) = 0 := by
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 1)))) =
      {⟨0, by rw [Fintype.card_fin]; decide⟩} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by dsimp; have := k.isLt; simp only [Fintype.card_fin] at this; omega)
  have havg : avgRank0 FinPoset.singleton (0 : Fin 1) = 0 := by
    rw [← sum_val_mul_rankProb, huniv, Finset.sum_singleton]
    simp
  unfold rankVar
  rw [huniv, Finset.sum_singleton, havg]
  simp

private def antichain12 : FinPoset (Fin 12) :=
  FinPoset.ofStrictRel (fun _ _ : Fin 12 => False) (fun _ _ => instDecidableFalse)
    (fun _ h => h) (fun {_ _ _} h _ => False.elim h)

private def swapFin12 (a b : Fin (Fintype.card (Fin 12))) :
    Fin (Fintype.card (Fin 12)) ≃ Fin (Fintype.card (Fin 12)) where
  toFun j := if j = a then b else if j = b then a else j
  invFun j := if j = a then b else if j = b then a else j
  left_inv j := by
    by_cases h1 : j = a
    · subst h1
      by_cases h2 : b = j
      · simp [h2]
      · simp [h2]
    · by_cases h2 : j = b
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv j := by
    by_cases h1 : j = a
    · subst h1
      by_cases h2 : b = j
      · simp [h2]
      · simp [h2]
    · by_cases h2 : j = b
      · subst h2; simp [h1]
      · simp [h1, h2]

private theorem rankProb_antichain12_eq (k : Fin (Fintype.card (Fin 12))) :
    rankProb antichain12 0 k = (1 : ℚ) / 12 := by
  have heq : ∀ k₁ k₂ : Fin (Fintype.card (Fin 12)),
      rankProb antichain12 0 k₁ = rankProb antichain12 0 k₂ := by
    intro k₁ k₂
    unfold rankProb
    congr 1; congr 1
    refine Finset.card_bij (fun σ _ => σ.trans (swapFin12 k₁ k₂))
      (fun σ hσ => by
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨mem_linearExtensions.mpr fun _ _ h => False.elim h, ?_⟩
        change swapFin12 k₁ k₂ (σ 0) = k₂
        rw [hσ.2]
        simp [swapFin12])
      (fun σ₁ _ σ₂ _ h => by
        ext v
        have hv := congrArg (fun τ => τ v) h
        exact congrArg Fin.val ((swapFin12 k₁ k₂).injective hv))
      (fun τ hτ => by
        rw [Finset.mem_filter] at hτ
        refine ⟨τ.trans (swapFin12 k₁ k₂), Finset.mem_filter.mpr
          ⟨mem_linearExtensions.mpr fun _ _ h => False.elim h, ?_⟩, ?_⟩
        · change swapFin12 k₁ k₂ (τ 0) = k₁
          rw [hτ.2]
          by_cases hk : k₂ = k₁
          · simp [swapFin12, hk]
          · simp [swapFin12, hk]
        · ext v
          exact congrArg Fin.val ((swapFin12 k₁ k₂).left_inv (τ v)))
  have hsum := sum_rankProb_eq_one antichain12 0
  have hcongr : ∑ j : Fin (Fintype.card (Fin 12)), rankProb antichain12 0 j =
      ∑ _ : Fin (Fintype.card (Fin 12)), rankProb antichain12 0 k :=
    Finset.sum_congr rfl fun j _ => heq j k
  rw [hcongr, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : (Finset.univ : Finset (Fin (Fintype.card (Fin 12)))).card = 12 := by simp
  rw [hcard] at hsum
  push_cast at hsum
  linarith

private theorem posetWidthLe_posetT : posetWidthLe posetT 2 := by
  intro A hA
  by_contra hgt
  have hge3 : 3 ≤ A.card := by omega
  have hsub : A ⊆ Finset.univ := Finset.subset_univ A
  have hcard_u : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have heq : A = Finset.univ := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h1 : (1 : Fin 3) ∈ A := by rw [heq]; exact Finset.mem_univ 1
  have h2 : (2 : Fin 3) ∈ A := by rw [heq]; exact Finset.mem_univ 2
  exact (hA 1 h1 2 h2 (by decide)).2.1 (by decide)

private def f3 (k : ℕ) (hk : k < 3) : Fin (Fintype.card (Fin 3)) :=
  ⟨k, by rw [Fintype.card_fin]; exact hk⟩

private theorem posetT_rankProb_eval :
    rankProb posetT 0 (f3 0 (by decide)) = (1 : ℚ) / 3 ∧
    rankProb posetT 0 (f3 1 (by decide)) = (1 : ℚ) / 3 ∧
    rankProb posetT 0 (f3 2 (by decide)) = (1 : ℚ) / 3 ∧
    rankProb posetT 1 (f3 0 (by decide)) = (2 : ℚ) / 3 ∧
    rankProb posetT 1 (f3 1 (by decide)) = (1 : ℚ) / 3 ∧
    rankProb posetT 1 (f3 2 (by decide)) = 0 ∧
    rankProb posetT 2 (f3 0 (by decide)) = 0 ∧
    rankProb posetT 2 (f3 1 (by decide)) = (1 : ℚ) / 3 ∧
    rankProb posetT 2 (f3 2 (by decide)) = (2 : ℚ) / 3 := by
  have h12 : posetT.lt 1 2 := by decide
  have hsum3 : ∀ g : Fin (Fintype.card (Fin 3)) → ℚ,
      ∑ k : Fin (Fintype.card (Fin 3)), g k =
        g (f3 0 (by decide)) + g (f3 1 (by decide)) + g (f3 2 (by decide)) := by
    intro g
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) =
        {f3 0 (by decide), f3 1 (by decide), f3 2 (by decide)} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk : k.val < 3 := by simpa [Fintype.card_fin] using k.isLt
      have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hcases with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have h01 : f3 0 (by decide) ≠ f3 1 (by decide) :=
      fun h => by have := congrArg Fin.val h; dsimp [f3] at this; omega
    have h02 : f3 0 (by decide) ≠ f3 2 (by decide) :=
      fun h => by have := congrArg Fin.val h; dsimp [f3] at this; omega
    have h12' : f3 1 (by decide) ≠ f3 2 (by decide) :=
      fun h => by have := congrArg Fin.val h; dsimp [f3] at this; omega
    have hn1 : f3 0 (by decide) ∉ ({f3 1 (by decide), f3 2 (by decide)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
    have hn2 : f3 1 (by decide) ∉ ({f3 2 (by decide)} : Finset _) := by
      simp only [Finset.mem_singleton]; exact h12'
    rw [huniv, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    ring
  have hbound : ∀ σ ∈ linearExtensions posetT,
      (σ 0).val < 3 ∧ (σ 1).val < 3 ∧ (σ 2).val < 3 ∧
      (σ 1).val < (σ 2).val ∧ (σ 0).val ≠ (σ 1).val ∧ (σ 0).val ≠ (σ 2).val := by
    intro σ hσ
    have hlt := Fin.lt_def.mp ((mem_linearExtensions.mp hσ) 1 2 h12)
    have h0 : (σ 0).val < 3 := by simpa [Fintype.card_fin] using (σ 0).isLt
    have h1 : (σ 1).val < 3 := by simpa [Fintype.card_fin] using (σ 1).isLt
    have h2 : (σ 2).val < 3 := by simpa [Fintype.card_fin] using (σ 2).isLt
    have h01 : (σ 0).val ≠ (σ 1).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
    have h02 : (σ 0).val ≠ (σ 2).val := fun h => absurd (σ.injective (Fin.ext h)) (by decide)
    exact ⟨h0, h1, h2, hlt, h01, h02⟩
  have h00 : rankProb posetT 0 (f3 0 (by decide)) = (1 : ℚ) / 3 := by
    unfold rankProb
    have heq : (linearExtensions posetT).filter (fun σ => σ 0 = f3 0 (by decide)) =
        (linearExtensions posetT).filter (fun σ => σ 0 < σ 1) := by
      ext σ; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨_, _, _, _, h01, _⟩
        have hv : (σ 0).val = 0 := congrArg Fin.val h
        exact ⟨hσ, Fin.lt_def.mpr (by omega)⟩
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨_, _, h2, h12v, _, _⟩
        have hv : (σ 0).val < (σ 1).val := Fin.lt_def.mp h
        exact ⟨hσ, Fin.ext (by dsimp [f3]; omega)⟩
    rw [heq]
    change (pairBefore posetT 0 1 : ℚ) / (extCount posetT : ℚ) = 1 / 3
    rw [pairBefore_posetT_0_1, extCount_posetT]; norm_num
  have h02 : rankProb posetT 0 (f3 2 (by decide)) = (1 : ℚ) / 3 := by
    unfold rankProb
    have heq : (linearExtensions posetT).filter (fun σ => σ 0 = f3 2 (by decide)) =
        (linearExtensions posetT).filter (fun σ => σ 2 < σ 0) := by
      ext σ; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨_, _, h2, _, _, h02v⟩
        have hv : (σ 0).val = 2 := congrArg Fin.val h
        exact ⟨hσ, Fin.lt_def.mpr (by omega)⟩
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨h0, _, _, h12v, _, _⟩
        have hv : (σ 2).val < (σ 0).val := Fin.lt_def.mp h
        exact ⟨hσ, Fin.ext (by dsimp [f3]; omega)⟩
    rw [heq]
    change (pairBefore posetT 2 0 : ℚ) / (extCount posetT : ℚ) = 1 / 3
    rw [pairBefore_posetT_2_0, extCount_posetT]; norm_num
  have h01 : rankProb posetT 0 (f3 1 (by decide)) = (1 : ℚ) / 3 := by
    have hs := sum_rankProb_eq_one posetT 0
    rw [hsum3, h00, h02] at hs; linarith
  have h11 : rankProb posetT 1 (f3 1 (by decide)) = (1 : ℚ) / 3 := by
    unfold rankProb
    have heq : (linearExtensions posetT).filter (fun σ => σ 1 = f3 1 (by decide)) =
        (linearExtensions posetT).filter (fun σ => σ 0 < σ 1) := by
      ext σ; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨h0, _, h2, h12v, h01v, h02v⟩
        have hv : (σ 1).val = 1 := congrArg Fin.val h
        exact ⟨hσ, Fin.lt_def.mpr (by omega)⟩
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨_, _, h2, h12v, _, _⟩
        have hv : (σ 0).val < (σ 1).val := Fin.lt_def.mp h
        exact ⟨hσ, Fin.ext (by dsimp [f3]; omega)⟩
    rw [heq]
    change (pairBefore posetT 0 1 : ℚ) / (extCount posetT : ℚ) = 1 / 3
    rw [pairBefore_posetT_0_1, extCount_posetT]; norm_num
  have h12p : rankProb posetT 1 (f3 2 (by decide)) = 0 := by
    unfold rankProb
    have hemp : (linearExtensions posetT).filter (fun σ => σ 1 = f3 2 (by decide)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ hσ h
      rcases hbound σ hσ with ⟨_, _, h2, h12v, _, _⟩
      have hv : (σ 1).val = 2 := congrArg Fin.val h
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  have h10 : rankProb posetT 1 (f3 0 (by decide)) = (2 : ℚ) / 3 := by
    have hs := sum_rankProb_eq_one posetT 1
    rw [hsum3, h11, h12p] at hs; linarith
  have h20 : rankProb posetT 2 (f3 0 (by decide)) = 0 := by
    unfold rankProb
    have hemp : (linearExtensions posetT).filter (fun σ => σ 2 = f3 0 (by decide)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ hσ h
      rcases hbound σ hσ with ⟨_, _, _, h12v, _, _⟩
      have hv : (σ 2).val = 0 := congrArg Fin.val h
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  have h21 : rankProb posetT 2 (f3 1 (by decide)) = (1 : ℚ) / 3 := by
    unfold rankProb
    have heq : (linearExtensions posetT).filter (fun σ => σ 2 = f3 1 (by decide)) =
        (linearExtensions posetT).filter (fun σ => σ 2 < σ 0) := by
      ext σ; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨h0, _, _, h12v, h01v, h02v⟩
        have hv : (σ 2).val = 1 := congrArg Fin.val h
        exact ⟨hσ, Fin.lt_def.mpr (by omega)⟩
      · rintro ⟨hσ, h⟩
        rcases hbound σ hσ with ⟨h0, _, _, h12v, _, _⟩
        have hv : (σ 2).val < (σ 0).val := Fin.lt_def.mp h
        exact ⟨hσ, Fin.ext (by dsimp [f3]; omega)⟩
    rw [heq]
    change (pairBefore posetT 2 0 : ℚ) / (extCount posetT : ℚ) = 1 / 3
    rw [pairBefore_posetT_2_0, extCount_posetT]; norm_num
  have h22 : rankProb posetT 2 (f3 2 (by decide)) = (2 : ℚ) / 3 := by
    have hs := sum_rankProb_eq_one posetT 2
    rw [hsum3, h20, h21] at hs; linarith
  exact ⟨h00, h01, h02, h10, h11, h12p, h20, h21, h22⟩

private theorem posetT_avgRank0_eval :
    avgRank0 posetT 0 = 1 ∧
    avgRank0 posetT 1 = (1 : ℚ) / 3 ∧
    avgRank0 posetT 2 = (5 : ℚ) / 3 := by
  rcases posetT_rankProb_eval with ⟨h00, h01, h02, h10, h11, h12p, h20, h21, h22⟩
  have hsum3 : ∀ g : Fin (Fintype.card (Fin 3)) → ℚ,
      ∑ k : Fin (Fintype.card (Fin 3)), g k =
        g (f3 0 (by decide)) + g (f3 1 (by decide)) + g (f3 2 (by decide)) := by
    intro g
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 3)))) =
        {f3 0 (by decide), f3 1 (by decide), f3 2 (by decide)} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk : k.val < 3 := by simpa [Fintype.card_fin] using k.isLt
      have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hcases with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    have h01' : f3 0 (by decide) ≠ f3 1 (by decide) :=
      fun h => by have := congrArg Fin.val h; dsimp [f3] at this; omega
    have h02' : f3 0 (by decide) ≠ f3 2 (by decide) :=
      fun h => by have := congrArg Fin.val h; dsimp [f3] at this; omega
    have h12' : f3 1 (by decide) ≠ f3 2 (by decide) :=
      fun h => by have := congrArg Fin.val h; dsimp [f3] at this; omega
    have hn1 : f3 0 (by decide) ∉ ({f3 1 (by decide), f3 2 (by decide)} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01', h02'⟩
    have hn2 : f3 1 (by decide) ∉ ({f3 2 (by decide)} : Finset _) := by
      simp only [Finset.mem_singleton]; exact h12'
    rw [huniv, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← sum_val_mul_rankProb, hsum3, h00, h01, h02]; dsimp [f3]; norm_num
  · rw [← sum_val_mul_rankProb, hsum3, h10, h11, h12p]; dsimp [f3]; norm_num
  · rw [← sum_val_mul_rankProb, hsum3, h20, h21, h22]; dsimp [f3]; norm_num

private def vPosetT : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
  (finCongr (Fintype.card_fin 3)).trans (Equiv.swap (0 : Fin 3) 1)

private theorem akKML_ge_four {E : ℕ} (hE : 1 ≤ E) : 4 ≤ akKML E := by
  have hS0 : 1 ≤ akS0 E := by unfold akS0; omega
  have hK0 : 1 ≤ akK0 E := by
    unfold akK0
    refine Nat.clog_pos (by decide) ?_
    calc 1 < 16 * 1 * 1 := by decide
      _ ≤ 16 * akS0 E * E := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hS0) hE
  have hD : 1 ≤ akD E := by unfold akD; exact Nat.mul_pos hS0 hK0
  have hC : 1 ≤ akC E := by unfold akC; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD
  have hT : 1 ≤ akTUpper E := by unfold akTUpper; omega
  unfold akKML
  calc 4 ≤ 1280 * 1 * 1 * 1 := by decide
    _ ≤ 1280 * E * akC E * akTUpper E :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1280 hE) hC) hT

private theorem one_le_E_BFT_at (K2 : ℕ) : 1 ≤ E_BFT_at K2 := by
  have hge := (E_BFT_at_exact_ceil K2).2.2
  have hpos : (0 : ℚ) < (E_BFT_at K2 : ℚ) := lt_of_lt_of_le (by positivity) hge
  exact Nat.cast_pos.mp hpos

private theorem posetT_ak25b_hyp : AK25bQuantitativeHyp posetT 2 (1 / 6) (E_one_third_at 4) := by
  rcases posetT_rankProb_eval with ⟨h00, h01, h02, h10, h11, h12p, h20, h21, h22⟩
  have hfin3 : ∀ k : Fin (Fintype.card (Fin 3)),
      k = f3 0 (by decide) ∨ k = f3 1 (by decide) ∨ k = f3 2 (by decide) := by
    intro k
    have hk : k.val < 3 := by simpa [Fintype.card_fin] using k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hcases with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  refine ⟨?_, ?_⟩
  · intro _ _ x
    have hx3 : x = (0 : Fin 3) ∨ x = (1 : Fin 3) ∨ x = (2 : Fin 3) := by
      have hxlt : x.val < 3 := x.isLt
      have hcases : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hx3 with rfl | rfl | rfl
    · refine ⟨⟨fun k => rankProb_nonneg _ _ k, ?_, ?_⟩, f3 0 (by decide), by rw [h00]; norm_num⟩
      · intro i hi
        have hi0 : i = 0 := by have := Fintype.card_fin 3; omega
        subst hi0
        have he0 : (⟨0, Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_trans (Nat.lt_succ_self 1) hi)⟩ :
            Fin (Fintype.card (Fin 3))) = f3 0 (by decide) := Fin.ext rfl
        have he1 : (⟨1, Nat.lt_trans (Nat.lt_succ_self 1) hi⟩ :
            Fin (Fintype.card (Fin 3))) = f3 1 (by decide) := Fin.ext rfl
        have he2 : (⟨2, hi⟩ : Fin (Fintype.card (Fin 3))) = f3 2 (by decide) := Fin.ext rfl
        rw [he0, he1, he2, h00, h01, h02]; norm_num
      · intro i j k _ _ _ _
        rcases hfin3 j with rfl | rfl | rfl
        · rw [h00]; norm_num
        · rw [h01]; norm_num
        · rw [h02]; norm_num
    · refine ⟨⟨fun k => rankProb_nonneg _ _ k, ?_, ?_⟩, f3 0 (by decide), by rw [h10]; norm_num⟩
      · intro i hi
        have hi0 : i = 0 := by have := Fintype.card_fin 3; omega
        subst hi0
        have he0 : (⟨0, Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_trans (Nat.lt_succ_self 1) hi)⟩ :
            Fin (Fintype.card (Fin 3))) = f3 0 (by decide) := Fin.ext rfl
        have he1 : (⟨1, Nat.lt_trans (Nat.lt_succ_self 1) hi⟩ :
            Fin (Fintype.card (Fin 3))) = f3 1 (by decide) := Fin.ext rfl
        have he2 : (⟨2, hi⟩ : Fin (Fintype.card (Fin 3))) = f3 2 (by decide) := Fin.ext rfl
        rw [he0, he1, he2, h10, h11, h12p]; norm_num
      · intro i j k _ hjk _ hk_pos
        rcases hfin3 j with rfl | rfl | rfl
        · rw [h10]; norm_num
        · rw [h11]; norm_num
        · rcases hfin3 k with rfl | rfl | rfl
          · dsimp [f3] at hjk; omega
          · dsimp [f3] at hjk; omega
          · rw [h12p] at hk_pos; norm_num at hk_pos
    · refine ⟨⟨fun k => rankProb_nonneg _ _ k, ?_, ?_⟩, f3 2 (by decide), by rw [h22]; norm_num⟩
      · intro i hi
        have hi0 : i = 0 := by have := Fintype.card_fin 3; omega
        subst hi0
        have he0 : (⟨0, Nat.lt_trans (Nat.lt_succ_self 0) (Nat.lt_trans (Nat.lt_succ_self 1) hi)⟩ :
            Fin (Fintype.card (Fin 3))) = f3 0 (by decide) := Fin.ext rfl
        have he1 : (⟨1, Nat.lt_trans (Nat.lt_succ_self 1) hi⟩ :
            Fin (Fintype.card (Fin 3))) = f3 1 (by decide) := Fin.ext rfl
        have he2 : (⟨2, hi⟩ : Fin (Fintype.card (Fin 3))) = f3 2 (by decide) := Fin.ext rfl
        rw [he0, he1, he2, h20, h21, h22]; norm_num
      · intro i j k hij _ hi_pos _
        rcases hfin3 j with rfl | rfl | rfl
        · rcases hfin3 i with rfl | rfl | rfl
          · rw [h20] at hi_pos; norm_num at hi_pos
          · dsimp [f3] at hij; omega
          · dsimp [f3] at hij; omega
        · rw [h21]; norm_num
        · rw [h22]; norm_num
  · intro _ _ A₀ B₀ _ hinc _ _
    refine ⟨posetT, A₀, B₀, A₀, B₀, Finset.Subset.refl A₀, Finset.Subset.refl B₀,
      by omega, by omega, Finset.Subset.refl A₀, Finset.Subset.refl B₀, hinc,
      Nat.le_mul_of_pos_left _ (by decide), ?_, ?_⟩
    · have hnn : 0 ≤ ∑ x ∈ A₀, rankVar posetT x :=
        Finset.sum_nonneg fun x _ => rankVar_nonneg posetT x
      linarith
    · intro hB_gt
      have hE1 : 1 ≤ E_one_third_at 4 := by unfold E_one_third_at; norm_num
      have h4 : 4 ≤ akKML (E_one_third_at 4) := akKML_ge_four hE1
      have hB_le3 : B₀.card ≤ 3 := by simpa using Finset.card_le_univ B₀
      omega

private theorem posetT_ak25b_bft_dagger_hyp :
    AK25bQuantitativeHyp posetT K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2)) := by
  refine ⟨fun _ hbal => ?_, fun _ hbal => ?_⟩
  · rw [posetBalance_posetT] at hbal; norm_num at hbal
  · rw [posetBalance_posetT] at hbal; norm_num at hbal

private theorem posetT_ak25b_bft_hyp :
    AK25bQuantitativeHyp posetT K_BFT (2 / 9) E_BFT := by
  refine ⟨fun _ hbal => ?_, fun _ hbal => ?_⟩
  · rw [posetBalance_posetT] at hbal; norm_num at hbal
  · rw [posetBalance_posetT] at hbal; norm_num at hbal

private theorem chain2_basic_eval :
    extCount (FinPoset.chain 2) = 1 ∧
    avgRank0 (FinPoset.chain 2) 0 = 0 ∧
    avgRank0 (FinPoset.chain 2) 1 = 1 ∧
    posetBalance (FinPoset.chain 2) = 0 ∧
    (∀ Q : FinPoset (Fin 2), (∀ x y : Fin 2, (FinPoset.chain 2).lt x y → Q.lt x y) →
      linearExtensions Q = linearExtensions (FinPoset.chain 2)) := by
  let id2 : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm
  have h01 : (FinPoset.chain 2).lt 0 1 := show (0 : Fin 2) < 1 by decide
  have hle_eq : linearExtensions (FinPoset.chain 2) = {id2} := by
    ext σ
    simp only [mem_linearExtensions, IsLinearExtension, Finset.mem_singleton]
    constructor
    · intro hσ
      have hlt : (σ 0).val < (σ 1).val := Fin.lt_def.mp (hσ 0 1 h01)
      have h1lt : (σ 1).val < 2 := by simpa [Fintype.card_fin] using (σ 1).isLt
      apply Equiv.ext
      intro x
      apply Fin.ext
      fin_cases x
      · change (σ 0).val = 0; omega
      · change (σ 1).val = 1; omega
    · rintro rfl a b hab
      exact Fin.lt_def.mpr (by change a.val < b.val; exact Fin.lt_def.mp hab)
  have hext1 : extCount (FinPoset.chain 2) = 1 := by
    unfold extCount; rw [hle_eq, Finset.card_singleton]
  have havg0 : avgRank0 (FinPoset.chain 2) 0 = 0 := by
    unfold avgRank0; rw [hle_eq, Finset.sum_singleton, hext1]
    change ((0 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 0; norm_num
  have havg1 : avgRank0 (FinPoset.chain 2) 1 = 1 := by
    unfold avgRank0; rw [hle_eq, Finset.sum_singleton, hext1]
    change ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 1; norm_num
  have hbal0 : posetBalance (FinPoset.chain 2) = 0 := by
    unfold posetBalance
    have hemp : ¬ (incompPairs (FinPoset.chain 2)).Nonempty := by
      rintro ⟨⟨a, b⟩, hab⟩
      have hinc := (mem_incompPairs_iff (FinPoset.chain 2) (a, b)).mp hab
      rcases lt_trichotomy a b with h | rfl | h
      · exact hinc.2.1 h
      · exact hinc.1 rfl
      · exact hinc.2.2 h
    simp [hemp]
  have hQ_eq : ∀ Q : FinPoset (Fin 2), (∀ x y : Fin 2, (FinPoset.chain 2).lt x y → Q.lt x y) →
      linearExtensions Q = linearExtensions (FinPoset.chain 2) := by
    intro Q hQ
    have hlt_iff : ∀ x y : Fin 2, Q.lt x y ↔ (FinPoset.chain 2).lt x y := by
      intro x y
      constructor
      · intro hxy
        rcases lt_trichotomy x y with h | rfl | h
        · exact h
        · exact False.elim (Q.lt_irrefl x hxy)
        · exact False.elim (Q.lt_asymm hxy (hQ y x h))
      · exact hQ x y
    ext σ
    simp only [mem_linearExtensions, IsLinearExtension, hlt_iff]
  exact ⟨hext1, havg0, havg1, hbal0, hQ_eq⟩

private theorem chain2_orderPolytope_hyp :
    ACPPOrderPolytopeHyp (FinPoset.chain 2) (fun _ _ => 1) (fun _ => 1) := by
  rcases chain2_basic_eval with ⟨_, havg0, havg1, _, hQ_eq⟩
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by
    have hz : z.val < 2 := z.isLt
    have hc : z.val = 0 ∨ z.val = 1 := by omega
    rcases hc with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have h01 : (FinPoset.chain 2).lt 0 1 := show (0 : Fin 2) < 1 by decide
  have he_inv_lt1 : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]
    refine inv_lt_one_of_one_lt₀ ?_
    have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have hlo := sqrt3_rat_bracket.1
    unfold sqrt3Lo at hlo; push_cast at hlo; linarith
  refine ⟨fun _ _ _ => by norm_num, fun _ _ => rfl, ?_, ?_, fun _ => le_rfl, ?_, ?_,
    fun _ _ _ => by norm_num, ?_, ?_⟩
  · intro x y hne
    have hpb_nn : (0 : ℝ) ≤ (pairBalance (FinPoset.chain 2) x y : ℝ) := by
      exact_mod_cast (by unfold pairBalance pairProb; exact le_min (by positivity) (by positivity) :
        (0 : ℚ) ≤ pairBalance (FinPoset.chain 2) x y)
    rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
    · exact False.elim (hne rfl)
    · rw [havg0, havg1]; push_cast; rw [show (0 : ℝ) - 1 = -1 by norm_num, abs_neg, abs_one]; linarith
    · rw [havg0, havg1]; push_cast; rw [show (1 : ℝ) - 0 = 1 by norm_num, abs_one]; linarith
    · exact False.elim (hne rfl)
  · intro x y hlt
    rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
    · exact False.elim (lt_irrefl _ hlt)
    · have hzero : pairBefore (FinPoset.chain 2) 1 0 = 0 := pairBefore_eq_zero_of_gt (FinPoset.chain 2) h01
      have hp0 : pairProb (FinPoset.chain 2) 1 0 = 0 := by unfold pairProb; rw [hzero]; simp
      rw [hp0]; push_cast; positivity
    · rw [havg1, havg0] at hlt; norm_num at hlt
    · exact False.elim (lt_irrefl _ hlt)
  · intro _ _ _
    exact (div_le_one (by linarith)).mpr (le_of_lt hs3_gt1)
  · intro B hB
    have hB_le1 : B.card ≤ 1 := by
      by_contra hgt
      have hB2 : B.card = 2 := by
        have hle : B.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ B
        omega
      have hBeq : B = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ B) (by
        have hu : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
        omega)
      exact (hB 0 (by rw [hBeq]; exact Finset.mem_univ 0) 1 (by rw [hBeq]; exact Finset.mem_univ 1)
        (by decide)).2.1 h01
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcases : B.card = 0 ∨ B.card = 1 := by omega
    rcases hcases with h | h <;> (rw [h]; norm_num)
  · intro Q hQ _ s t
    have hle := hQ_eq Q hQ
    have havg : ∀ z : Fin 2, avgRank0 Q z = avgRank0 (FinPoset.chain 2) z := fun z => by
      unfold avgRank0 extCount; rw [hle]
    rw [havg t, havg s, sub_self, abs_zero]
    positivity
  · intro Q hQ I hI_ne hJ_ne hI_ideal
    have hQ01 : Q.lt 0 1 := hQ 0 1 h01
    have h1_notI : (1 : Fin 2) ∉ I := by
      intro h1I
      have h0I : (0 : Fin 2) ∈ I := hI_ideal 0 1 h1I hQ01
      have hIuniv : I = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]; fin_cases x; exact h0I; exact h1I
      rcases hJ_ne with ⟨z, hz⟩
      exact (Finset.mem_sdiff.mp hz).2 (by rw [hIuniv]; exact Finset.mem_univ z)
    have h0I : (0 : Fin 2) ∈ I := by
      rcases hI_ne with ⟨x, hx⟩
      fin_cases x
      · exact hx
      · exact False.elim (h1_notI hx)
    have hIeq : I = {0} := by
      ext x; simp only [Finset.mem_singleton]
      fin_cases x
      · exact ⟨fun _ => rfl, fun _ => h0I⟩
      · exact ⟨fun h => False.elim (h1_notI h), fun h => False.elim ((by decide : (1 : Fin 2) ≠ 0) h)⟩
    have hJeq : Finset.univ \ I = {1} := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, hIeq]
      fin_cases x <;> decide
    have hle := hQ_eq Q hQ
    have havg : ∀ z : Fin 2, avgRank0 Q z = avgRank0 (FinPoset.chain 2) z := fun z => by
      unfold avgRank0 extCount; rw [hle]
    refine ⟨0, h0I, 1, by rw [hJeq]; exact Finset.mem_singleton_self 1, ?_⟩
    refine le_trans ?_ (sub_le_sub_right (add_le_add
      (Nat.cast_le.mpr (Finset.card_le_card (show ({0} : Finset (Fin 2)) ⊆ _ from fun x hx => by
        rw [Finset.mem_singleton.mp hx]
        simp only [Finset.mem_filter]
        exact ⟨h0I, fun y hy => by
          rw [hIeq, Finset.mem_singleton] at hy; rw [hy]; exact Q.lt_irrefl 0⟩)))
      (Nat.cast_le.mpr (Finset.card_le_card (show ({1} : Finset (Fin 2)) ⊆ _ from fun y hy => by
        rw [Finset.mem_singleton.mp hy]
        simp only [Finset.mem_filter]
        refine ⟨by rw [hJeq]; exact Finset.mem_singleton_self 1, fun x hx => ?_⟩
        rw [hJeq, Finset.mem_singleton] at hx; rw [hx]; exact Q.lt_irrefl 1)))) 1)
    rw [Finset.card_singleton, Finset.card_singleton, havg 1, havg 0, havg1, havg0]
    push_cast
    norm_num

private theorem avgRank0_fin3_bounds (Q : FinPoset (Fin 3)) (x : Fin 3) :
    0 ≤ avgRank0 Q x ∧ avgRank0 Q x ≤ 2 := by
  constructor
  · unfold avgRank0
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · unfold avgRank0
    rw [div_le_iff₀ (Nat.cast_pos.mpr (extCount_pos Q))]
    have hsum : ∑ σ ∈ linearExtensions Q, ((σ x).val : ℚ) ≤ ∑ _ ∈ linearExtensions Q, (2 : ℚ) :=
      Finset.sum_le_sum fun σ _ => by
        have hlt : (σ x).val < 3 := by simpa [Fintype.card_fin] using (σ x).isLt
        exact_mod_cast (by omega : (σ x).val ≤ 2)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    change ∑ σ ∈ linearExtensions Q, ((σ x).val : ℚ) ≤ (extCount Q : ℚ) * 2 at hsum
    linarith

private theorem posetT_orderPolytope_hyp :
    ACPPOrderPolytopeHyp posetT (fun _ _ => 3) (fun _ => 1) := by
  rcases posetT_avgRank0_eval with ⟨h0, h1, h2⟩
  have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z => by
    have hz : z.val < 3 := z.isLt
    have hc : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by omega
    rcases hc with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have h52 : (5 / 2 : ℝ) < Real.exp 1 := by
    have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have heinv : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg, show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) h52
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    have hlo := sqrt3_rat_bracket.1
    unfold sqrt3Lo at hlo; push_cast at hlo; linarith
  have hpb01 : pairBalance posetT 0 1 = 1 / 3 := by
    unfold pairBalance pairProb
    rw [pairBefore_posetT_0_1, pairBefore_posetT_1_0, extCount_posetT]
    norm_num
  have hpb02 : pairBalance posetT 0 2 = 1 / 3 := pairBalance_posetT_0_2
  have hpb_nn : ∀ a b : Fin 3, (0 : ℝ) ≤ (pairBalance posetT a b : ℝ) := fun a b => by
    exact_mod_cast (by unfold pairBalance pairProb; exact le_min (by positivity) (by positivity) :
      (0 : ℚ) ≤ pairBalance posetT a b)
  refine ⟨fun _ _ _ => by norm_num, fun _ _ => rfl, ?_, ?_, fun _ => le_rfl, ?_, ?_,
    fun _ _ _ => by norm_num, ?_, ?_⟩
  · intro x y hne
    rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 y with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · rw [h0, h1, hpb01]; push_cast
      rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, abs_of_nonneg (by norm_num)]; linarith
    · rw [h0, h2, hpb02]; push_cast
      rw [show (1 : ℝ) - 5 / 3 = -(2 / 3) by norm_num, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    · rw [pairBalance_symm, h0, h1, hpb01]; push_cast
      rw [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    · exact False.elim (hne rfl)
    · have hnn := hpb_nn 1 2; rw [h1, h2]; push_cast
      rw [show (1 / 3 : ℝ) - 5 / 3 = -(4 / 3) by norm_num, abs_neg, abs_of_nonneg (by norm_num)]; linarith
    · rw [pairBalance_symm, h0, h2, hpb02]; push_cast
      rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num, abs_of_nonneg (by norm_num)]; linarith
    · have hnn := hpb_nn 2 1; rw [h1, h2]; push_cast
      rw [show (5 / 3 : ℝ) - 1 / 3 = 4 / 3 by norm_num, abs_of_nonneg (by norm_num)]; linarith
    · exact False.elim (hne rfl)
  · intro x y _
    have hpb_le1 : (pairProb posetT y x : ℝ) ≤ 1 := by
      exact_mod_cast (by
        unfold pairProb
        exact (div_le_one (Nat.cast_pos.mpr (extCount_pos posetT))).mpr
          (Nat.cast_le.mpr (pairBefore_le_extCount posetT y x)) :
        pairProb posetT y x ≤ 1)
    have hx_ge : (0 : ℝ) ≤ (avgRank0 posetT x : ℝ) := by exact_mod_cast (avgRank0_fin3_bounds posetT x).1
    have hy_le : (avgRank0 posetT y : ℝ) ≤ 2 := by exact_mod_cast (avgRank0_fin3_bounds posetT y).2
    have hexp : 1 ≤ Real.exp (1 - ((avgRank0 posetT y : ℝ) - (avgRank0 posetT x : ℝ)) / 3) :=
      Real.one_le_exp (by linarith)
    linarith
  · intro _ _ _
    have hle1 : (1 : ℝ) / Real.sqrt 3 ≤ 1 := (div_le_one (by linarith)).mpr (le_of_lt hs3_gt1)
    linarith
  · intro B hB
    have hB_le2 : B.card ≤ 2 := posetWidthLe_posetT B hB
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
    rcases hcases with h | h | h <;> (rw [h]; norm_num)
  · intro Q hQ hQ_pos s t
    have hQ_sub : linearExtensions Q ⊆ linearExtensions posetT := fun σ hσ =>
      mem_linearExtensions.mpr fun a b hab => (mem_linearExtensions.mp hσ) a b (hQ a b hab)
    have hQ_le3 : extCount Q ≤ 3 := by
      calc extCount Q ≤ extCount posetT := Finset.card_le_card hQ_sub
        _ = 3 := extCount_posetT
    have hcases : extCount Q = 1 ∨ extCount Q = 2 ∨ extCount Q = 3 := by omega
    have hQt0 : (0 : ℝ) ≤ (avgRank0 Q t : ℝ) := by exact_mod_cast (avgRank0_fin3_bounds Q t).1
    have hQt2 : (avgRank0 Q t : ℝ) ≤ 2 := by exact_mod_cast (avgRank0_fin3_bounds Q t).2
    have hQs0 : (0 : ℝ) ≤ (avgRank0 Q s : ℝ) := by exact_mod_cast (avgRank0_fin3_bounds Q s).1
    have hQs2 : (avgRank0 Q s : ℝ) ≤ 2 := by exact_mod_cast (avgRank0_fin3_bounds Q s).2
    rcases hcases with hQ1 | hQ2 | hQ3
    · have hPt_b : (1 / 3 : ℝ) ≤ (avgRank0 posetT t : ℝ) ∧ (avgRank0 posetT t : ℝ) ≤ 5 / 3 := by
        rcases hfin3 t with rfl | rfl | rfl
        · rw [h0]; push_cast; norm_num
        · rw [h1]; push_cast; norm_num
        · rw [h2]; push_cast; norm_num
      have hPs_b : (1 / 3 : ℝ) ≤ (avgRank0 posetT s : ℝ) ∧ (avgRank0 posetT s : ℝ) ≤ 5 / 3 := by
        rcases hfin3 s with rfl | rfl | rfl
        · rw [h0]; push_cast; norm_num
        · rw [h1]; push_cast; norm_num
        · rw [h2]; push_cast; norm_num
      have hlhs : |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
          ((avgRank0 posetT t : ℝ) - (avgRank0 posetT s : ℝ))| ≤ 10 / 3 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hQ1, extCount_posetT]
      have harg : (1 - ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by norm_num
      rw [harg]
      have hsq : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · have hdiff_card : (linearExtensions posetT \ linearExtensions Q).card = 1 := by
        have h := Finset.card_sdiff_add_card_eq_card hQ_sub
        change (linearExtensions posetT \ linearExtensions Q).card + extCount Q = extCount posetT at h
        rw [hQ2, extCount_posetT] at h; omega
      rcases Finset.card_eq_one.mp hdiff_card with ⟨σ₀, hσ₀⟩
      have hunion : linearExtensions Q ∪ {σ₀} = linearExtensions posetT := by
        rw [← hσ₀, Finset.union_sdiff_of_subset hQ_sub]
      have hdisj : Disjoint (linearExtensions Q) {σ₀} := by
        rw [← hσ₀]; exact Finset.disjoint_sdiff
      have havg_rel : ∀ z : Fin 3,
          3 * (avgRank0 posetT z : ℝ) = 2 * (avgRank0 Q z : ℝ) + ((σ₀ z).val : ℝ) := by
        intro z
        have hsum_q : ∑ σ ∈ linearExtensions posetT, ((σ z).val : ℚ) =
            (∑ σ ∈ linearExtensions Q, ((σ z).val : ℚ)) + ((σ₀ z).val : ℚ) := by
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        have hq : 3 * avgRank0 posetT z = 2 * avgRank0 Q z + ((σ₀ z).val : ℚ) := by
          unfold avgRank0
          rw [extCount_posetT, hQ2, hsum_q]
          push_cast
          ring
        have hr := congrArg (Rat.cast (K := ℝ)) hq
        push_cast at hr
        exact hr
      have hσt_le : ((σ₀ t).val : ℝ) ≤ 2 := by
        have hlt : (σ₀ t).val < 3 := by simpa [Fintype.card_fin] using (σ₀ t).isLt
        exact_mod_cast (by omega : (σ₀ t).val ≤ 2)
      have hσs_le : ((σ₀ s).val : ℝ) ≤ 2 := by
        have hlt : (σ₀ s).val < 3 := by simpa [Fintype.card_fin] using (σ₀ s).isLt
        exact_mod_cast (by omega : (σ₀ s).val ≤ 2)
      have hσt_nn : (0 : ℝ) ≤ ((σ₀ t).val : ℝ) := Nat.cast_nonneg _
      have hσs_nn : (0 : ℝ) ≤ ((σ₀ s).val : ℝ) := Nat.cast_nonneg _
      have hrt := havg_rel t
      have hrs := havg_rel s
      have hlhs : |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
          ((avgRank0 posetT t : ℝ) - (avgRank0 posetT s : ℝ))| ≤ 4 / 3 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hQ2, extCount_posetT]
      have harg : (1 - ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 1 / 2 := by norm_num
      rw [harg]
      have hsq : (2 / 3 : ℝ) ≤ Real.sqrt (1 / 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · have heq : linearExtensions Q = linearExtensions posetT :=
        Finset.eq_of_subset_of_card_le hQ_sub (by change extCount posetT ≤ extCount Q; rw [extCount_posetT, hQ3])
      have havg : ∀ z : Fin 3, avgRank0 Q z = avgRank0 posetT z := fun z => by
        unfold avgRank0 extCount; rw [heq]
      rw [havg t, havg s, sub_self, abs_zero]
      positivity
  · intro Q _ I hI_ne hJ_ne _
    let J := Finset.univ \ I
    let M := I.filter (fun x => ∀ y ∈ I, ¬ Q.lt x y)
    let N := J.filter (fun y => ∀ x ∈ J, ¬ Q.lt x y)
    rcases exists_min_in_finset Q.dual I hI_ne with ⟨s₀, hs₀I, hs₀_max⟩
    have hs₀M : s₀ ∈ M := Finset.mem_filter.mpr ⟨hs₀I, fun y hy hlt =>
      hs₀_max y hy ((Q.dual_lt y s₀).mpr hlt)⟩
    rcases exists_min_in_finset Q J hJ_ne with ⟨t₀, ht₀J, ht₀_min⟩
    have ht₀N : t₀ ∈ N := Finset.mem_filter.mpr ⟨ht₀J, ht₀_min⟩
    have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨s₀, hs₀M⟩
    have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨t₀, ht₀N⟩
    have hs0 : (0 : ℝ) ≤ (avgRank0 Q s₀ : ℝ) := by exact_mod_cast (avgRank0_fin3_bounds Q s₀).1
    have ht2 : (avgRank0 Q t₀ : ℝ) ≤ 2 := by exact_mod_cast (avgRank0_fin3_bounds Q t₀).2
    refine ⟨s₀, hs₀I, t₀, ht₀J, le_trans ?_ (sub_le_sub_right (add_le_add
      (Nat.cast_le.mpr (Finset.card_le_card (show M ⊆ _ from fun x hx => by
        simp only [M, Finset.mem_filter] at hx ⊢; exact hx)))
      (Nat.cast_le.mpr (Finset.card_le_card (show N ⊆ _ from fun y hy => by
        simp only [N, J, Finset.mem_filter] at hy ⊢; exact hy)))) 1)⟩
    by_cases hbig : 2 ≤ M.card ∨ 2 ≤ N.card
    · have hnat : 3 ≤ M.card + N.card := by omega
      have hr : (3 : ℝ) ≤ (M.card : ℝ) + (N.card : ℝ) := by exact_mod_cast hnat
      linarith
    · push Not at hbig
      have hM1 : M.card = 1 := by omega
      have hN1 : N.card = 1 := by omega
      have hIJ_sum : I.card + J.card = 3 := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
        have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
        change J.card + I.card = (Finset.univ : Finset (Fin 3)).card at h
        omega
      have hI_pos : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
      have hJ_pos : 1 ≤ J.card := Finset.card_pos.mpr hJ_ne
      have hsplit : (I.card = 1 ∧ J.card = 2) ∨ (I.card = 2 ∧ J.card = 1) := by omega
      rcases hsplit with ⟨_, hJ2⟩ | ⟨hI2, _⟩
      · have hN_eq : N = {t₀} := (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr ht₀N) (by rw [hN1, Finset.card_singleton])).symm
        have herase_pos : 0 < (J.erase t₀).card := by rw [Finset.card_erase_of_mem ht₀J, hJ2]; decide
        rcases Finset.card_pos.mp herase_pos with ⟨w, hw⟩
        have hwJ : w ∈ J := Finset.mem_of_mem_erase hw
        have hwt : w ≠ t₀ := (Finset.mem_erase.mp hw).1
        have hw_notN : w ∉ N := by rw [hN_eq, Finset.mem_singleton]; exact hwt
        have hex_lt : ∃ x ∈ J, Q.lt x w := by
          by_contra hall; push Not at hall
          exact hw_notN (Finset.mem_filter.mpr ⟨hwJ, hall⟩)
        rcases hex_lt with ⟨x, hxJ, hxw⟩
        have hJ_eq : ({t₀, w} : Finset (Fin 3)) = J := Finset.eq_of_subset_of_card_le
          (fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact ht₀J
            · rw [Finset.mem_singleton.mp hz]; exact hwJ)
          (by rw [Finset.card_pair hwt.symm, hJ2])
        rw [← hJ_eq, Finset.mem_insert, Finset.mem_singleton] at hxJ
        have htw : Q.lt t₀ w := by
          rcases hxJ with rfl | rfl
          · exact hxw
          · exact False.elim (Q.lt_irrefl _ hxw)
        have ht₀_le1 : avgRank0 Q t₀ ≤ 1 := by
          unfold avgRank0
          rw [div_le_iff₀ (Nat.cast_pos.mpr (extCount_pos Q)), one_mul]
          have hsum : ∑ σ ∈ linearExtensions Q, ((σ t₀).val : ℚ) ≤ ∑ _ ∈ linearExtensions Q, (1 : ℚ) :=
            Finset.sum_le_sum fun σ hσ => by
              have hlt := Fin.lt_def.mp ((mem_linearExtensions.mp hσ) t₀ w htw)
              have hwlt : (σ w).val < 3 := by simpa [Fintype.card_fin] using (σ w).isLt
              exact_mod_cast (by omega : (σ t₀).val ≤ 1)
          rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
          exact hsum
        have ht1 : (avgRank0 Q t₀ : ℝ) ≤ 1 := by exact_mod_cast ht₀_le1
        have hM1r : (1 : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hM_pos
        have hN1r : (1 : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hN_pos
        linarith
      · have hM_eq : M = {s₀} := (Finset.eq_of_subset_of_card_le
          (Finset.singleton_subset_iff.mpr hs₀M) (by rw [hM1, Finset.card_singleton])).symm
        have herase_pos : 0 < (I.erase s₀).card := by rw [Finset.card_erase_of_mem hs₀I, hI2]; decide
        rcases Finset.card_pos.mp herase_pos with ⟨w, hw⟩
        have hwI : w ∈ I := Finset.mem_of_mem_erase hw
        have hws : w ≠ s₀ := (Finset.mem_erase.mp hw).1
        have hw_notM : w ∉ M := by rw [hM_eq, Finset.mem_singleton]; exact hws
        have hex_lt : ∃ y ∈ I, Q.lt w y := by
          by_contra hall; push Not at hall
          exact hw_notM (Finset.mem_filter.mpr ⟨hwI, hall⟩)
        rcases hex_lt with ⟨y, hyI, hwy⟩
        have hI_eq : ({s₀, w} : Finset (Fin 3)) = I := Finset.eq_of_subset_of_card_le
          (fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hs₀I
            · rw [Finset.mem_singleton.mp hz]; exact hwI)
          (by rw [Finset.card_pair hws.symm, hI2])
        rw [← hI_eq, Finset.mem_insert, Finset.mem_singleton] at hyI
        have hws_lt : Q.lt w s₀ := by
          rcases hyI with rfl | rfl
          · exact hwy
          · exact False.elim (Q.lt_irrefl _ hwy)
        have hs₀_ge1 : 1 ≤ avgRank0 Q s₀ := by
          unfold avgRank0
          rw [le_div_iff₀ (Nat.cast_pos.mpr (extCount_pos Q)), one_mul]
          have hsum : ∑ _ ∈ linearExtensions Q, (1 : ℚ) ≤ ∑ σ ∈ linearExtensions Q, ((σ s₀).val : ℚ) :=
            Finset.sum_le_sum fun σ hσ => by
              have hlt := Fin.lt_def.mp ((mem_linearExtensions.mp hσ) w s₀ hws_lt)
              exact_mod_cast (by omega : 1 ≤ (σ s₀).val)
          rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
          exact hsum
        have hs1 : (1 : ℝ) ≤ (avgRank0 Q s₀ : ℝ) := by exact_mod_cast hs₀_ge1
        have hM1r : (1 : ℝ) ≤ (M.card : ℝ) := by exact_mod_cast hM_pos
        have hN1r : (1 : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast hN_pos
        linarith

theorem ak25b_slope_growth_cap_nonvacuous :
    ∃ (E : ℕ) (_ : 1 ≤ E) (t : ℕ) (r : ℕ → ℚ)
      (_ : (1 / 6000 : ℚ) ≤ r 0)
      (_ : ∀ k : ℕ, k + 2 < t →
        (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) * r k ≤ r (k + 1))
      (_ : ∀ k : ℕ, k + 1 < t → r k < (3 * E : ℚ)), True := by
  refine ⟨1, le_rfl, 3,
    fun k => (1 / 6000 : ℚ) * (1 + 1 / (4 * (akKBL2 1 : ℚ) + 5)) ^ k,
    by dsimp only; rw [pow_zero, mul_one],
    fun k _ => le_of_eq (by dsimp only; rw [pow_succ]; ring),
    fun k hk => ?_, trivial⟩
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · dsimp only; rw [pow_zero, mul_one]; norm_num
  · dsimp only; rw [pow_one]; unfold akKBL2; norm_num

theorem acpp_rigid_claim43_displacement_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (v : Fin (Fintype.card V) ≃ V)
      (i₀ k₀ k₁ k₂ : Fin (Fintype.card V))
      (_ : i₀.val = 0) (_ : k₁.val = k₀.val + 1) (_ : k₂.val = k₀.val + 2)
      (_ : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v i) ≤ avgRank0 P (v j))
      (_ : P.lt (v k₀) (v k₂))
      (_ : P.incomp (v k₀) (v k₁))
      (_ : P.incomp (v k₁) (v k₂))
      (_ : ∀ w : V, ¬ (P.lt (v k₀) w ∧ P.lt w (v k₂)))
      (_ : ∀ w : V,
        tripleBefore P (v k₁) w (v k₀) = 0 ∧ tripleBefore P (v k₂) w (v k₁) = 0)
      (_ : avgRank0 P (v k₂) ≤ avgRank0 P (v k₀) + 2)
      (_ : ∀ i : Fin (Fintype.card V),
        |avgRank0 P (v i) - (i.val : ℚ)| ≤
          max |avgRank0 P (v k₀) - (k₀.val : ℚ)|
              |avgRank0 P (v k₂) - (k₂.val : ℚ)|)
      (_ : posetBalance P ≤ (1 : ℚ) / 3), True := by
  rcases posetT_avgRank0_eval with ⟨havg0, havg1, havg2⟩
  have hv0 : vPosetT (f3 0 (by decide)) = (1 : Fin 3) := by
    have hc : finCongr (Fintype.card_fin 3) (f3 0 (by decide)) = (0 : Fin 3) := Fin.ext rfl
    change Equiv.swap (0 : Fin 3) 1 (finCongr (Fintype.card_fin 3) (f3 0 (by decide))) = 1
    rw [hc, Equiv.swap_apply_left]
  have hv1 : vPosetT (f3 1 (by decide)) = (0 : Fin 3) := by
    have hc : finCongr (Fintype.card_fin 3) (f3 1 (by decide)) = (1 : Fin 3) := Fin.ext rfl
    change Equiv.swap (0 : Fin 3) 1 (finCongr (Fintype.card_fin 3) (f3 1 (by decide))) = 0
    rw [hc, Equiv.swap_apply_right]
  have hv2 : vPosetT (f3 2 (by decide)) = (2 : Fin 3) := by
    have hc : finCongr (Fintype.card_fin 3) (f3 2 (by decide)) = (2 : Fin 3) := Fin.ext rfl
    change Equiv.swap (0 : Fin 3) 1 (finCongr (Fintype.card_fin 3) (f3 2 (by decide))) = 2
    rw [hc, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hfin3 : ∀ k : Fin (Fintype.card (Fin 3)),
      k = f3 0 (by decide) ∨ k = f3 1 (by decide) ∨ k = f3 2 (by decide) := by
    intro k
    have hk : k.val < 3 := by simpa [Fintype.card_fin] using k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hcases with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  refine ⟨Fin 3, inferInstance, inferInstance, posetT, vPosetT,
    f3 0 (by decide), f3 0 (by decide), f3 1 (by decide), f3 2 (by decide),
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_of_eq posetBalance_posetT, trivial⟩
  · intro i j hij
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · exact le_rfl
    · rw [hv0, hv1, havg1, havg0]; norm_num
    · rw [hv0, hv2, havg1, havg2]; norm_num
    · change (1 : ℕ) ≤ 0 at hij; omega
    · exact le_rfl
    · rw [hv1, hv2, havg0, havg2]; norm_num
    · change (2 : ℕ) ≤ 0 at hij; omega
    · change (2 : ℕ) ≤ 1 at hij; omega
    · exact le_rfl
  · rw [hv0, hv2]; decide
  · rw [hv0, hv1]; decide
  · rw [hv1, hv2]; decide
  · rw [hv0, hv2]; decide
  · rw [hv0, hv1, hv2]
    intro w
    have h12 : posetT.lt 1 2 := by decide
    fin_cases w
    · constructor
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.1
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.2
    · constructor
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.2
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ hσ h; exact lt_asymm h.1 ((mem_linearExtensions.mp hσ) 1 2 h12)
    · constructor
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ hσ h; exact lt_asymm h.2 ((mem_linearExtensions.mp hσ) 1 2 h12)
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.1
  · rw [hv0, hv2, havg1, havg2]; norm_num
  · intro i
    rw [hv0, hv2, havg1, havg2]
    rcases hfin3 i with rfl | rfl | rfl
    · rw [hv0, havg1]; dsimp [f3]; norm_num
    · rw [hv1, havg0]; dsimp [f3]; norm_num
    · rw [hv2, havg2]; dsimp [f3]; norm_num

theorem ak25b_quarter_pair_range_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P Q : FinPoset V) (A₀ B₀ A' B' I_A I_B : Finset V) (ε₁ : ℚ) (E : ℕ)
      (_ : 0 < ε₁) (_ : ε₁ ≤ 1)
      (_ : (1680 : ℚ) / ε₁ ≤ (E : ℚ))
      (_ : A₀.Nonempty) (_ : A₀.card ≤ B₀.card)
      (_ : A' ⊆ A₀)
      (_ : A₀.card ≤ 2 * A'.card) (_ : B₀.card ≤ 2 * B'.card)
      (_ : B' ⊆ I_B)
      (_ : I_A.card * I_B.card ≤ 4 * (A'.card * B'.card))
      (_ : ∀ x ∈ A₀, rankVar P x ≤ 603 / ε₁ ^ 2)
      (_ : (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ ∑ x ∈ A', rankVar P x)
      (_ : 2 * akKML E < B'.card →
        (80 * E * I_A.card ≤ I_B.card →
          ∀ x ∈ A', ∀ k : Fin (Fintype.card V), rankProb Q x k ≤ 1 / (E : ℚ)) ∧
        (I_B.card < 80 * E * I_A.card →
          ∃ (t : ℕ) (r : ℕ → ℚ),
            (A'.filter (fun x => ¬ ∀ k : Fin (Fintype.card V),
              rankProb Q x k ≤ 1 / (E : ℚ))).card ≤ 2 * akC E * t ∧
            (1 / 6000 : ℚ) ≤ r 0 ∧
            (∀ k : ℕ, k + 2 < t →
              (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) * r k ≤ r (k + 1)) ∧
            (∀ k : ℕ, k + 1 < t → r k < (3 * E : ℚ)))), True := by
  refine ⟨Fin 1, inferInstance, inferInstance, FinPoset.singleton, FinPoset.singleton,
    {0}, {0}, {0}, {0}, {0}, {0}, 1, 1680, by norm_num, le_rfl, by norm_num,
    ⟨0, Finset.mem_singleton_self 0⟩, le_rfl, Finset.Subset.refl _, by decide, by decide,
    Finset.Subset.refl _, by decide, ?_, ?_, ?_, trivial⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx, rankVar_singleton_zero]; norm_num
  · rw [Finset.sum_singleton, rankVar_singleton_zero]; norm_num
  · intro hgt
    have h4 : 4 ≤ akKML 1680 := akKML_ge_four (by decide)
    rw [Finset.card_singleton] at hgt
    omega

theorem acpp_canopy_cond_height_loss_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ACPPOrderPolytopeHyp P dev win)
      (v_ord : Fin (Fintype.card V) ≃ V)
      (_ : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v_ord i) ≤ avgRank0 P (v_ord j))
      (k₀ : ℕ) (hk₀ : k₀ + 1 < Fintype.card V)
      (G τ η ℓ : ℝ) (j₀ : ℕ)
      (_ : G = (avgRank0 P (v_ord ⟨k₀ + 1, hk₀⟩) : ℝ) -
        (avgRank0 P (v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩) : ℝ))
      (_ : 0 < G)
      (_ : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
        (avgRank0 P (v_ord ⟨i + 1, hi⟩) : ℝ) -
          (avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ) ≤ G)
      (_ : 0 < τ) (_ : 0 < η) (_ : η < 1) (_ : 0 < ℓ)
      (_ : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ)
      (_ : (j₀ : ℝ) * G ≤ ℓ)
      (_ : canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)), True := by
  rcases chain2_basic_eval with ⟨_, havg0, havg1, hbal0, _⟩
  let v2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  have hmono : ∀ i j : Fin (Fintype.card (Fin 2)), i ≤ j →
      avgRank0 (FinPoset.chain 2) (v2 i) ≤ avgRank0 (FinPoset.chain 2) (v2 j) := by
    intro i j hij
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; simp only [Fintype.card_fin] at this; omega
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; simp only [Fintype.card_fin] at this; omega
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [show v2 i = 0 from Fin.ext hi, show v2 j = 0 from Fin.ext hj]
    · rw [show v2 i = 0 from Fin.ext hi, show v2 j = 1 from Fin.ext hj, havg0, havg1]; norm_num
    · have : i.val ≤ j.val := hij; omega
    · rw [show v2 i = 1 from Fin.ext hi, show v2 j = 1 from Fin.ext hj]
  have he_lo : (2 : ℝ) ≤ Real.exp 1 := by
    have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have he_hi : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hbal : (posetBalance (FinPoset.chain 2) : ℝ) ≤ Real.exp (-1) - 1 / 4 := by
    rw [hbal0]; push_cast
    have hinv : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
    linarith
  have hconc : canopyConcentrationAt 1 (1 / 4) 10000 <
      (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := by
    unfold canopyConcentrationAt
    have hsq : Real.sqrt ((10000 : ℕ) : ℝ) = 100 := by
      rw [show ((10000 : ℕ) : ℝ) = (100 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hs3_lt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpow : Real.exp 25 = (Real.exp 1) ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_neg25 : Real.exp (-(1 / 4 : ℝ) * 100) ≤ 1 / (2 : ℝ) ^ 25 := by
      rw [show -(1 / 4 : ℝ) * 100 = -25 by norm_num, Real.exp_neg, hpow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) he_lo 25)
    have hA : 2 * Real.exp 1 * (1 + Real.sqrt 3 * 1 / (1 / 4 : ℝ)) ≤
        2 * 3 * (1 + 2 * 1 / (1 / 4 : ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have hB : 2 * Real.exp 1 * (1 + Real.sqrt 3 * 1 / (1 / 4 : ℝ)) *
          (1 + 2 * 100 / (1 / 4 : ℝ) + 2 / (1 / 4 : ℝ) ^ 2) ≤
        2 * 3 * (1 + 2 * 1 / (1 / 4 : ℝ)) *
          (1 + 2 * 100 / (1 / 4 : ℝ) + 2 / (1 / 4 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hA (by norm_num)
    have hprod := mul_le_mul hB hexp_neg25 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hnum : 2 * 3 * (1 + 2 * 1 / (1 / 4 : ℝ)) *
          (1 + 2 * 100 / (1 / 4 : ℝ) + 2 / (1 / 4 : ℝ) ^ 2) * (1 / (2 : ℝ) ^ 25) <
        (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := by norm_num
    linarith
  have hk₀ : 0 + 1 < Fintype.card (Fin 2) := by rw [Fintype.card_fin]; decide
  refine ⟨Fin 2, inferInstance, inferInstance, FinPoset.chain 2, fun _ _ => 1, fun _ => 1,
    chain2_orderPolytope_hyp, v2, hmono, 0, hk₀,
    1, 1 / 4, 1 / 2, 10000, 10000, ?_, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, hbal, by norm_num, hconc, trivial⟩
  · rw [show v2 ⟨0 + 1, hk₀⟩ = (1 : Fin 2) from Fin.ext rfl,
      show v2 ⟨0, Nat.lt_of_succ_lt hk₀⟩ = (0 : Fin 2) from Fin.ext rfl, havg1, havg0]
    push_cast; norm_num
  · intro i hi
    have hi0 : i = 0 := by have := Fintype.card_fin 2; omega
    subst hi0
    rw [show v2 ⟨0 + 1, hi⟩ = (1 : Fin 2) from Fin.ext rfl,
      show v2 ⟨0, Nat.lt_of_succ_lt hi⟩ = (0 : Fin 2) from Fin.ext rfl, havg1, havg0]
    push_cast; norm_num

theorem acpp_canopy_cond_height_loss_cited_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (v_ord : Fin (Fintype.card V) ≃ V)
      (_ : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v_ord i) ≤ avgRank0 P (v_ord j))
      (k₀ : ℕ) (hk₀ : k₀ + 1 < Fintype.card V)
      (G τ η ℓ : ℝ) (j₀ : ℕ)
      (_ : G = (avgRank0 P (v_ord ⟨k₀ + 1, hk₀⟩) : ℝ) -
        (avgRank0 P (v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩) : ℝ))
      (_ : 0 < G)
      (_ : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
        (avgRank0 P (v_ord ⟨i + 1, hi⟩) : ℝ) -
          (avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ) ≤ G)
      (_ : 0 < τ) (_ : 0 < η) (_ : η < 1) (_ : 0 < ℓ)
      (_ : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ)
      (_ : (j₀ : ℝ) * G ≤ ℓ)
      (_ : canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)), True := by
  rcases acpp_canopy_cond_height_loss_nonvacuous with
    ⟨V, hF, hD, P, dev, win, _, v_ord, hmono, k₀, hk₀, G, τ, η, ℓ, j₀,
      hG_eq, hG_pos, hG_max, hτ, hη0, hη1, hℓ, hbal, hj₀, hconc, _⟩
  exact ⟨V, hF, hD, P, dev, win, v_ord, hmono, k₀, hk₀, G, τ, η, ℓ, j₀,
    hG_eq, hG_pos, hG_max, hτ, hη0, hη1, hℓ, hbal, hj₀, hconc, trivial⟩

theorem acpp_canopy_antichain_pair_transfer_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ACPPOrderPolytopeHyp P dev win)
      (B : Finset V)
      (_ : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y)
      (_ : 2 ≤ B.card)
      (G τ c_ell η : ℝ)
      (_ : 0 < τ) (_ : η < 1) (_ : 1 < G)
      (_ : 0 < (1 - η) ^ 2 * G ^ 2 - 1)
      (_ : (1 - η) * G ≤ 2 * (B.card : ℝ) - 1)
      (_ : ∀ x ∈ B, ∀ y ∈ B,
        (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2), True := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hB_anti : ∀ x ∈ ({0, 1} : Finset (Fin 3)), ∀ y ∈ ({0, 1} : Finset (Fin 3)),
      x ≠ y → posetT.incomp x y := by
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact False.elim (hne rfl)
      · rw [Finset.mem_singleton.mp hy1]; decide
    · have hx1' := Finset.mem_singleton.mp hx1; subst hx1'
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · decide
      · have hy1' := Finset.mem_singleton.mp hy1; subst hy1'; exact False.elim (hne rfl)
  refine ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1,
    posetT_orderPolytope_hyp, {0, 1}, hB_anti, by decide, 4, 1, 10, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show ({0, 1} : Finset (Fin 3)).card = 2 by decide]; push_cast; norm_num, ?_, trivial⟩
  intro x _ y _
  have hy2 : (avgRank0 posetT y : ℝ) ≤ 2 := by exact_mod_cast (avgRank0_fin3_bounds posetT y).2
  have hx0 : (0 : ℝ) ≤ (avgRank0 posetT x : ℝ) := by exact_mod_cast (avgRank0_fin3_bounds posetT x).1
  have hsq : (1 : ℝ) ≤ (Real.log 4) ^ 2 := by nlinarith
  nlinarith

theorem acpp_canopy_antichain_pair_transfer_cited_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (B : Finset V)
      (_ : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y)
      (_ : 2 ≤ B.card)
      (G τ c_ell η : ℝ)
      (_ : 0 < τ) (_ : η < 1) (_ : 1 < G)
      (_ : 0 < (1 - η) ^ 2 * G ^ 2 - 1)
      (_ : (1 - η) * G ≤ 2 * (B.card : ℝ) - 1)
      (_ : ∀ x ∈ B, ∀ y ∈ B,
        (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2), True := by
  rcases acpp_canopy_antichain_pair_transfer_nonvacuous with
    ⟨V, hF, hD, P, dev, win, _, B, hanti, hcard, G, τ, c_ell, η, hτ, hη, hG, hden, hBge, hspan, _⟩
  exact ⟨V, hF, hD, P, dev, win, B, hanti, hcard, G, τ, c_ell, η, hτ, hη, hG, hden, hBge, hspan, trivial⟩

theorem acpp_large_width_canopy_lower_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ACPPOrderPolytopeHyp P dev win)
      (K : ℕ) (_ : 1 ≤ K) (G₀ τ c_ell η : ℝ)
      (_ : 0 < τ) (_ : τ < Real.exp (-1))
      (_ : 0 < η) (_ : η < 1) (_ : 0 < c_ell) (_ : 1 < G₀)
      (_ : 2 * Real.sqrt 3 * G₀ / τ ≤ (K : ℝ))
      (_ : ∀ G : ℝ, G₀ ≤ G →
        (∃ j₀ : ℕ, (j₀ : ℝ) * G ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2 ∧
          canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)) ∧
        canopyDeficit G τ c_ell η < τ ∧
        1 < (1 - η) * G), True := by
  have hmarg := tightened_canopy_certificates.2.1.2.2
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  refine ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1,
    posetT_orderPolytope_hyp, K_BFT_dagger, by unfold K_BFT_dagger; omega,
    40800000, 90057 / 1000000, 59 / 10, 1 / 22,
    by norm_num, by linarith, by norm_num, by norm_num, by norm_num, by norm_num,
    K_dagger_thresholds_exact_ceil.2.2.2.1, ?_, trivial⟩
  intro G hG
  rcases tightened_canopy_uniform.2.1 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
  refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, by linarith⟩
  have hm := mul_le_mul_of_nonneg_right hj₀_hi (by linarith : (0 : ℝ) ≤ G)
  have hrew : (59 / 10 : ℝ) * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 * G =
      (59 / 10 : ℝ) * G * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 := by ring
  linarith

theorem acpp_large_width_canopy_lower_bound_cited_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (K : ℕ) (_ : 1 ≤ K) (G₀ τ c_ell η : ℝ)
      (_ : 0 < τ) (_ : τ < Real.exp (-1))
      (_ : 0 < η) (_ : η < 1) (_ : 0 < c_ell) (_ : 1 < G₀)
      (_ : 2 * Real.sqrt 3 * G₀ / τ ≤ (K : ℝ))
      (_ : ∀ G : ℝ, G₀ ≤ G →
        (∃ j₀ : ℕ, (j₀ : ℝ) * G ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2 ∧
          canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)) ∧
        canopyDeficit G τ c_ell η < τ ∧
        1 < (1 - η) * G), True := by
  rcases acpp_large_width_canopy_lower_bound_nonvacuous with
    ⟨V, hF, hD, P, dev, win, _, K, hK, G₀, τ, c_ell, η, hτ0, hτ1, hη0, hη1, hc, hG₀, hKge, hcert, _⟩
  exact ⟨V, hF, hD, P, dev, win, K, hK, G₀, τ, c_ell, η, hτ0, hτ1, hη0, hη1, hc, hG₀, hKge, hcert, trivial⟩

theorem global_bft_tower_conditional_assembly_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
      (_ : ACPPOrderPolytopeHyp P dev win)
      (_ : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm),
    posetT_orderPolytope_hyp, posetT_ak25b_bft_dagger_hyp, trivial⟩

theorem global_bft_tower_conditional_assembly_cited_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm), trivial⟩

theorem global_bft_tower_conditional_assembly_cited_ak_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
      (_ : ACPPOrderPolytopeHyp P dev win), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm), posetT_orderPolytope_hyp, trivial⟩

theorem global_bft_tower_conditional_assembly_cited_op_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
      (_ : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm), posetT_ak25b_bft_dagger_hyp, trivial⟩

theorem global_base_bft_tower_conditional_assembly_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
      (_ : ACPPOrderPolytopeHyp P dev win)
      (_ : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm),
    posetT_orderPolytope_hyp, posetT_ak25b_bft_hyp, trivial⟩

theorem global_base_bft_tower_conditional_assembly_cited_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm), trivial⟩

theorem global_base_bft_tower_conditional_assembly_cited_ak_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
      (_ : ACPPOrderPolytopeHyp P dev win), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm), posetT_orderPolytope_hyp, trivial⟩

theorem global_base_bft_tower_conditional_assembly_cited_op_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (_ : V → V → ℝ) (_ : V → ℝ)
      (_ : ∃ x y : V, P.incomp x y)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
      (_ : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, fun _ _ => 3, fun _ => 1, ⟨0, 1, by decide⟩,
    Or.inl (le_of_eq posetBalance_posetT.symm), posetT_ak25b_bft_hyp, trivial⟩

theorem rankVar_le_of_logConcave_mode_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (x : V) (m : Fin (Fintype.card V)) (ε₁ : ℚ)
      (_ : 0 < ε₁) (_ : ε₁ ≤ rankProb P x m)
      (_ : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ rankProb P x m)
      (_ : IsLogConcaveSeq (rankProb P x)), True := by
  refine ⟨Fin 1, inferInstance, inferInstance, FinPoset.singleton, 0,
    ⟨0, by rw [Fintype.card_fin]; decide⟩, 1,
    by norm_num, le_of_eq rankProb_singleton_zero.symm, ?_, ?_, trivial⟩
  · intro k
    have hk : k = ⟨0, by rw [Fintype.card_fin]; decide⟩ :=
      Fin.ext (by dsimp; have := k.isLt; simp only [Fintype.card_fin] at this; omega)
    rw [hk]
  · refine ⟨fun k => rankProb_nonneg _ _ k, fun i hi => ?_, fun i j k _ _ hi _ => ?_⟩
    · simp only [Fintype.card_fin] at hi; omega
    · have hji : j = i :=
        Fin.ext (by have := i.isLt; have := j.isLt; simp only [Fintype.card_fin] at *; omega)
      rwa [hji]

theorem rankVar_gt_of_max_rankProb_le_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (x : V) (ε₂ : ℚ)
      (_ : 0 < ε₂) (_ : ε₂ ≤ (1 : ℚ) / 12)
      (_ : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ ε₂), True :=
  ⟨Fin 12, inferInstance, inferInstance, antichain12, 0, 1 / 12,
    by norm_num, le_rfl, fun k => le_of_eq (rankProb_antichain12_eq k), trivial⟩

theorem variance_averaging_exists_heavy_mode_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (Q : FinPoset V) (A₀ A' : Finset V) (ε₁ : ℚ) (E : ℕ)
      (_ : 0 < ε₁) (_ : ε₁ ≤ 1) (_ : (1680 : ℚ) / ε₁ ≤ (E : ℚ))
      (_ : A'.Nonempty) (_ : A₀.card ≤ 2 * A'.card)
      (_ : (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ (A₀.card : ℚ) * (603 / ε₁ ^ 2)), True :=
  ⟨Fin 1, inferInstance, inferInstance, FinPoset.singleton, {0}, {0}, 1, 1680,
    by norm_num, le_rfl, by norm_num, ⟨0, Finset.mem_singleton_self 0⟩, by decide,
    by rw [Finset.sum_singleton, rankVar_singleton_zero, Finset.card_singleton]; norm_num, trivial⟩

theorem ak_constants_quantitative_bounds_nonvacuous :
    ∃ (E : ℕ) (_ : 1 ≤ E), True :=
  ⟨1, le_rfl, trivial⟩

theorem E_BFT_at_exact_ceil_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem ak25b_quantitative_range_bridge_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (K : ℕ) (ε₀ : ℚ) (E : ℕ)
      (_ : 0 < ε₀) (_ : ε₀ ≤ (1 : ℚ) / 2)
      (_ : (1680 : ℚ) / (2 * ε₀) ^ (K ^ 2) ≤ (E : ℚ))
      (_ : posetWidthLe P K) (_ : posetBalance P ≤ (1 : ℚ) / 2 - ε₀)
      (_ : AK25bQuantitativeHyp P K ε₀ E) (v : V), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, 2, 1 / 6, E_one_third_at 4,
    by norm_num, by norm_num, le_of_eq (E_BFT_at_exact_ceil 4).1.symm,
    posetWidthLe_posetT, by rw [posetBalance_posetT]; norm_num, posetT_ak25b_hyp, (0 : Fin 3), trivial⟩

-- Auxiliary test omitting `AK25bQuantitativeHyp` (distinct from the registered witness `ak25b_quantitative_range_bridge_nonvacuous` above, which retains it).
theorem ak25b_quantitative_range_bridge_cited_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (K : ℕ) (ε₀ : ℚ) (E : ℕ)
      (_ : 0 < ε₀) (_ : ε₀ ≤ (1 : ℚ) / 2)
      (_ : (1680 : ℚ) / (2 * ε₀) ^ (K ^ 2) ≤ (E : ℚ))
      (_ : posetWidthLe P K) (_ : posetBalance P ≤ (1 : ℚ) / 2 - ε₀)
      (v : V), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, 2, 1 / 6, E_one_third_at 4,
    by norm_num, by norm_num, le_of_eq (E_BFT_at_exact_ceil 4).1.symm,
    posetWidthLe_posetT, by rw [posetBalance_posetT]; norm_num, (0 : Fin 3), trivial⟩

theorem ak25b_range_bridge_specializations_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : FinPoset V), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, trivial⟩

theorem canopy_deficit_from_antichain_telescoping_nonvacuous :
    ∃ (b : ℕ) (hb : 2 ≤ b) (h a : Fin b → ℝ) (G τ c_ell η δ : ℝ)
      (_ : 0 < τ) (_ : η < 1) (_ : 1 < G) (_ : 0 < (1 - η) ^ 2 * G ^ 2 - 1)
      (_ : h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ ≤
        h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩)
      (_ : h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩ -
        h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2)
      (_ : ∀ i, 0 < a i) (_ : (b : ℝ) ^ 2 / 2 ≤ ∑ i : Fin b, a i)
      (_ : (1 - η) * G ≤ 2 * (b : ℝ) - 1)
      (_ : ∀ j : Fin (b - 1),
        Real.exp (-1) -
          Real.sqrt 3 *
            ((h ⟨j.val + 1,
               Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
                 (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩ -
              h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le b 1)⟩) /
             max (a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le b 1)⟩)
                 (a ⟨j.val + 1,
                   Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
                     (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩)) ≤ δ),
      True := by
  refine ⟨2, le_rfl, fun _ => 0, fun _ => 1, 2, 1, 1, 1 / 4, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    by simp only [sub_self]; positivity,
    fun _ => by norm_num,
    by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num,
    by norm_num, fun _ => ?_, trivial⟩
  have he1 : Real.exp (-1) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    simpa using h
  simp only [sub_self, zero_div, mul_zero, sub_zero]
  exact he1

theorem acpp_claim25_imp_caseDQuad_nonvacuous :
    ∃ (R S : ℚ) (_ : 0 < S) (_ : S < (4 : ℚ) / 5) (_ : 0 ≤ R) (_ : R ≤ S)
      (_ : (7 : ℝ) ≤ (S : ℝ) * (9 + acppClaim25F (1 - (R : ℝ) / (S : ℝ)))), True := by
  refine ⟨1 / 2, 7 / 10, by norm_num, by norm_num, by norm_num, by norm_num, ?_, trivial⟩
  unfold acppClaim25F
  have hsqrt : (4 / 7 : ℝ) < Real.sqrt ((1 - ((1 / 2 : ℚ) : ℝ) / ((7 / 10 : ℚ) : ℝ)) ^ 2 + 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]
    push_cast; norm_num
  have hle_max : (7 / 2 : ℝ) * Real.sqrt ((1 - ((1 / 2 : ℚ) : ℝ) / ((7 / 10 : ℚ) : ℝ)) ^ 2 + 1 / 4) - 1 / 4 ≤
      max ((7 / 2 : ℝ) * Real.sqrt ((1 - ((1 / 2 : ℚ) : ℝ) / ((7 / 10 : ℚ) : ℝ)) ^ 2 + 1 / 4) - 1 / 4)
          ((7 / 2 : ℝ) * (1 - ((1 / 2 : ℚ) : ℝ) / ((7 / 10 : ℚ) : ℝ))) :=
    le_max_left _ _
  push_cast at hsqrt hle_max ⊢
  linarith

theorem adjacent_inversions_imp_rigid_structure_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (x y z : V)
      (_ : P.lt x z) (_ : P.incomp x y) (_ : P.incomp y z)
      (_ : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
      (_ : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0), True := by
  refine ⟨Fin 3, inferInstance, inferInstance, posetT, 1, 0, 2,
    by decide, by decide, by decide, by decide, ?_, trivial⟩
  intro w
  have h12 : posetT.lt 1 2 := by decide
  fin_cases w
  · constructor
    · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ h; exact lt_irrefl _ h.1
    · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ h; exact lt_irrefl _ h.2
  · constructor
    · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ h; exact lt_irrefl _ h.2
    · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ h; exact lt_asymm h.1 ((mem_linearExtensions.mp hσ) 1 2 h12)
  · constructor
    · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ hσ h; exact lt_asymm h.2 ((mem_linearExtensions.mp hσ) 1 2 h12)
    · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ h; exact lt_irrefl _ h.1

theorem acpp_rigid_displacement_imp_M_div_six_nonvacuous :
    ∃ (a M : ℚ) (_ : a < (1 : ℚ) / 3) (_ : 0 < M)
      (_ : M ≤ a - (1 - a) * (1 - 3 * a) / (1 - 2 * a)), True :=
  ⟨3 / 10, 1 / 8, by norm_num, by norm_num, by norm_num, trivial⟩

theorem acpp_small_range_poset_bridge_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (P : FinPoset V) (D : ℕ) (_ : 7 ≤ D) (_ : ∀ v : V, incompDeg P v ≤ D)
      (_ : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P), True :=
  ⟨Fin 3, inferInstance, inferInstance, posetT, 7, le_rfl, by decide,
    Or.inl (le_of_eq posetBalance_posetT.symm), trivial⟩

theorem spOfNonemptyBlocks_iso_iff_nonvacuous :
    ∃ (_ _ : Bool) (_ _ : List Bool), True :=
  ⟨true, true, [], [], trivial⟩

theorem tFamily_existsUnique_canonical_iso_nonvacuous :
    ∃ (P : SPPoset) (_ : P.IsInTFamily), True := by
  refine ⟨spT, ⟨SPPoset.IsInTFamilyOrChain.tBlock ?_, fun h => by cases h⟩, trivial⟩
  exact Or.inl ⟨rfl, rfl, SPPoset.IsChain.ordinalSum .atom .atom⟩

theorem tFamily_unlabeled_iso_classes_equiv_fin_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨7, trivial⟩

theorem vajda_lucas_identity_signed_nonvacuous :
    ∃ (n i : ℕ) (_ : i + 1 < n), True :=
  ⟨6, 4, by decide, trivial⟩

theorem card_orderIdeals_fibPoset_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨3, by decide, trivial⟩

theorem fibPoset_boundary_slaveSets_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem fibPoset_pairBalance_signed_and_unique_boundary_nonvacuous :
    ∃ (n : ℕ) (_ : 3 ≤ n) (i : ℕ) (_ : i + 1 < n), True :=
  ⟨6, by decide, 4, by decide, trivial⟩

/-! ## Affirmative & Negative Definition Calibration Tests: Core Posets -/

theorem sanity_FinPoset_aff : ∃ P : FinPoset (Fin 2), P.lt 0 1 :=
  ⟨FinPoset.chain 2, show (0 : Fin 2) < 1 by decide⟩

theorem sanity_FinPoset_neg : ¬ ∃ P : FinPoset (Fin 1), P.lt 0 0 :=
  fun ⟨P, h⟩ => P.lt_irrefl 0 h

theorem sanity_FinPoset_incomp_aff : FinPoset.incomp posetT 0 1 := by decide

theorem sanity_FinPoset_incomp_neg : ¬ FinPoset.incomp posetT 1 2 := by decide

theorem sanity_FinPoset_ofPartialOrder_aff :
    (FinPoset.ofPartialOrder (Fin 3)).lt 0 2 :=
  show (0 : Fin 3) < 2 by decide

theorem sanity_FinPoset_ofPartialOrder_neg :
    ¬ (FinPoset.ofPartialOrder (Fin 3)).lt 2 0 :=
  show ¬ ((2 : Fin 3) < 0) by decide

theorem sanity_FinPoset_ofStrictRel_aff :
    (FinPoset.ofStrictRel (fun a b : Fin 2 => a < b) (fun _ _ => inferInstance)
      (fun _ => lt_irrefl _) (fun {_ _ _} h1 h2 => lt_trans h1 h2)).lt 0 1 :=
  show (0 : Fin 2) < 1 by decide

theorem sanity_FinPoset_ofStrictRel_neg :
    ¬ (FinPoset.ofStrictRel (fun a b : Fin 2 => a < b) (fun _ _ => inferInstance)
      (fun _ => lt_irrefl _) (fun {_ _ _} h1 h2 => lt_trans h1 h2)).lt 1 0 :=
  show ¬ ((1 : Fin 2) < 0) by decide

theorem sanity_isStrictPosetBool_aff : isStrictPosetBool ltBoolF5 = true :=
  isStrictPosetBool_F5

theorem sanity_isStrictPosetBool_neg :
    isStrictPosetBool (fun _ _ : Fin 2 => true) ≠ true := by decide

theorem sanity_FinPoset_ofBoolLt_aff :
    (FinPoset.ofBoolLt ltBoolF5 isStrictPosetBool_F5).lt 0 2 :=
  show ltBoolF5 0 2 = true by decide

theorem sanity_FinPoset_ofBoolLt_neg :
    ¬ (FinPoset.ofBoolLt ltBoolF5 isStrictPosetBool_F5).lt 0 1 :=
  show ¬ (ltBoolF5 0 1 = true) by decide

theorem sanity_FinPoset_singleton_aff : extCount FinPoset.singleton = 1 :=
  SPPoset.extCount_atom

theorem sanity_FinPoset_singleton_neg : extCount FinPoset.singleton ≠ 2 := by
  rw [sanity_FinPoset_singleton_aff]
  norm_num

theorem sanity_FinPoset_ordinalSum_aff :
    extCount (FinPoset.singleton.ordinalSum FinPoset.singleton) = 1 := by
  rw [extCount_ordinalSum, sanity_FinPoset_singleton_aff]

theorem sanity_FinPoset_ordinalSum_neg :
    extCount (FinPoset.singleton.ordinalSum FinPoset.singleton) ≠ 2 := by
  rw [sanity_FinPoset_ordinalSum_aff]
  norm_num

theorem sanity_FinPoset_parallelSum_aff :
    extCount (FinPoset.singleton.parallelSum FinPoset.singleton) = 2 := by
  rw [extCount_parallelSum, sanity_FinPoset_singleton_aff, Fintype.card_fin]
  decide

theorem sanity_FinPoset_parallelSum_neg :
    extCount (FinPoset.singleton.parallelSum FinPoset.singleton) ≠ 1 := by
  rw [sanity_FinPoset_parallelSum_aff]
  norm_num

theorem sanity_ltBoolF5_aff : ltBoolF5 0 2 = true := rfl

theorem sanity_ltBoolF5_neg : ltBoolF5 0 1 ≠ true := by decide

theorem sanity_posetF5_aff : extCount posetF5 = 8 := extCount_posetF5

theorem sanity_ltBoolSP7_aff : ltBoolSP7 1 2 = true := rfl

theorem sanity_ltBoolSP7_neg : ltBoolSP7 6 2 ≠ true := by decide

theorem sanity_posetSP7_aff : extCount posetSP7 = 63 := extCount_posetSP7

theorem sanity_posetSP7_neg : posetBalance posetSP7 ≠ (1 : ℚ) / 3 := by
  rw [posetBalance_posetSP7]
  norm_num

/-! ## Affirmative & Negative Definition Calibration Tests: Linear Extensions & Neighborhoods -/

theorem sanity_IsLinearExtension_aff :
    IsLinearExtension (FinPoset.chain 2) (finCongr (Fintype.card_fin 2).symm) := by
  intro x y h
  change x.val < y.val at h
  rw [Fin.lt_def, finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
  exact h

theorem sanity_IsLinearExtension_neg :
    ¬ IsLinearExtension (FinPoset.chain 2)
      ((Equiv.swap (0 : Fin 2) 1).trans (finCongr (Fintype.card_fin 2).symm)) := by
  intro h
  have hlt := h 0 1 (show (0 : Fin 2) < 1 by decide)
  rw [Fin.lt_def] at hlt
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    finCongr_apply, Fin.val_cast] at hlt
  exact absurd hlt (by decide)

theorem sanity_linearExtensions_aff : (linearExtensions posetT).card = 3 :=
  extCount_posetT

theorem sanity_linearExtensions_neg : (linearExtensions posetT).card ≠ 2 := by
  change extCount posetT ≠ 2
  rw [extCount_posetT]
  norm_num

theorem sanity_pairBefore_aff : pairBefore posetT 0 2 = 2 :=
  pairBefore_posetT_0_2

theorem sanity_pairBefore_neg : pairBefore posetT 0 2 ≠ 1 := by
  rw [pairBefore_posetT_0_2]
  norm_num

theorem sanity_tripleBefore_aff : tripleBefore posetF5 1 3 2 = 2 :=
  tripleBefore_posetF5_1_3_2

theorem sanity_tripleBefore_neg : tripleBefore posetF5 1 3 2 ≠ 1 := by
  rw [tripleBefore_posetF5_1_3_2]
  norm_num

theorem sanity_pairProb_aff : pairProb posetT 0 2 = (2 : ℚ) / 3 := by
  unfold pairProb
  rw [pairBefore_posetT_0_2, extCount_posetT]
  norm_num

theorem sanity_pairProb_neg : pairProb posetT 0 2 ≠ (1 : ℚ) / 2 := by
  rw [sanity_pairProb_aff]
  norm_num

theorem sanity_pairBalance_aff : pairBalance posetT 0 2 = (1 : ℚ) / 3 :=
  pairBalance_posetT_0_2

theorem sanity_incompBool_aff : incompBool posetT 0 2 = true := by decide

theorem sanity_incompBool_neg : incompBool posetT 1 2 ≠ true := by decide

theorem sanity_incompPairs_aff : ((0 : Fin 3), (2 : Fin 3)) ∈ incompPairs posetT := by decide

theorem sanity_incompPairs_neg : ¬ (((1 : Fin 3), (2 : Fin 3)) ∈ incompPairs posetT) := by decide

theorem sanity_posetT_balance : posetBalance posetT = (1 : ℚ) / 3 :=
  posetBalance_posetT

theorem sanity_incompNbhd_aff : (2 : Fin 3) ∈ incompNbhd posetT 0 := by decide

theorem sanity_incompNbhd_neg : ¬ ((2 : Fin 3) ∈ incompNbhd posetT 1) := by decide

theorem sanity_incompDeg_aff : incompDeg posetT 0 = 2 := by decide

theorem sanity_incompDeg_neg : incompDeg posetT 0 ≠ 1 := by decide

theorem sanity_lowerSet_aff : (1 : Fin 3) ∈ lowerSet posetT 2 := by decide

theorem sanity_lowerSet_neg : ¬ ((0 : Fin 3) ∈ lowerSet posetT 2) := by decide

theorem sanity_upperSet_aff : (2 : Fin 3) ∈ upperSet posetT 1 := by decide

theorem sanity_upperSet_neg : ¬ ((2 : Fin 3) ∈ upperSet posetT 0) := by decide

theorem sanity_minElems_aff : (minElems posetT).card = 2 := by decide

theorem sanity_minElems_neg : ¬ ((2 : Fin 3) ∈ minElems posetT) := by decide

theorem sanity_avgRank0_aff : avgRank0 FinPoset.singleton 0 = 0 := by
  unfold avgRank0
  have hzero : ∀ σ ∈ linearExtensions FinPoset.singleton, ((σ 0).val : ℚ) = 0 := by
    intro σ _
    have hlt : (σ 0).val < 1 := by simpa [Fintype.card_fin] using (σ 0).isLt
    have h0 : (σ 0).val = 0 := by omega
    rw [h0, Nat.cast_zero]
  rw [Finset.sum_eq_zero hzero, zero_div]

theorem sanity_avgRank0_neg : avgRank0 posetT 0 ≠ 0 := by
  intro heq
  have h := (min_incomparability_average posetT 2 (by decide) (by decide) 0).2
  rw [heq] at h
  norm_num at h

theorem sanity_totalSlotBound_seven : totalSlotBound 7 = 2064384 :=
  totalSlotBound_seven

theorem sanity_totalSlotBound_neg : totalSlotBound 7 ≠ 2064383 := by
  rw [totalSlotBound_seven]
  norm_num

theorem sanity_oneNbhdDeletionSet_aff : (oneNbhdDeletionSet posetF5 2 1 3).card = 2 := by decide

theorem sanity_oneNbhdDeletionSet_neg :
    ¬ ((0 : Fin 5) ∈ oneNbhdDeletionSet posetF5 2 1 3) := by decide

/-! ## Affirmative & Negative Definition Calibration Tests: Barrier Constants & Towers -/

theorem sanity_rOneNbhd_aff : rOneNbhd 7 = 1 / 2064384 := by
  unfold rOneNbhd
  rw [totalSlotBound_seven]
  norm_num

theorem sanity_rOneNbhd_neg : rOneNbhd 7 ≠ 1 := by
  rw [sanity_rOneNbhd_aff]
  norm_num

theorem sanity_etaStar_aff : etaStar 7 = 103 / 1720320000 :=
  etaStar_seven

theorem sanity_etaACPP_aff : etaACPP 7 = 1 / (12 * 8 ^ 24) :=
  etaACPP_seven

theorem sanity_etaACPP_neg : etaACPP 7 ≠ etaStar 7 := by
  rw [etaACPP_seven, etaStar_seven]
  norm_num

theorem sanity_cBFT_aff : (27 / 100 : ℝ) < cBFT := by
  have h := cBFT_rat_bracket.1
  unfold cBFTLo sqrt5Hi at h
  push_cast at h
  linarith

theorem sanity_cBFT_neg : cBFT ≠ (1 : ℝ) / 3 := by
  intro heq
  have h := cBFT_rat_bracket.2
  unfold cBFTHi sqrt5Lo at h
  push_cast at h
  linarith

theorem sanity_caseDQuad_aff : caseDQuad 0 0 = 4 := by
  unfold caseDQuad
  norm_num

theorem sanity_caseDQuad_neg : caseDQuad 0 0 ≠ 0 := by
  rw [sanity_caseDQuad_aff]
  norm_num

theorem sanity_Theorem11Case_aff : Theorem11Case 7 (1 / 3) :=
  Theorem11Case.caseA le_rfl

theorem sanity_Theorem11Case_neg : ¬ Theorem11Case 7 0 := by
  intro h
  have hgt := acpp_sharpened_eta_bound 7 le_rfl 0 h
  have hc := sanity_cBFT_aff
  have he : (0 : ℝ) < (etaStar 7 : ℝ) := by rw [etaStar_seven]; push_cast; norm_num
  linarith

theorem sanity_K_BFT_aff : K_BFT = 133588924745 := rfl

theorem sanity_K_BFT_neg : K_BFT ≠ K_one_third := by
  unfold K_BFT K_one_third
  norm_num

theorem sanity_K_one_third_neg : K_one_third ≠ 0 := by
  unfold K_one_third
  norm_num

theorem sanity_akKBL2_aff : akKBL2 1 = 256 := rfl

theorem sanity_akKBL2_neg : akKBL2 1 ≠ 0 := by decide

theorem sanity_akS0_aff : akS0 1 = 3 := rfl

theorem sanity_akS0_neg : akS0 1 ≠ 0 := by decide

theorem sanity_akK0_aff : 1 ≤ akK0 1 := by
  unfold akK0 akS0
  exact Nat.clog_pos (by decide) (by decide)

theorem sanity_akK0_neg : akK0 1 ≠ 0 := by
  have := sanity_akK0_aff
  omega

theorem sanity_akD_aff : 3 ≤ akD 1 := by
  unfold akD akS0
  have := sanity_akK0_aff
  nlinarith

theorem sanity_akD_neg : akD 1 ≠ 0 := by
  have := sanity_akD_aff
  omega

theorem sanity_akC_aff : 1 ≤ akC 1 := by
  unfold akC akKBL2
  have := sanity_akD_aff
  nlinarith

theorem sanity_akC_neg : akC 1 ≠ 0 := by
  have := sanity_akC_aff
  omega

theorem sanity_akTUpper_aff : 3 ≤ akTUpper 1 := by
  unfold akTUpper akKBL2
  have : 1 ≤ Nat.clog 2 (18000 * 1) := Nat.clog_pos (by decide) (by decide)
  nlinarith

theorem sanity_akTUpper_neg : akTUpper 1 ≠ 0 := by
  have := sanity_akTUpper_aff
  omega

theorem sanity_akKML_aff : 1 ≤ akKML 1 := by
  unfold akKML
  have h1 := sanity_akC_aff
  have h2 := sanity_akTUpper_aff
  nlinarith

theorem sanity_akKML_neg : akKML 1 ≠ 0 := by
  have := sanity_akKML_aff
  omega

theorem sanity_akRangeL_aff : 1 < akRangeL 1 := by
  simpa using pow_twelve_lt_akRangeL 1 le_rfl

theorem sanity_akRangeL_neg : akRangeL 1 ≠ 0 := by
  have := sanity_akRangeL_aff
  omega

theorem sanity_E_one_third_at_aff : E_one_third_at 0 = 1680 := by
  unfold E_one_third_at
  norm_num

theorem sanity_E_one_third_at_neg : E_one_third_at 0 ≠ 0 := by
  rw [sanity_E_one_third_at_aff]
  norm_num

private theorem E_one_third_at_ge (K2 : ℕ) : 1680 ≤ E_one_third_at K2 :=
  Nat.le_mul_of_pos_right 1680 (pow_pos (by decide) K2)

theorem sanity_E_one_third_aff : 1680 ≤ E_one_third :=
  E_one_third_at_ge (K_one_third ^ 2)

theorem sanity_E_one_third_neg : E_one_third ≠ 0 := by
  have := sanity_E_one_third_aff
  omega

theorem sanity_L_one_third_aff : L_one_third < 3 ^ (13 * K_one_third ^ 2) :=
  L_one_third_lt_pow.1

theorem sanity_L_one_third_neg : L_one_third ≠ 0 := by
  have h : E_one_third ^ 12 < L_one_third :=
    pow_twelve_lt_akRangeL E_one_third (le_trans (by decide) sanity_E_one_third_aff)
  omega

theorem sanity_E_BFT_at_aff : E_BFT_at 0 = 1680 := by
  unfold E_BFT_at
  norm_num

theorem sanity_E_BFT_at_neg : E_BFT_at 0 ≠ 0 := by
  rw [sanity_E_BFT_at_aff]
  norm_num

private theorem E_BFT_at_pos (K2 : ℕ) : 1 ≤ E_BFT_at K2 := by
  unfold E_BFT_at
  have h4pos : 0 < 4 ^ K2 := pow_pos (by decide) K2
  have h4le9 : 4 ^ K2 ≤ 9 ^ K2 := Nat.pow_le_pow_left (by decide) K2
  exact Nat.div_pos (by omega) h4pos

theorem sanity_E_BFT_aff : 1 ≤ E_BFT :=
  E_BFT_at_pos (K_BFT ^ 2)

theorem sanity_E_BFT_neg : E_BFT ≠ 0 := by
  have := sanity_E_BFT_aff
  omega

theorem sanity_L_BFT_aff : 2 ^ (14 * K_BFT ^ 2) < L_BFT :=
  L_BFT_tower_bounds.2.1

/-! ## Affirmative & Negative Definition Calibration Tests: Theorem 7 Tightened Tower & Canopy -/

theorem sanity_turanChainLen_aff : turanChainLen 3 0 = 3 := rfl

theorem sanity_turanChainLen_neg : turanChainLen 3 0 ≠ 0 := by decide

theorem sanity_karamataBound_aff : karamataBound 3 0 = 64 := rfl

theorem sanity_karamataBound_neg : karamataBound 3 0 ≠ 0 := by decide

theorem sanity_chainTupleCount_aff :
    chainTupleCount 3 3 (fun i =>
      if i.val = 0 then ⟨0, by decide⟩
      else if i.val = 2 then ⟨3 - 1, by decide⟩
      else ⟨1, by decide⟩) = 40 := by
  have h := chainTupleCount_three_boundary 3 1 (by decide) (by decide)
  have hrhs : (3 + 1) * (3 ^ 2 + 3 * 3 + 2 * 1 * (3 - 1 - 1)) = 2 * 40 := by norm_num
  rw [hrhs] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

theorem sanity_chainTupleCount_neg :
    chainTupleCount 3 3 (fun i =>
      if i.val = 0 then ⟨0, by decide⟩
      else if i.val = 2 then ⟨3 - 1, by decide⟩
      else ⟨1, by decide⟩) ≠ 42 := by
  rw [sanity_chainTupleCount_aff]
  norm_num

theorem sanity_chainGapBound_aff : chainGapBound 3 3 = 40 := by
  rw [chainGapBound_three 3 (by decide)]
  norm_num

theorem sanity_chainGapBound_neg : chainGapBound 3 3 ≠ 42 := by
  rw [sanity_chainGapBound_aff]
  norm_num

theorem sanity_turanChainBound_aff : turanChainBound 3 0 = 40 := by
  unfold turanChainBound
  rw [show turanChainLen 3 0 = 3 from rfl, sanity_chainGapBound_aff]
  norm_num

theorem sanity_turanChainBound_neg : turanChainBound 3 0 ≠ 42 := by
  rw [sanity_turanChainBound_aff]
  norm_num

theorem sanity_sDagger_three : sDagger 3 = 42 :=
  sDagger_three

theorem sanity_sDagger_seven : sDagger 7 = 1075648 :=
  sDagger_seven

theorem sanity_rDagger_aff : rDagger 3 = 1 / 42 := by
  unfold rDagger
  rw [sDagger_three]
  norm_num

theorem sanity_rDagger_neg : rDagger 3 ≠ 1 := by
  rw [sanity_rDagger_aff]
  norm_num

theorem sanity_etaDagger_aff : etaDagger 7 = 309 / 2689120000 :=
  etaDagger_seven_ratios.2.1

theorem sanity_Theorem11CaseDagger_aff : Theorem11CaseDagger 7 (1 / 3) :=
  Theorem11CaseDagger.caseA le_rfl

theorem sanity_Theorem11CaseDagger_neg : ¬ Theorem11CaseDagger 7 0 := by
  intro h
  have hgt := acpp_sharpened_eta_dagger_bound 7 le_rfl 0 h
  have hc := sanity_cBFT_aff
  have he : (0 : ℝ) < (etaDagger 7 : ℝ) := by rw [etaDagger_seven_ratios.2.1]; push_cast; norm_num
  linarith

theorem sanity_K_dagger_order :
    K_BFT_dagger_1e5 < K_BFT_dagger ∧ K_BFT_dagger < K_one_third_dagger ∧
    K_one_third_dagger < K_one_third := by
  unfold K_BFT_dagger_1e5 K_BFT_dagger K_one_third_dagger K_one_third
  norm_num

theorem sanity_K_one_third_dagger_neg : K_one_third_dagger ≠ 0 := by
  unfold K_one_third_dagger
  norm_num

theorem sanity_K_BFT_dagger_neg : K_BFT_dagger ≠ 0 := by
  unfold K_BFT_dagger
  norm_num

theorem sanity_K_BFT_dagger_1e5_neg : K_BFT_dagger_1e5 ≠ 0 := by
  unfold K_BFT_dagger_1e5
  norm_num

theorem sanity_L_BFT_dagger_aff : 2 ^ (14 * K_BFT_dagger ^ 2) < L_BFT_dagger :=
  L_BFT_dagger_tower_bounds.1.2.1

theorem sanity_L_BFT_dagger_1e5_aff : 2 ^ (14 * K_BFT_dagger_1e5 ^ 2) < L_BFT_dagger_1e5 :=
  L_BFT_dagger_tower_bounds.2.2.1

theorem sanity_L_BFT_dagger_1e5_neg : L_BFT_dagger_1e5 ≠ 0 :=
  Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) sanity_L_BFT_dagger_1e5_aff)

theorem sanity_canopyConcentration_aff :
    canopyConcentration 982000000 (17273 / 500000) (31 / 5) <
      (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2 /
        (1 + (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2) :=
  tightened_canopy_certificates.1.1

theorem sanity_canopyConcentration_neg :
    canopyConcentration 982000000 (17273 / 500000) (31 / 5) ≠ 1 := by
  intro heq
  have h := tightened_canopy_certificates.1.1
  rw [heq] at h
  norm_num at h

theorem sanity_canopyDeficit_aff :
    canopyDeficit 982000000 (17273 / 500000) (31 / 5) (1 / 25) < 17273 / 500000 :=
  tightened_canopy_certificates.1.2.1

theorem sanity_canopyDeficit_neg :
    canopyDeficit 982000000 (17273 / 500000) (31 / 5) (1 / 25) ≠ 1 := by
  intro heq
  have h := tightened_canopy_certificates.1.2.1
  rw [heq] at h
  norm_num at h

/-! ## Affirmative & Negative Definition Calibration Tests: Series-Parallel Posets -/

theorem sanity_SPPoset_size_aff : spT.size = 3 := rfl

theorem sanity_SPPoset_size_neg : spT.size ≠ 2 := by decide

theorem sanity_SPPoset_Carrier_aff : Fintype.card SPPoset.atom.Carrier = 1 :=
  SPPoset.card_carrier SPPoset.atom

theorem sanity_SPPoset_toFinPoset_aff : extCount spWitness7.toFinPoset = 63 :=
  extCount_spWitness7

theorem sanity_spWitness7_aff : spWitness7.size = 7 := rfl

theorem sanity_SPPoset_IsChain_aff : SPPoset.atom.IsChain := .atom

theorem sanity_SPPoset_IsT_aff : spT.IsT :=
  Or.inl ⟨rfl, rfl, SPPoset.IsChain.ordinalSum .atom .atom⟩

theorem sanity_SPPoset_IsT_neg : ¬ SPPoset.atom.IsT := fun h => h

theorem sanity_SPPoset_IsInTFamilyOrChain_aff : SPPoset.atom.IsInTFamilyOrChain := .atom

theorem sanity_spT_in_tFamily : spT.IsInTFamily := by
  refine ⟨SPPoset.IsInTFamilyOrChain.tBlock ?_, fun h => by cases h⟩
  left
  refine ⟨rfl, rfl, SPPoset.IsChain.ordinalSum .atom .atom⟩

theorem sanity_narayanaA_seven : narayanaA 7 = 9 := rfl

theorem sanity_narayanaA_neg : narayanaA 7 ≠ 8 := by decide

theorem sanity_betaMode_four_two : betaMode 3 1 = 4 / 9 := by
  unfold betaMode
  rw [show Nat.choose 3 1 = 3 from rfl]
  norm_num

theorem sanity_betaMode_neg : betaMode 3 1 ≠ 1 / 2 := by
  rw [sanity_betaMode_four_two]
  norm_num

theorem sanity_tCompositionsTriple_aff : (tCompositionsTriple 0).1 = [[]] := rfl

theorem sanity_tCompositionsTriple_neg : (tCompositionsTriple 0).1 ≠ [] := by decide

theorem sanity_tCompositions_seven_count :
    ((tCompositions 7).filter (fun bs => bs.any id)).length = 8 := by
  decide

theorem sanity_tCompositions_neg : (tCompositions 7).length ≠ 8 := by decide

/-! ## Affirmative & Negative Definition Calibration Tests: Packing, Majority Cycles, Fibonacci -/

theorem sanity_isSlaveBool_aff : isSlaveBool posetT 1 0 2 = true := by decide

theorem sanity_isSlaveBool_neg : isSlaveBool posetT 0 1 2 ≠ true := by decide

theorem sanity_slaveSet_aff : (2 : Fin 3) ∈ slaveSet posetT 1 0 := by decide

theorem sanity_slaveSet_neg : ¬ ((2 : Fin 3) ∈ slaveSet posetT 0 1) := by decide

theorem sanity_contestedMin_neg : ¬ ((0 : Fin 3) ∈ contestedMin posetT) := by decide

theorem sanity_majFull_aff : majFull posetT 0 2 := by
  refine ⟨by decide, ?_⟩
  rw [extCount_posetT, pairBefore_posetT_0_2]
  decide

theorem sanity_majFull_neg : ¬ majFull posetT 2 0 := by
  intro h
  have hlt := h.2
  rw [extCount_posetT, pairBefore_posetT_2_0] at hlt
  omega

theorem sanity_majInc_aff : majInc posetT 0 2 := by
  refine ⟨by decide, ?_⟩
  rw [extCount_posetT, pairBefore_posetT_0_2]
  decide

theorem sanity_majInc_neg : ¬ majInc posetT 1 2 :=
  fun h => absurd h.1 (by decide)

theorem sanity_cycNext_aff : cycNext (le_rfl : 3 ≤ 3) (0 : Fin 3) = 1 := rfl

theorem sanity_cycNext_neg : cycNext (le_rfl : 3 ≤ 3) (0 : Fin 3) ≠ 0 := by decide

theorem sanity_IsDirectedCycle_aff :
    IsDirectedCycle (fun a b : Fin 3 => (a.val + 1) % 3 = b.val) 3 id :=
  ⟨le_rfl, Function.injective_id, fun _ => rfl⟩

theorem sanity_IsDirectedCycle_neg :
    ¬ IsDirectedCycle (fun _ _ : Fin 3 => False) 3 id :=
  fun ⟨_, _, hstep⟩ => hstep 0

theorem sanity_IsChordlessCycle_aff :
    IsChordlessCycle (fun a b : Fin 3 => (a.val + 1) % 3 = b.val) 3 id :=
  ⟨le_rfl, Function.injective_id, fun _ => rfl, fun _ _ _ hne h => hne (Fin.ext h.symm)⟩

theorem sanity_IsChordlessCycle_neg :
    ¬ IsChordlessCycle (fun _ _ : Fin 3 => False) 3 id :=
  fun ⟨_, _, hstep, _⟩ => hstep 0

theorem sanity_IsChainColoring_aff : IsChainColoring posetT 3 id :=
  fun _x _y hxy h => False.elim (hxy h)

theorem sanity_IsChainColoring_neg : ¬ IsChainColoring posetT 1 (fun _ => 0) := by
  intro h
  rcases h 0 1 (by decide) rfl with hlt | hgt
  · exact absurd hlt (by decide)
  · exact absurd hgt (by decide)

theorem sanity_fibPoset_six_extCount : extCount (fibPoset 6) = 13 := by
  rw [extCount_fibPoset 6]
  rfl

theorem sanity_fibPoset_six_balance : posetBalance (fibPoset 6) = (5 : ℚ) / 13 := by
  have h := (posetBalance_fibPoset (n := 6) (by decide)).1
  have h5 : Nat.fib (6 - 1) = 5 := rfl
  have h7 : Nat.fib (6 + 1) = 13 := rfl
  rw [h, h5, h7]
  norm_num

theorem sanity_lucas_six : lucas 6 = 18 := rfl

theorem sanity_lucas_neg : lucas 6 ≠ 17 := by decide

/-! ## Negative Tests & All Six Fail-Closed Paper Negative Mutations -/

/-- Negative mutation 1 (`mut-eta7-num`): numerator 104 for $\eta_7^\star$ is refuted. -/
theorem mut_eta7_num_rejected : etaStar 7 ≠ 104 / 1720320000 := by
  rw [etaStar_seven]
  norm_num

/-- Negative mutation 2 (`mut-tower-2level`): two-level bound $2^{-2^{80}} \le \eta_{L_{\mathrm{BFT}}}^\star$ is refuted. -/
theorem mut_tower_2level_rejected :
    ¬ ((1 : ℚ) / (2 : ℚ) ^ (2 ^ 80) ≤ etaStar L_BFT) :=
  not_le_of_gt eps_star_three_level_tower_and_refute_two_level.2.2.1

/-- Negative mutation 2b (tightened two-level refutation): $2^{-2^{66}} \le \eta_{L_{\mathrm{BFT}}^\dagger}^\dagger$ is refuted. -/
theorem mut_tower_dagger_2level_rejected :
    ¬ ((1 : ℚ) / (2 : ℚ) ^ (2 ^ 66) ≤ etaDagger L_BFT_dagger) :=
  not_le_of_gt eps_dagger_three_level_tower.2.1

/-- Negative mutation 3 (`mut-sp-gap-9-21`): raising the $\mathcal{SP}$ gap to $9/21$ is refuted by $W_7$. -/
theorem mut_sp_gap_9_21_rejected : ¬ ((9 : ℚ) / 21 ≤ posetBalance spWitness7.toFinPoset) := by
  rw [posetBalance_spWitness7]
  norm_num

/-- Negative mutation 4 (`mut-slot-d2-7`): refutes the mutated claim $e(F_5) \le 7$
(since $e(F_5) = 8$; note every positive eligible triple in $F_5$ has count $\ge 2$,
so this checks $e(F_5) > 7$ rather than optimality of Lemma 3's universal $D = 2$ factor $8$). -/
theorem mut_slot_d2_7_rejected : ¬ (extCount posetF5 ≤ 7) := by
  rw [extCount_posetF5]
  norm_num

/-- Negative mutation 5 (`mut-packing-hamming`): checks `(contestedMin posetT).card = 1` and detects
changing the evaluated $k = 4$ formula `2 ^ (4 + 1) / (4 + 2)` (which equals $5$) to $4$. -/
theorem mut_packing_hamming_rejected :
    (contestedMin posetT).card = 1 ∧ 2 ^ (4 + 1) / (4 + 2) ≠ 4 := by
  refine ⟨by decide, by norm_num⟩

/-- Negative mutation 6 (`mut-fib-interior`): interior pair $(2, 3)$ of $F_6$ does not attain boundary balance $5/13$. -/
theorem mut_fib_interior_rejected :
    pairBalance (fibPoset 6) ⟨2, by decide⟩ ⟨3, by decide⟩ ≠ (5 : ℚ) / 13 := by
  have h := pairBalance_fibPoset_adj (n := 6) (i := 2) (by decide) (by decide)
  have h3 : Nat.fib (2 + 1) = 2 := rfl
  have h7 : Nat.fib (6 + 1) = 13 := rfl
  rw [h, h3, h7]
  norm_num

/-- Negative test on `sDagger 3`: $S^\dagger(3) = 42 \neq 40$ (the $C_3$ fiber $40$ is exceeded by $A_2 \oplus \mathbf{1}$). -/
theorem mut_sDagger_three_40_rejected : sDagger 3 ≠ 40 := by
  rw [sDagger_three]
  norm_num

/-- Negative test on `SPPoset.IsInTFamily`: $W_7$ is not in $\mathcal{T}$. -/
theorem sanity_spWitness7_not_in_tFamily : ¬ spWitness7.IsInTFamily := by
  intro h
  have hbal := (series_parallel_gap_theorem spWitness7 (fun hc => by cases hc)).2.1.mpr h
  rw [posetBalance_spWitness7] at hbal
  norm_num at hbal

/-- Negative test on `SPPoset.IsInTFamilyOrChain`: $W_7$ is not in $\mathcal{T} \cup \{\text{chains}\}$. -/
theorem sanity_SPPoset_IsInTFamilyOrChain_neg : ¬ spWitness7.IsInTFamilyOrChain := by
  intro h
  exact sanity_spWitness7_not_in_tFamily ⟨h, fun hc => by cases hc⟩

/-- Negative test on `SPPoset.IsChain`: $T = \mathbf{1} + C_2$ is not a chain. -/
theorem sanity_spT_not_chain : ¬ spT.IsChain := fun h => by cases h

/-! ## Affirmative & Negative Calibration Tests for AK25b, Canopy, ACPP, Isomorphism, and Fibonacci Definitions -/

theorem sanity_rankProb_aff :
    rankProb FinPoset.singleton (0 : Fin 1) ⟨0, by rw [Fintype.card_fin]; decide⟩ = 1 :=
  rankProb_singleton_zero

theorem sanity_rankProb_neg :
    rankProb FinPoset.singleton (0 : Fin 1) ⟨0, by rw [Fintype.card_fin]; decide⟩ ≠ 0 := by
  rw [rankProb_singleton_zero]; norm_num

theorem sanity_rankVar_aff : rankVar FinPoset.singleton (0 : Fin 1) = 0 :=
  rankVar_singleton_zero

theorem sanity_rankVar_neg : rankVar FinPoset.singleton (0 : Fin 1) ≠ 1 := by
  rw [rankVar_singleton_zero]; norm_num

theorem sanity_IsLogConcaveSeq_aff :
    IsLogConcaveSeq (fun _ : Fin 3 => (1 : ℚ) / 3) := by
  refine ⟨fun _ => by norm_num, fun _ _ => by norm_num, fun _ _ _ _ _ _ _ => by norm_num⟩

theorem sanity_IsLogConcaveSeq_neg :
    ¬ IsLogConcaveSeq (fun k : Fin 3 => if k.val = 1 then (0 : ℚ) else 1) := by
  intro h
  have hloc := h.2.1 0 (by decide)
  norm_num at hloc

theorem sanity_posetWidthLe_aff : posetWidthLe posetT 2 :=
  posetWidthLe_posetT

theorem sanity_posetWidthLe_neg : ¬ posetWidthLe posetT 1 := by
  intro h
  have hcard : ({0, 1} : Finset (Fin 3)).card ≤ 1 := h {0, 1} (by
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact False.elim (hne rfl)
      · have hy1' := Finset.mem_singleton.mp hy1; subst hy1'; decide
    · have hx1' := Finset.mem_singleton.mp hx1; subst hx1'
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · decide
      · have hy1' := Finset.mem_singleton.mp hy1; subst hy1'; exact False.elim (hne rfl))
  have h2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  omega

theorem sanity_AK25bQuantitativeHyp_aff :
    AK25bQuantitativeHyp posetT 2 (1 / 6) (E_one_third_at 4) :=
  posetT_ak25b_hyp

theorem sanity_AK25bQuantitativeHyp_neg :
    ¬ AK25bQuantitativeHyp posetT 2 (1 / 6) 0 := by
  intro hAK
  let A₀ : Finset (Fin 3) := {0}
  let B₀ : Finset (Fin 3) := {1, 2}
  have hinc : ∀ a ∈ A₀, ∀ b ∈ B₀, posetT.incomp a b := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha]
    rcases Finset.mem_insert.mp hb with rfl | hb2
    · decide
    · rw [Finset.mem_singleton.mp hb2]; decide
  have hmax : ∀ A B : Finset (Fin 3),
      (∀ a ∈ A, ∀ b ∈ B, posetT.incomp a b) → A.card * B.card ≤ A₀.card * B₀.card := by
    intro A B hAB
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
      (hAB x hxA x hxB).1 rfl
    have hsum : A.card + B.card ≤ 3 := by
      have hu : (A ∪ B).card ≤ 3 := by simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
      rwa [Finset.card_union_of_disjoint hdisj] at hu
    have hprod_target : A₀.card * B₀.card = 2 := by decide
    rw [hprod_target]
    have hA_cases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
    rcases hA_cases with h | h | h | h <;> (rw [h] at hsum ⊢; omega)
  have hbal : posetBalance posetT ≤ (1 : ℚ) / 2 - 1 / 6 := by
    rw [posetBalance_posetT]; norm_num
  rcases hAK.unidirectional_conditioning_and_section4 posetWidthLe_posetT hbal A₀ B₀
      ⟨0, Finset.mem_singleton_self 0⟩ hinc (by decide) hmax with
    ⟨Q, A', B', I_A, I_B, _, _, hA'2, hB'2, _, _, _, _, _, hsec4⟩
  have hA₀c : A₀.card = 1 := by decide
  have hB₀c : B₀.card = 2 := by decide
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
  rcases hA'_ne with ⟨x, hxA'⟩
  have hgt : 2 * akKML 0 < B'.card := by
    have h0 : akKML 0 = 0 := by unfold akKML; simp
    rw [h0]; omega
  have hall := (hsec4 hgt).1 (by simp)
  have hsum := sum_rankProb_eq_one Q x
  have hsum_le0 : ∑ k : Fin (Fintype.card (Fin 3)), rankProb Q x k ≤ 0 := by
    calc ∑ k : Fin (Fintype.card (Fin 3)), rankProb Q x k
        ≤ ∑ _ : Fin (Fintype.card (Fin 3)), (0 : ℚ) := Finset.sum_le_sum fun k _ => by
          have hk := hall x hxA' k
          simp only [Nat.cast_zero, div_zero] at hk
          exact hk
      _ = 0 := by simp
  linarith

theorem sanity_canopyConcentrationAt_aff :
    0 < canopyConcentrationAt 2 1 1 := by
  unfold canopyConcentrationAt
  positivity

theorem sanity_canopyConcentrationAt_neg :
    canopyConcentrationAt 2 1 1 ≠ 0 :=
  ne_of_gt sanity_canopyConcentrationAt_aff

theorem sanity_tightened_canopy_uniform_gt :
    canopyDeficit 1000000000 (17273 / 500000) (31 / 5) (1 / 25) < 17273 / 500000 :=
  (tightened_canopy_uniform.1 1000000000 (by norm_num)).2.2.1

theorem sanity_base_canopy_uniform_gt :
    canopyDeficit ((19 / 7 : ℝ) ^ 25) (17 / 500) 25 (1 / 2) < 17 / 500 :=
  (base_canopy_uniform.1 ((19 / 7 : ℝ) ^ 25) le_rfl).2.2.1

theorem sanity_ACPPOrderPolytopeHyp_aff :
    ACPPOrderPolytopeHyp posetT (fun _ _ => 3) (fun _ => 1) :=
  posetT_orderPolytope_hyp

theorem sanity_ACPPOrderPolytopeHyp_neg :
    ¬ ACPPOrderPolytopeHyp posetT (fun _ _ => 0) (fun _ => 0) := by
  intro hOP
  have h1 := hOP.win_ge_one 0
  norm_num at h1

theorem sanity_acppClaim25F_aff : acppClaim25F 0 = 3 / 2 := by
  unfold acppClaim25F
  have hs : Real.sqrt ((0 : ℝ) ^ 2 + 1 / 4) = 1 / 2 := by
    rw [show (0 : ℝ) ^ 2 + 1 / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs]
  norm_num

theorem sanity_acppClaim25F_neg : acppClaim25F 0 ≠ 0 := by
  rw [sanity_acppClaim25F_aff]; norm_num

theorem sanity_acppClaim25F_mono_aff :
    acppClaim25F (1 / 2) < acppClaim25F 1 :=
  acppClaim25F_strictMono_and_antitone_R.1 (1 / 2) 1 (by norm_num) (by norm_num)

theorem sanity_ACPPExtremalTripleHyp_aff : ACPPExtremalTripleHyp posetT :=
  ACPPExtremalTripleHyp.casesABC (by rw [posetBalance_posetT]; norm_num)

theorem sanity_ACPPExtremalTripleHyp_nonrigid_aff : ACPPExtremalTripleHyp posetF5 := by
  have hbalF5 : posetBalance posetF5 = (3 : ℚ) / 8 := by
    have heq : posetBalance posetF5 = posetBalance (fibPoset 5) :=
      posetBalance_eq_of_lt_iff_same posetF5 (fibPoset 5) fun i j => by
        simp only [posetF5, FinPoset.ofBoolLt_lt, fibPoset_lt, ltBoolF5, decide_eq_true_eq]
    rw [heq, (posetBalance_fibPoset (n := 5) (by decide)).1]
    have h4 : Nat.fib (5 - 1) = 3 := rfl
    have h6 : Nat.fib (5 + 1) = 8 := rfl
    rw [h4, h6]
    norm_num
  refine ACPPExtremalTripleHyp.caseD_nonrigid 2 1 3 (1 / 4) (3 / 4)
    (by decide) (by rw [tripleBefore_posetF5_1_3_2]; decide)
    (by norm_num) (by norm_num)
    (by rw [tripleBefore_posetF5_1_3_2, extCount_posetF5]; norm_num)
    (by norm_num) (by rw [hbalF5]; norm_num) ?_
  unfold acppClaim25F
  have hsq : (1 - ((1 / 4 : ℚ) : ℝ) / ((3 / 4 : ℚ) : ℝ)) ^ 2 + 1 / 4 = (5 / 6 : ℝ) ^ 2 := by
    push_cast; norm_num
  have hsqrt : Real.sqrt ((1 - ((1 / 4 : ℚ) : ℝ) / ((3 / 4 : ℚ) : ℝ)) ^ 2 + 1 / 4) = 5 / 6 := by
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hle_max : (7 / 2 : ℝ) * (5 / 6 : ℝ) - 1 / 4 ≤
      max ((7 / 2 : ℝ) * Real.sqrt ((1 - ((1 / 4 : ℚ) : ℝ) / ((3 / 4 : ℚ) : ℝ)) ^ 2 + 1 / 4) - 1 / 4)
          ((7 / 2 : ℝ) * (1 - ((1 / 4 : ℚ) : ℝ) / ((3 / 4 : ℚ) : ℝ))) := by
    rw [← hsqrt]; exact le_max_left _ _
  push_cast at hle_max ⊢
  linarith

theorem sanity_ACPPExtremalTripleHyp_rigid_aff : ACPPExtremalTripleHyp posetT := by
  rcases posetT_avgRank0_eval with ⟨havg0, havg1, havg2⟩
  have hv0 : vPosetT (f3 0 (by decide)) = (1 : Fin 3) := by
    have hc : finCongr (Fintype.card_fin 3) (f3 0 (by decide)) = (0 : Fin 3) := Fin.ext rfl
    change Equiv.swap (0 : Fin 3) 1 (finCongr (Fintype.card_fin 3) (f3 0 (by decide))) = 1
    rw [hc, Equiv.swap_apply_left]
  have hv1 : vPosetT (f3 1 (by decide)) = (0 : Fin 3) := by
    have hc : finCongr (Fintype.card_fin 3) (f3 1 (by decide)) = (1 : Fin 3) := Fin.ext rfl
    change Equiv.swap (0 : Fin 3) 1 (finCongr (Fintype.card_fin 3) (f3 1 (by decide))) = 0
    rw [hc, Equiv.swap_apply_right]
  have hv2 : vPosetT (f3 2 (by decide)) = (2 : Fin 3) := by
    have hc : finCongr (Fintype.card_fin 3) (f3 2 (by decide)) = (2 : Fin 3) := Fin.ext rfl
    change Equiv.swap (0 : Fin 3) 1 (finCongr (Fintype.card_fin 3) (f3 2 (by decide))) = 2
    rw [hc, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have hfin3 : ∀ k : Fin (Fintype.card (Fin 3)),
      k = f3 0 (by decide) ∨ k = f3 1 (by decide) ∨ k = f3 2 (by decide) := by
    intro k
    have hk : k.val < 3 := by simpa [Fintype.card_fin] using k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hcases with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  refine ACPPExtremalTripleHyp.caseD_rigid vPosetT
    (f3 0 (by decide)) (f3 1 (by decide)) (f3 2 (by decide)) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by decide)
  · intro i j hij
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · exact le_rfl
    · rw [hv0, hv1, havg1, havg0]; norm_num
    · rw [hv0, hv2, havg1, havg2]; norm_num
    · change (1 : ℕ) ≤ 0 at hij; omega
    · exact le_rfl
    · rw [hv1, hv2, havg0, havg2]; norm_num
    · change (2 : ℕ) ≤ 0 at hij; omega
    · change (2 : ℕ) ≤ 1 at hij; omega
    · exact le_rfl
  · rw [hv0, hv2]; decide
  · rw [hv0, hv1]; decide
  · rw [hv1, hv2]; decide
  · rw [hv0, hv2]; decide
  · rw [hv0, hv1, hv2]
    intro w
    have h12 : posetT.lt 1 2 := by decide
    fin_cases w
    · constructor
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.1
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.2
    · constructor
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.2
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ hσ h; exact lt_asymm h.1 ((mem_linearExtensions.mp hσ) 1 2 h12)
    · constructor
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ hσ h; exact lt_asymm h.2 ((mem_linearExtensions.mp hσ) 1 2 h12)
      · unfold tripleBefore; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact lt_irrefl _ h.1
  · rw [hv0, hv2, havg1, havg2]; norm_num
  · intro i
    rw [hv0, hv2, havg1, havg2]
    rcases hfin3 i with rfl | rfl | rfl
    · rw [hv0, havg1]; dsimp [f3]; norm_num
    · rw [hv1, havg0]; dsimp [f3]; norm_num
    · rw [hv2, havg2]; dsimp [f3]; norm_num

theorem sanity_ACPPExtremalTripleHyp_neg : ¬ ACPPExtremalTripleHyp FinPoset.singleton := by
  intro h
  cases h with
  | casesABC h67 =>
    have h0 : posetBalance FinPoset.singleton = 0 := by
      unfold posetBalance
      have hemp : ¬ (incompPairs FinPoset.singleton).Nonempty := by
        rintro ⟨⟨a, b⟩, hab⟩
        have hinc := (mem_incompPairs_iff FinPoset.singleton (a, b)).mp hab
        exact hinc.1 (Fin.ext (by omega))
      simp [hemp]
    rw [h0] at h67; norm_num at h67
  | caseD_nonrigid x y _ _ _ hxy _ _ _ _ _ _ _ =>
    exact hxy.1 (Fin.ext (by omega))
  | caseD_rigid v k₀ _ k₂ _ _ _ hxz _ _ _ _ _ _ _ =>
    exact FinPoset.singleton.ne_of_lt hxz (Fin.ext (by omega))

theorem sanity_FinPoset_Iso_aff : Nonempty (FinPoset.Iso posetT posetT) :=
  ⟨((FinPoset.Iso.refl posetT).symm).trans (FinPoset.Iso.refl posetT)⟩

theorem sanity_FinPoset_Iso_neg : ¬ Nonempty (FinPoset.Iso (FinPoset.chain 3) posetT) := by
  rintro ⟨e⟩
  have h01 : posetT.incomp 0 1 := by decide
  let a := e.toEquiv.symm 0
  let b := e.toEquiv.symm 1
  have hne : a ≠ b := fun h => h01.1 (e.toEquiv.symm.injective h)
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h1 := (e.map_lt_iff a b).mp hlt
    simp only [a, b, Equiv.apply_symm_apply] at h1
    exact h01.2.1 h1
  · exact hne heq
  · have h1 := (e.map_lt_iff b a).mp hgt
    simp only [a, b, Equiv.apply_symm_apply] at h1
    exact h01.2.2 h1

theorem sanity_spBlock_aff : spBlock true = spT := rfl

theorem sanity_spBlock_neg : spBlock false ≠ spT := by decide

theorem sanity_spOfNonemptyBlocks_aff : (spOfNonemptyBlocks true []).size = 3 := rfl

theorem sanity_spOfNonemptyBlocks_neg : (spOfNonemptyBlocks false []).size ≠ 3 := by decide

theorem sanity_tFamilyIsoSetoid_aff :
    (tFamilyIsoSetoid 3).r ⟨spT, rfl, sanity_spT_in_tFamily⟩ ⟨spT, rfl, sanity_spT_in_tFamily⟩ :=
  ⟨FinPoset.Iso.refl spT.toFinPoset⟩

theorem sanity_tFamilyIsoSetoid_neg :
    ¬ (tFamilyIsoSetoid 4).r
      ⟨spOfNonemptyBlocks true [false], rfl, (spOfNonemptyBlocks_isInTFamily_iff true [false]).mpr rfl⟩
      ⟨spOfNonemptyBlocks false [true], rfl, (spOfNonemptyBlocks_isInTFamily_iff false [true]).mpr rfl⟩ := by
  intro h
  have heq := (spOfNonemptyBlocks_iso_iff true false [false] [true]).mp h
  cases heq

theorem sanity_lucasInt_aff : lucasInt (-3) = -4 := by decide

theorem sanity_lucasInt_neg : lucasInt (-3) ≠ 4 := by decide

theorem sanity_IsOrderIdeal_aff : IsOrderIdeal (fibPoset 3) ∅ :=
  fun _ _ hy _ => False.elim (Finset.notMem_empty _ hy)

theorem sanity_IsOrderIdeal_neg : ¬ IsOrderIdeal (fibPoset 3) {⟨2, by decide⟩} := by
  intro h
  have h0 : (⟨0, by decide⟩ : Fin 3) ∈ ({⟨2, by decide⟩} : Finset (Fin 3)) :=
    h ⟨0, by decide⟩ ⟨2, by decide⟩ (Finset.mem_singleton_self _) (by decide)
  have h02 : (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := Finset.mem_singleton.mp h0
  exact absurd h02 (by decide)

theorem sanity_orderIdeals_aff : (orderIdeals (fibPoset 3)).card = 6 :=
  card_orderIdeals_fibPoset (n := 3) (by decide)

theorem sanity_orderIdeals_neg : (orderIdeals (fibPoset 3)).card ≠ 5 := by
  rw [sanity_orderIdeals_aff]; decide

end PosetBalance.Sanity
