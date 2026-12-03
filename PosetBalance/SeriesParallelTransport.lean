/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.OneNeighborhood
public import PosetBalance.SeriesParallelGap

import Mathlib.Tactic

/-!
# Series-Parallel Transport, $\mathcal{T}$-Locus Enumeration, and Exact Shuffle Formula

Order-isomorphism transport, full ordinal/parallel sum identities, `posetBalance_spWitness7`,
`SPPoset` structural locus $\mathcal{T}$, Narayana enumeration
`tFamilyCompositions_count_eq_narayanaA_sub_one`, exact cross-pair shuffle formula
`pairBefore_parallelSum_cross`, and precomputed Pascal table.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u v

/-! ## Section 1: Strict-Order Isomorphism Transport & Full Sum Identities -/

section OrderIsoTransport

variable {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

private theorem linearExtensions_eq_of_lt_iff_same {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (h : ∀ x y : V, P.lt x y ↔ Q.lt x y) :
    linearExtensions P = linearExtensions Q := by
  ext σ
  simp only [mem_linearExtensions, IsLinearExtension]
  exact ⟨fun hσ a b hab => hσ a b ((h a b).mpr hab),
         fun hσ a b hab => hσ a b ((h a b).mp hab)⟩

private theorem extCount_eq_of_lt_iff_same {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (h : ∀ x y : V, P.lt x y ↔ Q.lt x y) :
    extCount P = extCount Q := by
  unfold extCount
  rw [linearExtensions_eq_of_lt_iff_same P Q h]

private theorem pairBefore_eq_of_lt_iff_same {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (h : ∀ x y : V, P.lt x y ↔ Q.lt x y) (x y : V) :
    pairBefore P x y = pairBefore Q x y := by
  unfold pairBefore
  rw [linearExtensions_eq_of_lt_iff_same P Q h]

private theorem pairBalance_eq_of_lt_iff_same {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (h : ∀ x y : V, P.lt x y ↔ Q.lt x y) (x y : V) :
    pairBalance P x y = pairBalance Q x y := by
  unfold pairBalance pairProb
  rw [pairBefore_eq_of_lt_iff_same P Q h, pairBefore_eq_of_lt_iff_same P Q h,
    extCount_eq_of_lt_iff_same P Q h]

theorem posetBalance_eq_of_lt_iff_same {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (h : ∀ x y : V, P.lt x y ↔ Q.lt x y) :
    posetBalance P = posetBalance Q := by
  apply le_antisymm
  · rw [posetBalance_le_iff P (posetBalance_nonneg Q)]
    intro x y hinc
    rw [pairBalance_eq_of_lt_iff_same P Q h]
    exact le_posetBalance_of_incomp Q
      ⟨hinc.1, fun hlt => hinc.2.1 ((h x y).mpr hlt), fun hlt => hinc.2.2 ((h y x).mpr hlt)⟩
  · rw [posetBalance_le_iff Q (posetBalance_nonneg P)]
    intro x y hinc
    rw [← pairBalance_eq_of_lt_iff_same P Q h]
    exact le_posetBalance_of_incomp P
      ⟨hinc.1, fun hlt => hinc.2.1 ((h x y).mp hlt), fun hlt => hinc.2.2 ((h y x).mp hlt)⟩

private theorem incompDeg_eq_of_lt_iff_same {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (h : ∀ x y : V, P.lt x y ↔ Q.lt x y) (x : V) :
    incompDeg P x = incompDeg Q x := by
  unfold incompDeg incompNbhd
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinPoset.incomp, h]

theorem extCount_eq_of_lt_iff (P : FinPoset V₁) (Q : FinPoset V₂) (e : V₁ ≃ V₂)
    (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) :
    extCount P = extCount Q := by
  rw [← extCount_equivCongr e P]
  apply extCount_eq_of_lt_iff_same (P.equivCongr e) Q
  intro a b
  simpa [FinPoset.equivCongr_lt] using he (e.symm a) (e.symm b)

theorem pairBefore_eq_of_lt_iff (P : FinPoset V₁) (Q : FinPoset V₂) (e : V₁ ≃ V₂)
    (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) (x y : V₁) :
    pairBefore P x y = pairBefore Q (e x) (e y) := by
  rw [← pairBefore_equivCongr e P x y]
  apply pairBefore_eq_of_lt_iff_same (P.equivCongr e) Q
  intro a b
  simpa [FinPoset.equivCongr_lt] using he (e.symm a) (e.symm b)

theorem pairBalance_eq_of_lt_iff (P : FinPoset V₁) (Q : FinPoset V₂) (e : V₁ ≃ V₂)
    (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) (x y : V₁) :
    pairBalance P x y = pairBalance Q (e x) (e y) := by
  unfold pairBalance pairProb
  rw [pairBefore_eq_of_lt_iff P Q e he x y, pairBefore_eq_of_lt_iff P Q e he y x,
    extCount_eq_of_lt_iff P Q e he]

theorem posetBalance_eq_of_lt_iff (P : FinPoset V₁) (Q : FinPoset V₂) (e : V₁ ≃ V₂)
    (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) :
    posetBalance P = posetBalance Q := by
  rw [← posetBalance_equivCongr e P]
  apply posetBalance_eq_of_lt_iff_same (P.equivCongr e) Q
  intro a b
  simpa [FinPoset.equivCongr_lt] using he (e.symm a) (e.symm b)

theorem incompDeg_eq_of_lt_iff (P : FinPoset V₁) (Q : FinPoset V₂) (e : V₁ ≃ V₂)
    (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) (x : V₁) :
    incompDeg P x = incompDeg Q (e x) := by
  have h1 : incompDeg P x = incompDeg (P.equivCongr e) (e x) := by
    unfold incompDeg incompNbhd
    refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨_, hinc⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨fun h => hinc.1 (e.injective h), ?_, ?_⟩
      · simpa [FinPoset.equivCongr_lt] using hinc.2.1
      · simpa [FinPoset.equivCongr_lt] using hinc.2.2
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨_, hinc⟩
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      refine ⟨fun h => hinc.1 (by simpa using congrArg e h), ?_, ?_⟩
      · simpa [FinPoset.equivCongr_lt] using hinc.2.1
      · simpa [FinPoset.equivCongr_lt] using hinc.2.2
  rw [h1]
  apply incompDeg_eq_of_lt_iff_same (P.equivCongr e) Q
  intro a b
  simpa [FinPoset.equivCongr_lt] using he (e.symm a) (e.symm b)

/-- Symmetry of parallel sum balance: $\delta(P + Q) = \delta(Q + P)$. -/
theorem posetBalance_parallelSum_comm (P : FinPoset V₁) (Q : FinPoset V₂) :
    posetBalance (P.parallelSum Q) = posetBalance (Q.parallelSum P) := by
  refine posetBalance_eq_of_lt_iff (P.parallelSum Q) (Q.parallelSum P) (Equiv.sumComm V₁ V₂) ?_
  rintro (x₁ | y₁) (x₂ | y₂) <;> rfl

/-- Internal pair balances of $Q$ are preserved identically inside $P + Q$. -/
theorem pairBalance_parallelSum_inr (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₂) :
    pairBalance (P.parallelSum Q) (Sum.inr x) (Sum.inr y) = pairBalance Q x y := by
  have hcomm : pairBalance (P.parallelSum Q) (Sum.inr x) (Sum.inr y) =
      pairBalance (Q.parallelSum P) (Sum.inl x) (Sum.inl y) := by
    refine pairBalance_eq_of_lt_iff (P.parallelSum Q) (Q.parallelSum P) (Equiv.sumComm V₁ V₂) ?_
      (Sum.inr x) (Sum.inr y)
    rintro (a | a) (b | b) <;> rfl
  rw [hcomm, pairBalance_parallelSum_inl]

theorem posetBalance_le_parallelSum_right (P : FinPoset V₁) (Q : FinPoset V₂) :
    posetBalance Q ≤ posetBalance (P.parallelSum Q) := by
  rw [posetBalance_parallelSum_comm]
  exact posetBalance_le_parallelSum_left Q P

/-- In $P \oplus Q$, internal `pairBefore` on $Q$ scales by $e(P)$. -/
theorem pairBefore_ordinalSum_inr (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₂) :
    pairBefore (P.ordinalSum Q) (Sum.inr x) (Sum.inr y) = extCount P * pairBefore Q x y := by
  unfold pairBefore extCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => ordinalSumCombineEquiv p.1 p.2)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp2 with ⟨hσ2, hlt⟩
      have hσ1 := mem_linearExtensions.mp hp1
      refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
        (ordinalSumCombine_isLinearExtension P Q ⟨p.1, hσ1⟩ ⟨p.2, mem_linearExtensions.mp hσ2⟩), ?_⟩
      rw [Fin.lt_def, ordinalSumCombineEquiv_inr, ordinalSumCombineEquiv_inr]
      have hltv : (p.2 x).val < (p.2 y).val := hlt
      omega)
    (fun p₁ _ p₂ _ heq =>
      Prod.ext
        (Equiv.ext fun z => Fin.ext (by
          have h := congrArg (fun τ => (τ (Sum.inl z)).val) heq
          simpa [ordinalSumCombineEquiv_inl] using h))
        (Equiv.ext fun z => Fin.ext (by
          have h := congrArg (fun τ => (τ (Sum.inr z)).val) heq
          simp only [ordinalSumCombineEquiv_inr] at h
          omega)))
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
      refine ⟨(σL, σR), Finset.mem_product.mpr
        ⟨mem_linearExtensions.mpr fun a b hab => σExt.property (Sum.inl a) (Sum.inl b) hab,
         Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => by
           have h1 : Fintype.card V₁ ≤ (σ (Sum.inr a)).val := ordinalSum_card_le_inr_val P Q σExt a
           have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
           have hlt_ab : (σ (Sum.inr a)).val < (σ (Sum.inr b)).val :=
             σExt.property (Sum.inr a) (Sum.inr b) hab
           change (σ (Sum.inr a)).val - Fintype.card V₁ < (σ (Sum.inr b)).val - Fintype.card V₁
           omega, by
           have h1 : Fintype.card V₁ ≤ (σ (Sum.inr x)).val := ordinalSum_card_le_inr_val P Q σExt x
           have h2 : Fintype.card V₁ ≤ (σ (Sum.inr y)).val := ordinalSum_card_le_inr_val P Q σExt y
           have hltv : (σ (Sum.inr x)).val < (σ (Sum.inr y)).val := hlt
           change (σ (Sum.inr x)).val - Fintype.card V₁ < (σ (Sum.inr y)).val - Fintype.card V₁
           omega⟩⟩, ?_⟩
      refine Equiv.ext fun u => Fin.ext ?_
      rcases u with a | b
      · rw [ordinalSumCombineEquiv_inl]; rfl
      · rw [ordinalSumCombineEquiv_inr]
        have hge : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
        change Fintype.card V₁ + ((σ (Sum.inr b)).val - Fintype.card V₁) = (σ (Sum.inr b)).val
        omega)

theorem pairBalance_ordinalSum_inr (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₂) :
    pairBalance (P.ordinalSum Q) (Sum.inr x) (Sum.inr y) = pairBalance Q x y := by
  have hP : (extCount P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero P)
  unfold pairBalance pairProb
  rw [pairBefore_ordinalSum_inr, pairBefore_ordinalSum_inr, extCount_ordinalSum]
  push_cast
  rw [mul_div_mul_left _ _ hP, mul_div_mul_left _ _ hP]

/-- Exact ordinal-sum poset balance: $\delta(P \oplus Q) = \max(\delta(P), \delta(Q))$. -/
theorem posetBalance_ordinalSum (P : FinPoset V₁) (Q : FinPoset V₂) :
    posetBalance (P.ordinalSum Q) = max (posetBalance P) (posetBalance Q) := by
  apply le_antisymm
  · rw [posetBalance_le_iff (P.ordinalSum Q) (le_trans (posetBalance_nonneg P) (le_max_left _ _))]
    rintro (x₁ | y₁) (x₂ | y₂) hinc
    · rw [pairBalance_ordinalSum_inl]
      exact le_trans (le_posetBalance_of_incomp P
        ⟨fun h => hinc.1 (congrArg Sum.inl h), hinc.2.1, hinc.2.2⟩) (le_max_left _ _)
    · exact False.elim (hinc.2.1 trivial)
    · exact False.elim (hinc.2.2 trivial)
    · rw [pairBalance_ordinalSum_inr]
      exact le_trans (le_posetBalance_of_incomp Q
        ⟨fun h => hinc.1 (congrArg Sum.inr h), hinc.2.1, hinc.2.2⟩) (le_max_right _ _)
  · apply max_le
    · rw [posetBalance_le_iff P (posetBalance_nonneg _)]
      intro x y hinc
      rw [← pairBalance_ordinalSum_inl P Q x y]
      exact le_posetBalance_of_incomp (P.ordinalSum Q)
        ⟨fun h => hinc.1 (Sum.inl.inj h), hinc.2.1, hinc.2.2⟩
    · rw [posetBalance_le_iff Q (posetBalance_nonneg _)]
      intro x y hinc
      rw [← pairBalance_ordinalSum_inr P Q x y]
      exact le_posetBalance_of_incomp (P.ordinalSum Q)
        ⟨fun h => hinc.1 (Sum.inr.inj h), hinc.2.1, hinc.2.2⟩

/-- Explicit equivalence `spWitness7.Carrier ≃ Fin 7` matching `posetSP7`. -/
private def spWitness7ToFin7 : spWitness7.Carrier → Fin 7
  | Sum.inl (Sum.inl (Sum.inl _)) => ⟨0, by decide⟩
  | Sum.inl (Sum.inl (Sum.inr (Sum.inl _))) => ⟨1, by decide⟩
  | Sum.inl (Sum.inl (Sum.inr (Sum.inr _))) => ⟨2, by decide⟩
  | Sum.inl (Sum.inr (Sum.inl _)) => ⟨3, by decide⟩
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl _))) => ⟨4, by decide⟩
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr _))) => ⟨5, by decide⟩
  | Sum.inr _ => ⟨6, by decide⟩

private def fin7ToSpWitness7 : Fin 7 → spWitness7.Carrier
  | ⟨0, _⟩ => Sum.inl (Sum.inl (Sum.inl ⟨0, by decide⟩))
  | ⟨1, _⟩ => Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨0, by decide⟩)))
  | ⟨2, _⟩ => Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨0, by decide⟩)))
  | ⟨3, _⟩ => Sum.inl (Sum.inr (Sum.inl ⟨0, by decide⟩))
  | ⟨4, _⟩ => Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨0, by decide⟩)))
  | ⟨5, _⟩ => Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨0, by decide⟩)))
  | ⟨6, _⟩ => Sum.inr ⟨0, by decide⟩

private def spWitness7EquivFin7 : spWitness7.Carrier ≃ Fin 7 where
  toFun := spWitness7ToFin7
  invFun := fin7ToSpWitness7
  left_inv := by
    rintro (((x | (x | x)) | (x | (x | x))) | x) <;> (fin_cases x; rfl)
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- Exact balance of the inductive series-parallel witness $W_7 = (T \oplus T) + \mathbf{1}$:
$\delta(W_7) = \frac{8}{21}$. -/
theorem posetBalance_spWitness7 : posetBalance spWitness7.toFinPoset = (8 : ℚ) / 21 := by
  have heq : posetBalance spWitness7.toFinPoset = posetBalance posetSP7 := by
    refine posetBalance_eq_of_lt_iff spWitness7.toFinPoset posetSP7 spWitness7EquivFin7 ?_
    rintro (((x | (x | x)) | (x | (x | x))) | x) (((y | (y | y)) | (y | (y | y))) | y) <;>
      (fin_cases x; fin_cases y;
       simp only [spWitness7, spT, SPPoset.toFinPoset, FinPoset.parallelSum, FinPoset.ordinalSum,
         FinPoset.ofStrictRel, FinPoset.singleton, FinPoset.ofPartialOrder,
         spWitness7EquivFin7, spWitness7ToFin7, Equiv.coe_fn_mk,
         posetSP7, FinPoset.ofBoolLt, ltBoolSP7];
       decide)
  rw [heq, posetBalance_posetSP7]

end OrderIsoTransport

/-! ## Section 2: `SPPoset` Structural Locus $\mathcal{T}$ and Narayana Enumeration -/

section SPPosetLocus

/-- An `SPPoset` is a chain iff it is built solely from `atom` and `ordinalSum`. -/
inductive SPPoset.IsChain : SPPoset → Prop where
  | atom : SPPoset.IsChain .atom
  | ordinalSum {P Q : SPPoset} : SPPoset.IsChain P → SPPoset.IsChain Q →
      SPPoset.IsChain (.ordinalSum P Q)

/-- An `SPPoset` represents the $3$-element building block $T = \mathbf{1} + C_2$ (either order). -/
def SPPoset.IsT : SPPoset → Prop
  | .parallelSum P Q =>
      (P.size = 1 ∧ Q.size = 2 ∧ Q.IsChain) ∨ (Q.size = 1 ∧ P.size = 2 ∧ P.IsChain)
  | _ => False

/-- An `SPPoset` is an ordinal sum of $\mathbf{1}$ and $T = \mathbf{1} + C_2$ (including chains). -/
inductive SPPoset.IsInTFamilyOrChain : SPPoset → Prop where
  | atom : SPPoset.IsInTFamilyOrChain .atom
  | tBlock {P : SPPoset} : P.IsT → SPPoset.IsInTFamilyOrChain P
  | ordinalSum {P Q : SPPoset} : SPPoset.IsInTFamilyOrChain P → SPPoset.IsInTFamilyOrChain Q →
      SPPoset.IsInTFamilyOrChain (.ordinalSum P Q)

/-- The series-parallel $\delta = \frac{1}{3}$ equality locus $\mathcal{T}$: non-chain ordinal sums
of $\mathbf{1}$ and $T$ (forward family and order-$14$ converse in Gupta Prop. 3; width-$2$
converse by Aigner; all-orders $\mathcal{SP}$ converse proved in `series_parallel_gap_theorem`). -/
def SPPoset.IsInTFamily (P : SPPoset) : Prop :=
  P.IsInTFamilyOrChain ∧ ¬ P.IsChain

theorem SPPoset.IsChain.isInTFamilyOrChain {P : SPPoset} (h : P.IsChain) :
    P.IsInTFamilyOrChain := by
  induction h with
  | atom => exact .atom
  | ordinalSum _ _ ih1 ih2 => exact .ordinalSum ih1 ih2

theorem SPPoset.size_eq_one_iff (P : SPPoset) : P.size = 1 ↔ P = .atom := by
  cases P with
  | atom => simp [SPPoset.size]
  | parallelSum A B =>
    have h1 := A.size_pos
    have h2 := B.size_pos
    simp [SPPoset.size]; omega
  | ordinalSum A B =>
    have h1 := A.size_pos
    have h2 := B.size_pos
    simp [SPPoset.size]; omega

theorem SPPoset.chain_size_two_eq {P : SPPoset} (hc : P.IsChain) (hs : P.size = 2) :
    P = .ordinalSum .atom .atom := by
  cases hc with
  | atom => simp [SPPoset.size] at hs
  | ordinalSum hA hB =>
    rename_i A B
    have h1 := A.size_pos
    have h2 := B.size_pos
    simp only [SPPoset.size] at hs
    have hA1 : A = .atom := (A.size_eq_one_iff).mp (by omega)
    have hB1 : B = .atom := (B.size_eq_one_iff).mp (by omega)
    subst hA1; subst hB1; rfl

theorem SPPoset.isChain_iff_no_incomp (P : SPPoset) :
    P.IsChain ↔ ∀ x y : P.Carrier, ¬ P.toFinPoset.incomp x y := by
  induction P with
  | atom =>
    refine ⟨fun _ x y hinc => hinc.1 (Subsingleton.elim (α := Fin 1) x y), fun _ => .atom⟩
  | parallelSum A B _ _ =>
    constructor
    · intro hc; cases hc
    · intro hall
      have hA : Nonempty A.Carrier := by
        have := A.card_carrier; have := A.size_pos
        exact Fintype.card_pos_iff.mp (by omega)
      have hB : Nonempty B.Carrier := by
        have := B.card_carrier; have := B.size_pos
        exact Fintype.card_pos_iff.mp (by omega)
      rcases hA with ⟨a⟩
      rcases hB with ⟨b⟩
      exact False.elim (hall (Sum.inl a) (Sum.inr b) ⟨Sum.inl_ne_inr, id, id⟩)
  | ordinalSum A B ihA ihB =>
    constructor
    · intro hc
      cases hc with
      | ordinalSum hA hB =>
        rintro (x₁ | y₁) (x₂ | y₂) hinc
        · exact ihA.mp hA x₁ x₂ ⟨fun h => hinc.1 (congrArg Sum.inl h), hinc.2.1, hinc.2.2⟩
        · exact hinc.2.1 trivial
        · exact hinc.2.2 trivial
        · exact ihB.mp hB y₁ y₂ ⟨fun h => hinc.1 (congrArg Sum.inr h), hinc.2.1, hinc.2.2⟩
    · intro hall
      refine .ordinalSum (ihA.mpr fun x₁ x₂ hinc => ?_) (ihB.mpr fun y₁ y₂ hinc => ?_)
      · exact hall (Sum.inl x₁) (Sum.inl x₂) ⟨fun h => hinc.1 (Sum.inl.inj h), hinc.2.1, hinc.2.2⟩
      · exact hall (Sum.inr y₁) (Sum.inr y₂) ⟨fun h => hinc.1 (Sum.inr.inj h), hinc.2.1, hinc.2.2⟩

theorem SPPoset.posetBalance_eq_zero_of_isChain {P : SPPoset} (hc : P.IsChain) :
    posetBalance P.toFinPoset = 0 := by
  apply le_antisymm _ (posetBalance_nonneg _)
  rw [posetBalance_le_iff _ le_rfl]
  intro x y hinc
  exact False.elim ((P.isChain_iff_no_incomp.mp hc) x y hinc)

private def spTEquivFin3 : spT.Carrier ≃ Fin 3 where
  toFun
    | Sum.inl _ => ⟨0, by decide⟩
    | Sum.inr (Sum.inl _) => ⟨1, by decide⟩
    | Sum.inr (Sum.inr _) => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => Sum.inl ⟨0, by decide⟩
    | ⟨1, _⟩ => Sum.inr (Sum.inl ⟨0, by decide⟩)
    | ⟨2, _⟩ => Sum.inr (Sum.inr ⟨0, by decide⟩)
  left_inv := by rintro (x | (x | x)) <;> (fin_cases x; rfl)
  right_inv := by intro i; fin_cases i <;> rfl

private theorem spT_lt_iff_posetT (x y : spT.Carrier) :
    spT.toFinPoset.lt x y ↔ posetT.lt (spTEquivFin3 x) (spTEquivFin3 y) := by
  rcases x with x | (x | x) <;> rcases y with y | (y | y) <;>
    (fin_cases x; fin_cases y;
     simp only [spT, SPPoset.toFinPoset, FinPoset.parallelSum, FinPoset.ordinalSum,
       FinPoset.ofStrictRel, FinPoset.singleton, FinPoset.ofPartialOrder,
       spTEquivFin3, posetT, FinPoset.ofBoolLt, ltBoolT];
     decide)

theorem posetBalance_spT : posetBalance spT.toFinPoset = (1 : ℚ) / 3 := by
  have heq : posetBalance spT.toFinPoset = posetBalance posetT :=
    posetBalance_eq_of_lt_iff spT.toFinPoset posetT spTEquivFin3 spT_lt_iff_posetT
  rw [heq, posetBalance_posetT]

theorem SPPoset.posetBalance_of_isT {P : SPPoset} (hT : P.IsT) :
    posetBalance P.toFinPoset = (1 : ℚ) / 3 := by
  cases P with
  | atom => exact False.elim hT
  | ordinalSum _ _ => exact False.elim hT
  | parallelSum A B =>
    rcases hT with ⟨hA1, hB2, hBc⟩ | ⟨hB1, hA2, hAc⟩
    · have hAeq : A = .atom := (A.size_eq_one_iff).mp hA1
      have hBeq : B = .ordinalSum .atom .atom := SPPoset.chain_size_two_eq hBc hB2
      subst hAeq; subst hBeq
      exact posetBalance_spT
    · have hBeq : B = .atom := (B.size_eq_one_iff).mp hB1
      have hAeq : A = .ordinalSum .atom .atom := SPPoset.chain_size_two_eq hAc hA2
      subst hAeq; subst hBeq
      change posetBalance ((SPPoset.ordinalSum .atom .atom).toFinPoset.parallelSum
        SPPoset.atom.toFinPoset) = (1 : ℚ) / 3
      rw [posetBalance_parallelSum_comm]
      exact posetBalance_spT

theorem SPPoset.posetBalance_of_isInTFamily {P : SPPoset} (hF : P.IsInTFamily) :
    posetBalance P.toFinPoset = (1 : ℚ) / 3 := by
  rcases hF with ⟨hTC, hnc⟩
  induction hTC with
  | atom => exact False.elim (hnc .atom)
  | tBlock hT => exact SPPoset.posetBalance_of_isT hT
  | ordinalSum h1 h2 ih1 ih2 =>
    rename_i A B
    change posetBalance (A.toFinPoset.ordinalSum B.toFinPoset) = (1 : ℚ) / 3
    rw [posetBalance_ordinalSum]
    by_cases hAc : A.IsChain
    · have hBnc : ¬ B.IsChain := fun hBc => hnc (.ordinalSum hAc hBc)
      rw [SPPoset.posetBalance_eq_zero_of_isChain hAc, ih2 hBnc]
      norm_num
    · by_cases hBc : B.IsChain
      · rw [ih1 hAc, SPPoset.posetBalance_eq_zero_of_isChain hBc]
        norm_num
      · rw [ih1 hAc, ih2 hBc, max_self]

/-- Total vertex count of a `{1, T}`-block composition (`false` = $\mathbf{1}$, `true` = $T$). -/
def tBlockSize : List Bool → ℕ
  | [] => 0
  | false :: bs => 1 + tBlockSize bs
  | true :: bs => 3 + tBlockSize bs

theorem tBlockSize_append (bs₁ bs₂ : List Bool) :
    tBlockSize (bs₁ ++ bs₂) = tBlockSize bs₁ + tBlockSize bs₂ := by
  induction bs₁ with
  | nil => simp [tBlockSize]
  | cons b bs ih =>
    cases b <;> simp [tBlockSize, ih, Nat.add_assoc]

/-- Structural 3-window accumulator `(t(n), t(n+1), t(n+2))` for `{1, T}`-block compositions. -/
def tCompositionsTriple : ℕ → List (List Bool) × List (List Bool) × List (List Bool)
  | 0 => ([[]], [[false]], [[false, false]])
  | n + 1 =>
      let p := tCompositionsTriple n
      (p.2.1, p.2.2, p.2.2.map (false :: ·) ++ p.1.map (true :: ·))

/-- Canonical enumeration of all `{1, T}`-block compositions of order $n$. -/
def tCompositions (n : ℕ) : List (List Bool) :=
  (tCompositionsTriple n).1

private theorem tCompositions_zero : tCompositions 0 = [[]] := rfl
private theorem tCompositions_one : tCompositions 1 = [[false]] := rfl
private theorem tCompositions_two : tCompositions 2 = [[false, false]] := rfl
private theorem tCompositions_add_three (n : ℕ) :
    tCompositions (n + 3) =
      (tCompositions (n + 2)).map (false :: ·) ++ (tCompositions n).map (true :: ·) := rfl

theorem tCompositions_length_eq_narayanaA : ∀ n : ℕ, (tCompositions n).length = narayanaA n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    simp only [tCompositions_add_three, narayanaA, List.length_append, List.length_map]
    rw [tCompositions_length_eq_narayanaA (n + 2), tCompositions_length_eq_narayanaA n]

theorem mem_tCompositions_iff : ∀ (n : ℕ) (bs : List Bool),
    bs ∈ tCompositions n ↔ tBlockSize bs = n
  | 0, bs => by
    cases bs with
    | nil => simp [tCompositions_zero, tBlockSize]
    | cons b tl => cases b <;> simp [tCompositions_zero, tBlockSize]
  | 1, bs => by
    cases bs with
    | nil => simp [tCompositions_one, tBlockSize]
    | cons b tl =>
      cases b
      · cases tl with
        | nil => simp [tCompositions_one, tBlockSize]
        | cons b2 tl2 => cases b2 <;> simp [tCompositions_one, tBlockSize]
      · simp [tCompositions_one, tBlockSize]; omega
  | 2, bs => by
    cases bs with
    | nil => simp [tCompositions_two, tBlockSize]
    | cons b tl =>
      cases b
      · cases tl with
        | nil => simp [tCompositions_two, tBlockSize]
        | cons b2 tl2 =>
          cases b2
          · cases tl2 with
            | nil => simp [tCompositions_two, tBlockSize]
            | cons b3 tl3 => cases b3 <;> (simp [tCompositions_two, tBlockSize]; omega)
          · simp [tCompositions_two, tBlockSize]; omega
      · simp [tCompositions_two, tBlockSize]; omega
  | n + 3, bs => by
    cases bs with
    | nil => simp [tCompositions_add_three, tBlockSize]
    | cons b tl =>
      cases b
      · simp only [tCompositions_add_three, List.mem_append, List.mem_map, List.cons.injEq,
          Bool.true_eq_false, false_and, and_false, exists_false, or_false, true_and, exists_eq_right, tBlockSize]
        rw [mem_tCompositions_iff (n + 2) tl]
        constructor <;> intro h <;> omega
      · simp only [tCompositions_add_three, List.mem_append, List.mem_map, List.cons.injEq,
          Bool.false_eq_true, false_and, and_false, exists_false, false_or, true_and, exists_eq_right, tBlockSize]
        rw [mem_tCompositions_iff n tl]
        constructor <;> intro h <;> omega

theorem tCompositions_nodup : ∀ n : ℕ, (tCompositions n).Nodup
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    rw [tCompositions_add_three]
    rw [List.nodup_append]
    refine ⟨(tCompositions_nodup (n + 2)).map (fun _ _ h => (List.cons.inj h).2),
            (tCompositions_nodup n).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro a ha b hb hab
    rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
    cases hab

/-- Non-chain `{1, T}`-compositions of order $n$ are counted exactly by $a(n) - 1$ (`narayanaA n - 1`). -/
theorem tFamilyCompositions_count_eq_narayanaA_sub_one (n : ℕ) :
    ((tCompositions n).filter (fun bs => bs.any id)).length = narayanaA n - 1 := by
  have hpart : (tCompositions n).length =
      ((tCompositions n).filter (fun bs => bs.any id)).length +
      ((tCompositions n).filter (fun bs => !(bs.any id))).length := by
    have haux : ∀ (l : List (List Bool)),
        l.length = (l.filter (fun bs => bs.any id)).length +
          (l.filter (fun bs => !(bs.any id))).length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        cases hx : x.any id <;> simp [hx, ih] <;> omega
    exact haux (tCompositions n)
  have hallFalse_uniq : ∀ bs : List Bool, bs ∈ tCompositions n → bs.any id = false →
      bs = List.replicate n false := by
    intro bs hmem hfalse
    have hsz : tBlockSize bs = n := (mem_tCompositions_iff n bs).mp hmem
    have hall : ∀ b ∈ bs, b = false := by
      intro b hb
      cases b with
      | false => rfl
      | true =>
        have : bs.any id = true := List.any_eq_true.mpr ⟨true, hb, rfl⟩
        rw [this] at hfalse; cases hfalse
    have hlen : bs.length = n := by
      have hlen_aux : ∀ (l : List Bool), (∀ b ∈ l, b = false) → l.length = tBlockSize l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons b tl ih =>
          have hb : b = false := hl b (List.mem_cons_self ..)
          subst hb
          simp only [List.length_cons, tBlockSize]
          have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          omega
      rw [hlen_aux bs hall, hsz]
    exact List.eq_replicate_iff.mpr ⟨hlen, hall⟩
  have hrep_mem : List.replicate n false ∈ (tCompositions n).filter (fun bs => !(bs.any id)) := by
    rw [List.mem_filter]
    refine ⟨(mem_tCompositions_iff n _).mpr ?_, ?_⟩
    · clear hpart hallFalse_uniq
      induction n with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, tBlockSize, ih]; omega
    · simp only [Bool.not_eq_true', List.any_eq_false]
      intro x hx
      rw [List.mem_replicate] at hx
      simp [hx.2]
  have hnodup : ((tCompositions n).filter (fun bs => !(bs.any id))).Nodup :=
    (tCompositions_nodup n).filter _
  have hsub : ∀ bs ∈ (tCompositions n).filter (fun bs => !(bs.any id)),
      bs = List.replicate n false := by
    intro bs hbs
    rcases List.mem_filter.mp hbs with ⟨hm, hf⟩
    exact hallFalse_uniq bs hm (by simpa using hf)
  have hlen1 : ((tCompositions n).filter (fun bs => !(bs.any id))).length = 1 := by
    cases h : (tCompositions n).filter (fun bs => !(bs.any id)) with
    | nil => rw [h] at hrep_mem; cases hrep_mem
    | cons x tl =>
      cases tl with
      | nil => rfl
      | cons y tl2 =>
        rw [h] at hnodup hsub
        have hx : x = List.replicate n false := hsub x (List.mem_cons_self ..)
        have hy : y = List.replicate n false := hsub y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne : x ≠ y := fun heq => (List.nodup_cons.mp hnodup).1 (heq ▸ List.mem_cons_self ..)
        exact False.elim (hne (hx.trans hy.symm))
  rw [tCompositions_length_eq_narayanaA, hlen1] at hpart
  omega

end SPPosetLocus

/-! ## Section 3: Cross-Pair Rank Distributions & Exact Shuffle Formula -/

section CrossPairShuffle

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Number of linear extensions of $P$ placing $x$ at 0-indexed rank $i$. -/
def rankCount (P : FinPoset V) (x : V) (i : ℕ) : ℕ :=
  ((linearExtensions P).filter (fun σ => (σ x).val = i)).card

theorem sum_rankCount (P : FinPoset V) (x : V) :
    ∑ i ∈ Finset.range (Fintype.card V), rankCount P x i = extCount P := by
  unfold rankCount extCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hσ, _⟩ => hσ, fun hσ => ⟨(σ x).val, (σ x).isLt, hσ, rfl⟩⟩
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ h1 h2
    exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

theorem sum_rankCount_mul_succ (P : FinPoset V) (x : V) :
    ((∑ i ∈ Finset.range (Fintype.card V), (i + 1) * rankCount P x i : ℕ) : ℚ) =
      avgHeight P x * (extCount P : ℚ) := by
  have he_ne : (extCount P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero P)
  unfold avgHeight avgRank0
  have hsum_nat : ∑ i ∈ Finset.range (Fintype.card V), (i + 1) * rankCount P x i =
      ∑ σ ∈ linearExtensions P, ((σ x).val + 1) := by
    have h1 : ∀ i : ℕ, (i + 1) * rankCount P x i =
        ∑ σ ∈ (linearExtensions P).filter (fun σ => (σ x).val = i), ((σ x).val + 1) := by
      intro i
      rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
      simp [rankCount, mul_comm]
    simp_rw [h1]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hσ, _⟩ => hσ, fun hσ => ⟨(σ x).val, (σ x).isLt, hσ, rfl⟩⟩
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum_nat]
  have hsplit : (∑ σ ∈ linearExtensions P, ((σ x).val + 1) : ℕ) =
      (∑ σ ∈ linearExtensions P, (σ x).val) + extCount P := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, extCount]
  rw [hsplit]
  push_cast
  rw [add_mul, one_mul, div_mul_cancel₀ _ he_ne, add_comm]

/-- Single shuffle-step binomial count $\binom{i + s}{i}\binom{a - 1 - i + b - s}{a - 1 - i}$
(0-indexed rank $0 \le i < a$, $0 \le s \le b$). -/
def deltaTerm (a b i s : ℕ) : ℕ :=
  (i + s).choose i * (a - 1 - i + (b - s)).choose (a - 1 - i)

/-- Cumulative shuffle count $\sum_{s = 0}^{j} \text{deltaTerm } a\, b\, i\, s$
(number of $a$-subsets of $\mathrm{Fin}(a + b)$ whose $i$-th element precedes the $j$-th element of its complement). -/
def shufflePrefix (a b i j : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (j + 1), deltaTerm a b i s

open Classical in
private theorem card_slots_ith_eq {a b i s : ℕ} (hi : i < a) (hs : s ≤ b) :
    (((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter fun S =>
      ∃ hS : S.card = a, (S.orderIsoOfFin hS ⟨i, hi⟩).val.val = i + s).card =
      deltaTerm a b i s := by
  let k : Fin (a + b) := ⟨i + s, by omega⟩
  let loSet : Finset (Fin (a + b)) := Finset.univ.filter (fun t => t.val < i + s)
  let hiSet : Finset (Fin (a + b)) := Finset.univ.filter (fun t => i + s < t.val)
  have hlo_card : loSet.card = i + s := by
    have hbij : loSet.card = (Finset.range (i + s)).card := by
      refine Finset.card_bij (fun t _ => t.val)
        (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [hbij, Finset.card_range]
  have hhi_card : hiSet.card = a - 1 - i + (b - s) := by
    have hbij : hiSet.card = (Finset.range (a - 1 - i + (b - s))).card := by
      refine Finset.card_bij (fun t _ => t.val - (i + s + 1))
        (fun t ht => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht).2; have := t.isLt; omega))
        (fun t₁ ht₁ t₂ ht₂ h => by
          have h1 := (Finset.mem_filter.mp ht₁).2
          have h2 := (Finset.mem_filter.mp ht₂).2
          exact Fin.ext (by omega))
        (fun m hm => ⟨⟨m + i + s + 1, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
    rw [hbij, Finset.card_range]
  conv_rhs =>
    rw [deltaTerm, ← hlo_card, ← hhi_card, ← Finset.card_powersetCard, ← Finset.card_powersetCard,
      ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => p.1 ∪ ({k} ∪ p.2))
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_powersetCard.mp hp1 with ⟨hsub1, hcard1⟩
      rcases Finset.mem_powersetCard.mp hp2 with ⟨hsub2, hcard2⟩
      have hdisj_k2 : Disjoint ({k} : Finset _) p.2 := by
        rw [Finset.disjoint_singleton_left]
        intro hk2
        have := (Finset.mem_filter.mp (hsub2 hk2)).2
        dsimp [k] at this; omega
      have hdisj_1k2 : Disjoint p.1 ({k} ∪ p.2) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have hlt1 := (Finset.mem_filter.mp (hsub1 ht1)).2
        rcases Finset.mem_union.mp ht2 with htk | htp2
        · rw [Finset.mem_singleton.mp htk] at hlt1; dsimp [k] at hlt1; omega
        · have hgt2 := (Finset.mem_filter.mp (hsub2 htp2)).2; omega
      have hcardS : (p.1 ∪ ({k} ∪ p.2)).card = a := by
        rw [Finset.card_union_of_disjoint hdisj_1k2, Finset.card_union_of_disjoint hdisj_k2,
          Finset.card_singleton, hcard1, hcard2]; omega
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS⟩, hcardS, ?_⟩
      -- Show the `i`-th element of `S = p.1 ∪ {k} ∪ p.2` is `k`:
      let S := p.1 ∪ ({k} ∪ p.2)
      have hk_mem : k ∈ S := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self k))
      let idx := (S.orderIsoOfFin hcardS).symm ⟨k, hk_mem⟩
      have hidx_val : idx.val = i := by
        have hlt_eq : (Finset.univ.filter fun j : Fin a => j < idx).card = i := by
          have h1 : (Finset.univ.filter fun j : Fin a => j < idx).card =
              (S.filter fun t => t < k).card := by
            refine Finset.card_bij (fun j _ => (S.orderIsoOfFin hcardS j).val)
              (fun j hj => Finset.mem_filter.mpr ⟨(S.orderIsoOfFin hcardS j).property, by
                have hjlt : j < idx := (Finset.mem_filter.mp hj).2
                have hmon : (S.orderIsoOfFin hcardS j).val < (S.orderIsoOfFin hcardS idx).val :=
                  (S.orderIsoOfFin hcardS).strictMono hjlt
                have hidx_apply : (S.orderIsoOfFin hcardS idx).val = k :=
                  congrArg Subtype.val ((S.orderIsoOfFin hcardS).apply_symm_apply ⟨k, hk_mem⟩)
                rwa [hidx_apply] at hmon⟩)
              (fun j₁ _ j₂ _ heq => (S.orderIsoOfFin hcardS).injective (Subtype.ext heq))
              (fun t ht => by
                rcases Finset.mem_filter.mp ht with ⟨htS, htk⟩
                refine ⟨(S.orderIsoOfFin hcardS).symm ⟨t, htS⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                rw [← (S.orderIsoOfFin hcardS).lt_iff_lt]
                simpa [idx] using htk)
          have h2 : S.filter (fun t => t < k) = p.1 := by
            ext t
            simp only [Finset.mem_filter, S, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨ht1 | rfl | ht2, htk⟩
              · exact ht1
              · exact False.elim (lt_irrefl k htk)
              · have := (Finset.mem_filter.mp (hsub2 ht2)).2
                have : t.val < i + s := htk
                omega
            · intro ht1
              exact ⟨Or.inl ht1, (Finset.mem_filter.mp (hsub1 ht1)).2⟩
          rw [h1, h2, hcard1]
        have hlt_card : (Finset.univ.filter fun j : Fin a => j < idx).card = idx.val := by
          have hb : (Finset.univ.filter fun j : Fin a => j < idx).card =
              (Finset.range idx.val).card :=
            Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun j₁ _ j₂ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) idx.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          rw [hb, Finset.card_range]
        omega
      have hidx_eq : idx = ⟨i, hi⟩ := Fin.ext hidx_val
      have happly := congrArg (fun j => (S.orderIsoOfFin hcardS j).val.val) hidx_eq
      have hidx_apply : (S.orderIsoOfFin hcardS idx).val.val = i + s :=
        congrArg (fun x => x.val.val) ((S.orderIsoOfFin hcardS).apply_symm_apply ⟨k, hk_mem⟩)
      exact happly.symm.trans hidx_apply)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
      rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
      rcases Finset.mem_powersetCard.mp h11 with ⟨hs11, _⟩
      rcases Finset.mem_powersetCard.mp h12 with ⟨hs12, _⟩
      rcases Finset.mem_powersetCard.mp h21 with ⟨hs21, _⟩
      rcases Finset.mem_powersetCard.mp h22 with ⟨hs22, _⟩
      refine Prod.ext (Finset.ext fun t => ?_) (Finset.ext fun t => ?_)
      · constructor
        · intro ht
          have hmem : t ∈ p₂.1 ∪ ({k} ∪ p₂.2) := heq ▸ Finset.mem_union_left _ ht
          have hlt := (Finset.mem_filter.mp (hs11 ht)).2
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · rcases Finset.mem_union.mp h with hk' | h2
            · rw [Finset.mem_singleton.mp hk'] at hlt; dsimp [k] at hlt; omega
            · have := (Finset.mem_filter.mp (hs22 h2)).2; omega
        · intro ht
          have hmem : t ∈ p₁.1 ∪ ({k} ∪ p₁.2) := heq.symm ▸ Finset.mem_union_left _ ht
          have hlt := (Finset.mem_filter.mp (hs21 ht)).2
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · rcases Finset.mem_union.mp h with hk' | h1
            · rw [Finset.mem_singleton.mp hk'] at hlt; dsimp [k] at hlt; omega
            · have := (Finset.mem_filter.mp (hs12 h1)).2; omega
      · constructor
        · intro ht
          have hmem : t ∈ p₂.1 ∪ ({k} ∪ p₂.2) := heq ▸ Finset.mem_union_right _ (Finset.mem_union_right _ ht)
          have hgt := (Finset.mem_filter.mp (hs12 ht)).2
          rcases Finset.mem_union.mp hmem with h1 | h
          · have := (Finset.mem_filter.mp (hs21 h1)).2; omega
          · rcases Finset.mem_union.mp h with hk' | h2
            · rw [Finset.mem_singleton.mp hk'] at hgt; dsimp [k] at hgt; omega
            · exact h2
        · intro ht
          have hmem : t ∈ p₁.1 ∪ ({k} ∪ p₁.2) := heq.symm ▸ Finset.mem_union_right _ (Finset.mem_union_right _ ht)
          have hgt := (Finset.mem_filter.mp (hs22 ht)).2
          rcases Finset.mem_union.mp hmem with h1 | h
          · have := (Finset.mem_filter.mp (hs11 h1)).2; omega
          · rcases Finset.mem_union.mp h with hk' | h2
            · rw [Finset.mem_singleton.mp hk'] at hgt; dsimp [k] at hgt; omega
            · exact h2)
    (fun S hS_f => by
      rcases Finset.mem_filter.mp hS_f with ⟨hS_pow, hcardS, hith⟩
      let p1 := S.filter (fun t => t.val < i + s)
      let p2 := S.filter (fun t => i + s < t.val)
      have hk_eq : (S.orderIsoOfFin hcardS ⟨i, hi⟩).val = k := Fin.ext hith
      have hk_mem : k ∈ S := hk_eq ▸ (S.orderIsoOfFin hcardS ⟨i, hi⟩).property
      have hp1_card : p1.card = i := by
        have h1 : p1.card = (Finset.univ.filter fun j : Fin a => j < ⟨i, hi⟩).card := by
          symm
          refine Finset.card_bij (fun j _ => (S.orderIsoOfFin hcardS j).val)
            (fun j hj => Finset.mem_filter.mpr ⟨(S.orderIsoOfFin hcardS j).property, by
              have hmon : (S.orderIsoOfFin hcardS j).val.val < (S.orderIsoOfFin hcardS ⟨i, hi⟩).val.val :=
                (S.orderIsoOfFin hcardS).strictMono (Finset.mem_filter.mp hj).2
              rwa [hith] at hmon⟩)
            (fun j₁ _ j₂ _ heq => (S.orderIsoOfFin hcardS).injective (Subtype.ext heq))
            (fun t ht => by
              rcases Finset.mem_filter.mp ht with ⟨htS, htlt⟩
              refine ⟨(S.orderIsoOfFin hcardS).symm ⟨t, htS⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              rw [← (S.orderIsoOfFin hcardS).lt_iff_lt, (S.orderIsoOfFin hcardS).apply_symm_apply]
              change t.val < (S.orderIsoOfFin hcardS ⟨i, hi⟩).val.val
              rwa [hith])
        have h2 : (Finset.univ.filter fun j : Fin a => j < ⟨i, hi⟩).card = (Finset.range i).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hi⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        rw [h1, h2, Finset.card_range]
      have hS_decomp : p1 ∪ ({k} ∪ p2) = S := by
        ext t
        simp only [Finset.mem_union, Finset.mem_singleton, p1, p2, Finset.mem_filter]
        constructor
        · rintro (⟨htS, _⟩ | rfl | ⟨htS, _⟩)
          · exact htS
          · exact hk_mem
          · exact htS
        · intro htS
          rcases lt_trichotomy t.val (i + s) with hlt | heq | hgt
          · exact Or.inl ⟨htS, hlt⟩
          · exact Or.inr (Or.inl (Fin.ext heq))
          · exact Or.inr (Or.inr ⟨htS, hgt⟩)
      have hdisj_k2 : Disjoint ({k} : Finset _) p2 := by
        rw [Finset.disjoint_singleton_left]; intro h; have := (Finset.mem_filter.mp h).2; dsimp [k] at this; omega
      have hdisj_1k2 : Disjoint p1 ({k} ∪ p2) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        have hlt := (Finset.mem_filter.mp ht1).2
        rcases Finset.mem_union.mp ht2 with htk | htp2
        · rw [Finset.mem_singleton.mp htk] at hlt; dsimp [k] at hlt; omega
        · have := (Finset.mem_filter.mp htp2).2; omega
      have hp2_card : p2.card = a - 1 - i := by
        have htot := hcardS
        rw [← hS_decomp, Finset.card_union_of_disjoint hdisj_1k2,
          Finset.card_union_of_disjoint hdisj_k2, Finset.card_singleton, hp1_card] at htot
        omega
      refine ⟨(p1, p2), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, hp1_card⟩,
         Finset.mem_powersetCard.mpr ⟨fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩, hp2_card⟩⟩,
        hS_decomp⟩)

private theorem orderIso_ith_bounds {a b i : ℕ} (hi : i < a)
    (S : Finset (Fin (a + b))) (hS : S.card = a) :
    i ≤ (S.orderIsoOfFin hS ⟨i, hi⟩).val.val ∧
    (S.orderIsoOfFin hS ⟨i, hi⟩).val.val ≤ i + b := by
  let k := (S.orderIsoOfFin hS ⟨i, hi⟩).val.val
  have h1 : i ≤ k := by
    have hsub : (Finset.univ.filter fun j : Fin a => j < ⟨i, hi⟩).image
        (fun j => (S.orderIsoOfFin hS j).val.val) ⊆ Finset.range k := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr ((S.orderIsoOfFin hS).strictMono (Finset.mem_filter.mp hj).2)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
      (S.orderIsoOfFin hS).injective (Subtype.ext (Fin.ext h))), Finset.card_range] at hle
    have hfi : (Finset.univ.filter fun j : Fin a => j < ⟨i, hi⟩).card = i := by
      have hb : (Finset.univ.filter fun j : Fin a => j < ⟨i, hi⟩).card = (Finset.range i).card :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hb, Finset.card_range]
    omega
  have h2 : k ≤ i + b := by
    have hsub : (Finset.univ.filter fun j : Fin a => ⟨i, hi⟩ < j).image
        (fun j => (S.orderIsoOfFin hS j).val.val) ⊆ Finset.Ico (k + 1) (a + b) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
      refine Finset.mem_Ico.mpr ⟨?_, (S.orderIsoOfFin hS j).val.isLt⟩
      have hmon : k < (S.orderIsoOfFin hS j).val.val :=
        (S.orderIsoOfFin hS).strictMono (Finset.mem_filter.mp hj).2
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h =>
      (S.orderIsoOfFin hS).injective (Subtype.ext (Fin.ext h))), Nat.card_Ico] at hle
    have hfi : (Finset.univ.filter fun j : Fin a => ⟨i, hi⟩ < j).card = a - 1 - i := by
      have hb : (Finset.univ.filter fun j : Fin a => ⟨i, hi⟩ < j).card =
          (Finset.range (a - 1 - i)).card :=
        Finset.card_bij (fun j _ => j.val - (i + 1))
          (fun j hj => Finset.mem_range.mpr (by have hlt : i < j.val := (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by
            have h1 : i < j₁.val := (Finset.mem_filter.mp hj₁).2
            have h2 : i < j₂.val := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega))
          (fun m hm => ⟨⟨m + i + 1, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i < m + i + 1; omega⟩, by dsimp; omega⟩)
      rw [hb, Finset.card_range]
    omega
  exact ⟨h1, h2⟩

private theorem orderIso_inl_lt_inr_iff {a b i j : ℕ} (hi : i < a) (hj : j < b)
    (S : Finset (Fin (a + b))) (hS : S.card = a) :
    (S.orderIsoOfFin hS ⟨i, hi⟩).val <
      (Sᶜ.orderIsoOfFin (card_compl_of_card_fin S hS) ⟨j, hj⟩).val ↔
      (S.orderIsoOfFin hS ⟨i, hi⟩).val.val ≤ i + j := by
  let k := (S.orderIsoOfFin hS ⟨i, hi⟩).val
  have hk_S : k ∈ S := (S.orderIsoOfFin hS ⟨i, hi⟩).property
  have hS_lt_card : (S.filter fun t => t < k).card = i := by
    have h1 : (S.filter fun t => t < k).card = (Finset.univ.filter fun u : Fin a => u < ⟨i, hi⟩).card := by
      symm
      refine Finset.card_bij (fun u _ => (S.orderIsoOfFin hS u).val)
        (fun u hu => Finset.mem_filter.mpr ⟨(S.orderIsoOfFin hS u).property,
          (S.orderIsoOfFin hS).strictMono (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => (S.orderIsoOfFin hS).injective (Subtype.ext h))
        (fun t ht => by
          rcases Finset.mem_filter.mp ht with ⟨htS, htk⟩
          refine ⟨(S.orderIsoOfFin hS).symm ⟨t, htS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
          rw [← (S.orderIsoOfFin hS).lt_iff_lt, (S.orderIsoOfFin hS).apply_symm_apply]
          exact htk)
    have h2 : (Finset.univ.filter fun u : Fin a => u < ⟨i, hi⟩).card = (Finset.range i).card :=
      Finset.card_bij (fun u _ => u.val)
        (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [h1, h2, Finset.card_range]
  have htot_lt : (Finset.univ.filter fun t : Fin (a + b) => t < k).card = k.val := by
    have h := Finset.card_bij (s := Finset.univ.filter fun t : Fin (a + b) => t < k)
      (t := Finset.range k.val) (fun t _ => t.val)
      (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
      (fun t₁ _ t₂ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    rw [h, Finset.card_range]
  have hSc_lt_card : (Sᶜ.filter fun t => t < k).card = k.val - i := by
    have hdisj : Disjoint (S.filter fun t => t < k) (Sᶜ.filter fun t => t < k) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
    have hunion : (S.filter fun t => t < k) ∪ (Sᶜ.filter fun t => t < k) =
        Finset.univ.filter fun t : Fin (a + b) => t < k := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      by_cases ht : t ∈ S <;> simp [ht]
    have hsum : (S.filter fun t => t < k).card + (Sᶜ.filter fun t => t < k).card = k.val := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, htot_lt]
    omega
  have hk_bounds := orderIso_ith_bounds hi S hS
  let hSc := card_compl_of_card_fin S hS
  let c_j := (Sᶜ.orderIsoOfFin hSc ⟨j, hj⟩).val
  have hcj_ne : c_j ≠ k := fun heq => by
    have hmem : c_j ∈ S := heq.symm ▸ hk_S
    exact Finset.mem_compl.mp (Sᶜ.orderIsoOfFin hSc ⟨j, hj⟩).property hmem
  have hSc_lt_bij : (Sᶜ.filter fun t => t < k).card =
      (Finset.univ.filter fun u : Fin b => (Sᶜ.orderIsoOfFin hSc u).val < k).card := by
    symm
    refine Finset.card_bij (fun u _ => (Sᶜ.orderIsoOfFin hSc u).val)
      (fun u hu => Finset.mem_filter.mpr ⟨(Sᶜ.orderIsoOfFin hSc u).property, (Finset.mem_filter.mp hu).2⟩)
      (fun u₁ _ u₂ _ h => (Sᶜ.orderIsoOfFin hSc).injective (Subtype.ext h))
      (fun t ht => ⟨(Sᶜ.orderIsoOfFin hSc).symm ⟨t, (Finset.mem_filter.mp ht).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ht).2⟩, by simp⟩)
  constructor
  · intro hlt
    have hsub : (Finset.univ.filter fun u : Fin b => (Sᶜ.orderIsoOfFin hSc u).val < k) ⊆
        Finset.univ.filter fun u : Fin b => u < ⟨j, hj⟩ := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← (Sᶜ.orderIsoOfFin hSc).lt_iff_lt]
      change (Sᶜ.orderIsoOfFin hSc u).val < (Sᶜ.orderIsoOfFin hSc ⟨j, hj⟩).val
      exact lt_trans (Finset.mem_filter.mp hu).2 hlt
    have hle := Finset.card_le_card hsub
    have hjc : (Finset.univ.filter fun u : Fin b => u < ⟨j, hj⟩).card = j := by
      have h := Finset.card_bij (s := Finset.univ.filter fun u : Fin b => u < ⟨j, hj⟩)
        (t := Finset.range j) (fun u _ => u.val)
        (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [h, Finset.card_range]
    rw [← hSc_lt_bij, hSc_lt_card, hjc] at hle
    omega
  · intro hle
    by_contra hnot
    have hcj_lt : c_j < k := lt_of_le_of_ne (le_of_not_gt hnot) hcj_ne
    have hsub : (Finset.univ.filter fun u : Fin b => u ≤ ⟨j, hj⟩) ⊆
        Finset.univ.filter fun u : Fin b => (Sᶜ.orderIsoOfFin hSc u).val < k := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_lt ((Sᶜ.orderIsoOfFin hSc).monotone (Finset.mem_filter.mp hu).2) hcj_lt
    have hcle := Finset.card_le_card hsub
    have hjc : (Finset.univ.filter fun u : Fin b => u ≤ ⟨j, hj⟩).card = j + 1 := by
      have h := Finset.card_bij (s := Finset.univ.filter fun u : Fin b => u ≤ ⟨j, hj⟩)
        (t := Finset.range (j + 1)) (fun u _ => u.val)
        (fun u hu => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hu).2))
        (fun u₁ _ u₂ _ h => Fin.ext h)
        (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩)
      rw [h, Finset.card_range]
    rw [← hSc_lt_bij, hSc_lt_card, hjc] at hcle
    omega

open Classical in
/-- Vandermonde normalization: $\sum_{s = 0}^b \binom{i + s}{i}\binom{a - 1 - i + b - s}{a - 1 - i} = \binom{a + b}{a}$. -/
theorem sum_deltaTerm_eq_choose {a b i : ℕ} (hi : i < a) :
    ∑ s ∈ Finset.range (b + 1), deltaTerm a b i s = (a + b).choose a := by
  have h1 : ∀ s ∈ Finset.range (b + 1), deltaTerm a b i s =
      (((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter fun S =>
        ∃ hS : S.card = a, (S.orderIsoOfFin hS ⟨i, hi⟩).val.val = i + s).card := by
    intro s hs
    exact (card_slots_ith_eq hi (Nat.le_of_lt_succ (Finset.mem_range.mp hs))).symm
  rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
  · have huniv : (Finset.range (b + 1)).biUnion (fun s =>
        ((Finset.univ : Finset (Fin (a + b))).powersetCard a).filter fun S =>
          ∃ hS : S.card = a, (S.orderIsoOfFin hS ⟨i, hi⟩).val.val = i + s) =
        (Finset.univ : Finset (Fin (a + b))).powersetCard a := by
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hS, _⟩; exact hS
      · intro hS
        have hcard : S.card = a := (Finset.mem_powersetCard.mp hS).2
        have hb := orderIso_ith_bounds hi S hcard
        refine ⟨(S.orderIsoOfFin hcard ⟨i, hi⟩).val.val - i, by omega, hS, hcard, by omega⟩
    rw [huniv, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hc1, he1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hc2, he2⟩
    have hsame : i + s₁ = i + s₂ := he1.symm.trans he2
    omega

open Classical in
/-- Exact cross-pair linear-extension count in a parallel sum $P + Q$ via rank distributions and `shufflePrefix`. -/
theorem pairBefore_parallelSum_cross {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x : V₁) (y : V₂) :
    pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) =
      ∑ i ∈ Finset.range (Fintype.card V₁),
        ∑ j ∈ Finset.range (Fintype.card V₂),
          rankCount P x i * rankCount Q y j *
            shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j := by
  let a := Fintype.card V₁
  let b := Fintype.card V₂
  let Slots : Finset (Finset (Fin (a + b))) := Finset.univ.powersetCard a
  have hslot_count : ∀ (i : ℕ) (hi : i ∈ Finset.range a) (j : ℕ) (hj : j ∈ Finset.range b),
      (Slots.filter fun S => ∃ hS : S.card = a,
        (S.orderIsoOfFin hS ⟨i, Finset.mem_range.mp hi⟩).val <
          (Sᶜ.orderIsoOfFin (card_compl_of_card_fin S hS) ⟨j, Finset.mem_range.mp hj⟩).val).card =
        shufflePrefix a b i j := by
    intro i hi j hj
    have hi' : i < a := Finset.mem_range.mp hi
    have hj' : j < b := Finset.mem_range.mp hj
    unfold shufflePrefix
    have hterm : ∀ s ∈ Finset.range (j + 1), deltaTerm a b i s =
        (Slots.filter fun S => ∃ hS : S.card = a, (S.orderIsoOfFin hS ⟨i, hi'⟩).val.val = i + s).card :=
      fun s hs => (card_slots_ith_eq hi' (by have := Finset.mem_range.mp hs; omega)).symm
    rw [Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hSm, hcardS, hlt⟩
        have hle := (orderIso_inl_lt_inr_iff hi' hj' S hcardS).mp hlt
        have hb := orderIso_ith_bounds hi' S hcardS
        refine ⟨(S.orderIsoOfFin hcardS ⟨i, hi'⟩).val.val - i, by omega, hSm, hcardS, by omega⟩
      · rintro ⟨s, hs, hSm, hcardS, heq⟩
        refine ⟨hSm, hcardS, (orderIso_inl_lt_inr_iff hi' hj' S hcardS).mpr (by omega)⟩
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, he1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, he2⟩
      have hsame : i + s₁ = i + s₂ := he1.symm.trans he2
      omega
  -- Partition `pairBefore` triples `(S, σ₁, σ₂)` by `i = (σ₁ x).val` and `j = (σ₂ y).val`:
  let Good := ((Slots ×ˢ linearExtensions P) ×ˢ linearExtensions Q).filter fun t =>
    ∃ hS : t.1.1.card = a,
      (t.1.1.orderIsoOfFin hS (t.1.2 x)).val <
        (t.1.1ᶜ.orderIsoOfFin (card_compl_of_card_fin t.1.1 hS) (t.2 y)).val
  have hbij_good : pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) = Good.card := by
    unfold pairBefore
    symm
    refine Finset.card_bij
      (fun t ht =>
        let hS : t.1.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1).1).2
        parallelShuffleEquiv ⟨t.1.1, hS⟩ t.1.2 t.2)
      (fun t ht => by
        rcases Finset.mem_filter.mp ht with ⟨ht_mem, hcardS, hlt⟩
        rcases Finset.mem_product.mp ht_mem with ⟨ht1, hσ2⟩
        rcases Finset.mem_product.mp ht1 with ⟨hS_mem, hσ1⟩
        refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
          (parallelShuffle_isLinearExtension P Q ⟨t.1.1, hcardS⟩
            ⟨t.1.2, mem_linearExtensions.mp hσ1⟩ ⟨t.2, mem_linearExtensions.mp hσ2⟩), ?_⟩
        rw [Fin.lt_def, parallelShuffleEquiv_inl, parallelShuffleEquiv_inr]
        exact Fin.lt_def.mp hlt)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have hS1 : t₁.1.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₁).1).1).1).2
        have hS2 : t₂.1.1.card = a := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht₂).1).1).1).2
        have hslots_eq : (⟨t₁.1.1, hS1⟩ : {S // S.card = _}) = ⟨t₂.1.1, hS2⟩ := by
          rw [← parallelLeftSlots_shuffle ⟨t₁.1.1, hS1⟩ t₁.1.2 t₁.2,
              ← parallelLeftSlots_shuffle ⟨t₂.1.1, hS2⟩ t₂.1.2 t₂.2, heq]
        have hL_eq : t₁.1.2 = t₂.1.2 := by
          rw [← (parallelExtract_shuffle ⟨t₁.1.1, hS1⟩ t₁.1.2 t₁.2).1,
              ← (parallelExtract_shuffle ⟨t₂.1.1, hS2⟩ t₂.1.2 t₂.2).1, heq]
        have hR_eq : t₁.2 = t₂.2 := by
          rw [← (parallelExtract_shuffle ⟨t₁.1.1, hS1⟩ t₁.1.2 t₁.2).2,
              ← (parallelExtract_shuffle ⟨t₂.1.1, hS2⟩ t₂.1.2 t₂.2).2, heq]
        exact Prod.ext (Prod.ext (congrArg Subtype.val hslots_eq) hL_eq) hR_eq)
      (fun σ hσ => by
        rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hlt⟩
        have hσ_le := mem_linearExtensions.mp hσ_mem
        let S := parallelLeftSlots σ
        let σL := parallelExtractLeft σ
        let σR := parallelExtractRight σ
        refine ⟨((S.val, σL), σR), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.property⟩,
             mem_linearExtensions.mpr fun u₁ u₂ hu => by
               dsimp only [σL]
               rw [← ((parallelLeftSlots σ).val.orderIsoOfFin (parallelLeftSlots σ).property).lt_iff_lt,
                 parallelExtractLeft_orderIso, parallelExtractLeft_orderIso]
               change (finCongr Fintype.card_sum (σ (Sum.inl u₁))).val <
                 (finCongr Fintype.card_sum (σ (Sum.inl u₂))).val
               rw [finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
               exact Fin.lt_def.mp (hσ_le (Sum.inl u₁) (Sum.inl u₂) hu)⟩,
            mem_linearExtensions.mpr fun v₁ v₂ hv => by
               dsimp only [σR]
               rw [← ((parallelLeftSlots σ).valᶜ.orderIsoOfFin
                 (card_compl_of_card_fin _ (parallelLeftSlots σ).property)).lt_iff_lt,
                 parallelExtractRight_orderIso, parallelExtractRight_orderIso]
               change (finCongr Fintype.card_sum (σ (Sum.inr v₁))).val <
                 (finCongr Fintype.card_sum (σ (Sum.inr v₂))).val
               rw [finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast]
               exact Fin.lt_def.mp (hσ_le (Sum.inr v₁) (Sum.inr v₂) hv)⟩,
           S.property, ?_⟩, parallelShuffle_extract σ⟩
        have hshuf := parallelShuffle_extract σ
        have h1 : (S.val.orderIsoOfFin S.property (σL x)).val.val =
            (parallelShuffleEquiv S σL σR (Sum.inl x)).val := (parallelShuffleEquiv_inl S σL σR x).symm
        have h2 : (S.valᶜ.orderIsoOfFin (card_compl_of_card_fin S.val S.property) (σR y)).val.val =
            (parallelShuffleEquiv S σL σR (Sum.inr y)).val := (parallelShuffleEquiv_inr S σL σR y).symm
        rw [Fin.lt_def, h1, h2, hshuf]
        exact Fin.lt_def.mp hlt)
  rw [hbij_good]
  -- Now partition `Good` by `((t.1.2 x).val, (t.2 y).val) ∈ range a ×ˢ range b`:
  rw [← Finset.sum_product']
  have hpart : ∀ p ∈ Finset.range a ×ˢ Finset.range b,
      rankCount P x p.1 * rankCount Q y p.2 * shufflePrefix a b p.1 p.2 =
      (Good.filter fun t => (t.1.2 x).val = p.1 ∧ (t.2 y).val = p.2).card := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    rw [← hslot_count p.1 hi p.2 hj]
    unfold rankCount
    have hmul : (((linearExtensions P).filter fun σ => (σ x).val = p.1).card *
        ((linearExtensions Q).filter fun σ => (σ y).val = p.2).card) *
        (Slots.filter fun S => ∃ hS : S.card = a,
          (S.orderIsoOfFin hS ⟨p.1, Finset.mem_range.mp hi⟩).val <
            (Sᶜ.orderIsoOfFin (card_compl_of_card_fin S hS) ⟨p.2, Finset.mem_range.mp hj⟩).val).card =
        ((Slots.filter fun S => ∃ hS : S.card = a,
          (S.orderIsoOfFin hS ⟨p.1, Finset.mem_range.mp hi⟩).val <
            (Sᶜ.orderIsoOfFin (card_compl_of_card_fin S hS) ⟨p.2, Finset.mem_range.mp hj⟩).val) ×ˢ
          ((linearExtensions P).filter fun σ => (σ x).val = p.1) ×ˢ
          ((linearExtensions Q).filter fun σ => (σ y).val = p.2)).card := by
      simp only [Finset.card_product]; ring
    rw [hmul]
    refine Finset.card_bij (fun q _ => ((q.1, q.2.1), q.2.2))
      (fun q hq => by
        rcases Finset.mem_product.mp hq with ⟨hS_f, hq2⟩
        rcases Finset.mem_product.mp hq2 with ⟨hσ1_f, hσ2_f⟩
        rcases Finset.mem_filter.mp hS_f with ⟨hS_m, hcardS, hlt⟩
        rcases Finset.mem_filter.mp hσ1_f with ⟨hσ1_m, hx_eq⟩
        rcases Finset.mem_filter.mp hσ2_f with ⟨hσ2_m, hy_eq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hS_m, hσ1_m⟩, hσ2_m⟩, hcardS, ?_⟩,
          hx_eq, hy_eq⟩
        have hx' : q.2.1 x = ⟨p.1, Finset.mem_range.mp hi⟩ := Fin.ext hx_eq
        have hy' : q.2.2 y = ⟨p.2, Finset.mem_range.mp hj⟩ := Fin.ext hy_eq
        rw [hx', hy']; exact hlt)
      (fun q₁ _ q₂ _ h => by
        have h1 : q₁.1 = q₂.1 := congrArg (fun t => t.1.1) h
        have h2 : q₁.2.1 = q₂.2.1 := congrArg (fun t => t.1.2) h
        have h3 : q₁.2.2 = q₂.2.2 := congrArg (fun t => t.2) h
        exact Prod.ext h1 (Prod.ext h2 h3))
      (fun t ht => by
        rcases Finset.mem_filter.mp ht with ⟨htG, hx_eq, hy_eq⟩
        rcases Finset.mem_filter.mp htG with ⟨htP, hcardS, hlt⟩
        rcases Finset.mem_product.mp htP with ⟨ht1, hσ2_m⟩
        rcases Finset.mem_product.mp ht1 with ⟨hS_m, hσ1_m⟩
        refine ⟨(t.1.1, (t.1.2, t.2)), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hS_m, hcardS, ?_⟩,
           Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hσ1_m, hx_eq⟩,
            Finset.mem_filter.mpr ⟨hσ2_m, hy_eq⟩⟩⟩, rfl⟩
        have hx' : ⟨p.1, Finset.mem_range.mp hi⟩ = t.1.2 x := Fin.ext hx_eq.symm
        have hy' : ⟨p.2, Finset.mem_range.mp hj⟩ = t.2 y := Fin.ext hy_eq.symm
        rw [hx', hy']; exact hlt)
  rw [Finset.sum_congr rfl hpart, ← Finset.card_biUnion]
  · congr 1
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun htG => ⟨((t.1.2 x).val, (t.2 y).val), ⟨(t.1.2 x).isLt, (t.2 y).isLt⟩, htG, rfl, rfl⟩,
      fun ⟨_, _, htG, _⟩ => htG⟩
  · intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hx1, hy1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨hx2, hy2⟩
    exact hne (Prod.ext (hx1.symm.trans hx2) (hy1.symm.trans hy2))

/-- Singleton parallel-sum probability formula:
$\mathbb{P}_{\mathbf{1} + Q}[x \prec y] = h_Q(y) / (|Q| + 1)$. -/
theorem pairProb_singleton_parallelSum {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (hP1 : Fintype.card V₁ = 1) (Q : FinPoset V₂) (x : V₁) (y : V₂) :
    pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) =
      avgHeight Q y / ((Fintype.card V₂ + 1 : ℕ) : ℚ) := by
  have hP_ext : extCount P = 1 := by
    have hle : extCount P ≤ 1 := by
      rw [← card_linearExtension_eq_extCount]
      refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun σ₁ σ₂ =>
        Subtype.ext (Equiv.ext fun z => Fin.ext (by
          have h1 : (σ₁.val z).val < 1 := hP1 ▸ (σ₁.val z).isLt
          have h2 : (σ₂.val z).val < 1 := hP1 ▸ (σ₂.val z).isLt
          omega))⟩
    have hpos := extCount_pos P
    omega
  have hP_rk0 : rankCount P x 0 = 1 := by
    have hsum := sum_rankCount P x
    rw [hP1, Finset.sum_range_one, hP_ext] at hsum
    exact hsum
  have hpb := pairBefore_parallelSum_cross P Q x y
  rw [hP1, Finset.sum_range_one, hP_rk0] at hpb
  have hshuf : ∀ j : ℕ, j < Fintype.card V₂ → shufflePrefix 1 (Fintype.card V₂) 0 j = j + 1 := by
    intro j _
    unfold shufflePrefix deltaTerm
    simp
  have hpb_simp : pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) =
      ∑ j ∈ Finset.range (Fintype.card V₂), (j + 1) * rankCount Q y j := by
    rw [hpb]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [one_mul, hshuf j (Finset.mem_range.mp hj), mul_comm]
  unfold pairProb
  rw [hpb_simp, extCount_parallelSum, hP1, hP_ext, mul_one, Nat.add_comm 1 (Fintype.card V₂),
    Nat.choose_one_right]
  have havg := sum_rankCount_mul_succ Q y
  rw [havg]
  have hQ_ne : (extCount Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero Q)
  push_cast
  rw [mul_div_mul_right _ _ hQ_ne]

theorem rankCount_ordinalSum_inl {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x : V₁) (i : ℕ) :
    rankCount (P.ordinalSum Q) (Sum.inl x) i = rankCount P x i * extCount Q := by
  unfold rankCount extCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ => ordinalSumCombineEquiv p.1 p.2)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_filter.mp hp1 with ⟨hσ1, hrx⟩
      refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
        (ordinalSumCombine_isLinearExtension P Q ⟨p.1, mem_linearExtensions.mp hσ1⟩
          ⟨p.2, mem_linearExtensions.mp hp2⟩), ?_⟩
      rw [ordinalSumCombineEquiv_inl]; exact hrx)
    (fun p₁ _ p₂ _ heq =>
      Prod.ext
        (Equiv.ext fun z => Fin.ext (by
          have h := congrArg (fun τ => (τ (Sum.inl z)).val) heq
          simpa [ordinalSumCombineEquiv_inl] using h))
        (Equiv.ext fun z => Fin.ext (by
          have h := congrArg (fun τ => (τ (Sum.inr z)).val) heq
          simp only [ordinalSumCombineEquiv_inr] at h
          omega)))
    (fun σ hσ => by
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hrx⟩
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
      have hfR_inj : Function.Injective fR := fun b₁ b₂ h => by
        have h1 : Fintype.card V₁ ≤ (σ (Sum.inr b₁)).val := ordinalSum_card_le_inr_val P Q σExt b₁
        have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b₂)).val := ordinalSum_card_le_inr_val P Q σExt b₂
        have hv : (σ (Sum.inr b₁)).val - Fintype.card V₁ = (σ (Sum.inr b₂)).val - Fintype.card V₁ :=
          congrArg Fin.val h
        exact Sum.inr.inj (σ.injective (Fin.ext (by omega)))
      let σR : V₂ ≃ Fin (Fintype.card V₂) :=
        Equiv.ofBijective fR (bijective_of_injective_of_card_eq hfR_inj (Fintype.card_fin _).symm)
      refine ⟨(σL, σR), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab =>
          σExt.property (Sum.inl a) (Sum.inl b) hab, hrx⟩,
         mem_linearExtensions.mpr fun a b hab => by
          have h1 : Fintype.card V₁ ≤ (σ (Sum.inr a)).val := ordinalSum_card_le_inr_val P Q σExt a
          have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
          have hlt : (σ (Sum.inr a)).val < (σ (Sum.inr b)).val :=
            σExt.property (Sum.inr a) (Sum.inr b) hab
          change (σ (Sum.inr a)).val - Fintype.card V₁ < (σ (Sum.inr b)).val - Fintype.card V₁
          omega⟩, ?_⟩
      refine Equiv.ext fun u => Fin.ext ?_
      rcases u with a | b
      · rw [ordinalSumCombineEquiv_inl]; rfl
      · rw [ordinalSumCombineEquiv_inr]
        have hge : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
        change Fintype.card V₁ + ((σ (Sum.inr b)).val - Fintype.card V₁) = (σ (Sum.inr b)).val
        omega)

theorem rankCount_ordinalSum_inr {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (y : V₂) (i : ℕ) :
    rankCount (P.ordinalSum Q) (Sum.inr y) i =
      if i < Fintype.card V₁ then 0 else extCount P * rankCount Q y (i - Fintype.card V₁) := by
  split_ifs with hilt
  · unfold rankCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ heq
    have hge : Fintype.card V₁ ≤ (σ (Sum.inr y)).val :=
      ordinalSum_card_le_inr_val P Q ⟨σ, mem_linearExtensions.mp hσ⟩ y
    omega
  · unfold rankCount extCount
    rw [← Finset.card_product]
    symm
    refine Finset.card_bij
      (fun p _ => ordinalSumCombineEquiv p.1 p.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_filter.mp hp2 with ⟨hσ2, hry⟩
        refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
          (ordinalSumCombine_isLinearExtension P Q ⟨p.1, mem_linearExtensions.mp hp1⟩
            ⟨p.2, mem_linearExtensions.mp hσ2⟩), ?_⟩
        rw [ordinalSumCombineEquiv_inr, hry]; omega)
      (fun p₁ _ p₂ _ heq =>
        Prod.ext
          (Equiv.ext fun z => Fin.ext (by
            have h := congrArg (fun τ => (τ (Sum.inl z)).val) heq
            simpa [ordinalSumCombineEquiv_inl] using h))
          (Equiv.ext fun z => Fin.ext (by
            have h := congrArg (fun τ => (τ (Sum.inr z)).val) heq
            simp only [ordinalSumCombineEquiv_inr] at h
            omega)))
      (fun σ hσ => by
        rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hry⟩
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
        have hfR_inj : Function.Injective fR := fun b₁ b₂ h => by
          have h1 : Fintype.card V₁ ≤ (σ (Sum.inr b₁)).val := ordinalSum_card_le_inr_val P Q σExt b₁
          have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b₂)).val := ordinalSum_card_le_inr_val P Q σExt b₂
          have hv : (σ (Sum.inr b₁)).val - Fintype.card V₁ = (σ (Sum.inr b₂)).val - Fintype.card V₁ :=
            congrArg Fin.val h
          exact Sum.inr.inj (σ.injective (Fin.ext (by omega)))
        let σR : V₂ ≃ Fin (Fintype.card V₂) :=
          Equiv.ofBijective fR (bijective_of_injective_of_card_eq hfR_inj (Fintype.card_fin _).symm)
        refine ⟨(σL, σR), Finset.mem_product.mpr
          ⟨mem_linearExtensions.mpr fun a b hab => σExt.property (Sum.inl a) (Sum.inl b) hab,
           Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => by
            have h1 : Fintype.card V₁ ≤ (σ (Sum.inr a)).val := ordinalSum_card_le_inr_val P Q σExt a
            have h2 : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
            have hlt : (σ (Sum.inr a)).val < (σ (Sum.inr b)).val :=
              σExt.property (Sum.inr a) (Sum.inr b) hab
            change (σ (Sum.inr a)).val - Fintype.card V₁ < (σ (Sum.inr b)).val - Fintype.card V₁
            omega, by change (σ (Sum.inr y)).val - Fintype.card V₁ = i - Fintype.card V₁; rw [hry]⟩⟩, ?_⟩
        refine Equiv.ext fun u => Fin.ext ?_
        rcases u with a | b
        · rw [ordinalSumCombineEquiv_inl]; rfl
        · rw [ordinalSumCombineEquiv_inr]
          have hge : Fintype.card V₁ ≤ (σ (Sum.inr b)).val := ordinalSum_card_le_inr_val P Q σExt b
          change Fintype.card V₁ + ((σ (Sum.inr b)).val - Fintype.card V₁) = (σ (Sum.inr b)).val
          omega)

/-- Witness that $P$ has a deterministic rank-`pos` element (from a $\mathbf{1}$-block). -/
def HasUnitElem (P : FinPoset V) (pos : ℕ) : Prop :=
  ∃ v : V, ∀ r : ℕ, rankCount P v r = if r = pos then extCount P else 0

/-- Witness that $P$ has three elements with the exact rank distributions of a $T$-block at `[pos, pos + 2]`. -/
def HasTElems (P : FinPoset V) (pos : ℕ) : Prop :=
  (∃ v₁ : V, ∀ r : ℕ, 3 * rankCount P v₁ r =
    (if r = pos then 2 else if r = pos + 1 then 1 else 0) * extCount P) ∧
  (∃ v₂ : V, ∀ r : ℕ, 3 * rankCount P v₂ r =
    (if r = pos then 1 else if r = pos + 1 then 1 else if r = pos + 2 then 1 else 0) * extCount P) ∧
  (∃ v₃ : V, ∀ r : ℕ, 3 * rankCount P v₃ r =
    (if r = pos + 1 then 1 else if r = pos + 2 then 2 else 0) * extCount P)

/-- Block-chain realization predicate matching a `{1, T}`-block list `bs` starting at 0-indexed offset `pos`. -/
def HasBlockChain (P : FinPoset V) : ℕ → List Bool → Prop
  | _, [] => True
  | pos, false :: bs => HasUnitElem P pos ∧ HasBlockChain P (pos + 1) bs
  | pos, true :: bs => HasTElems P pos ∧ HasBlockChain P (pos + 3) bs

private theorem hasBlockChain_append {P : FinPoset V} {pos : ℕ} {bs₁ bs₂ : List Bool}
    (h1 : HasBlockChain P pos bs₁) (h2 : HasBlockChain P (pos + tBlockSize bs₁) bs₂) :
    HasBlockChain P pos (bs₁ ++ bs₂) := by
  induction bs₁ generalizing pos with
  | nil => simpa [tBlockSize] using h2
  | cons b tl ih =>
    cases b
    · exact ⟨h1.1, ih h1.2 (by simpa [tBlockSize, Nat.add_assoc, Nat.add_comm 1] using h2)⟩
    · exact ⟨h1.1, ih h1.2 (by simpa [tBlockSize, Nat.add_assoc, Nat.add_comm 3] using h2)⟩

private theorem hasBlockChain_ordinalSum_left {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) {pos : ℕ} {bs : List Bool}
    (h : HasBlockChain P pos bs) :
    HasBlockChain (P.ordinalSum Q) pos bs := by
  induction bs generalizing pos with
  | nil => trivial
  | cons b tl ih =>
    cases b
    · rcases h with ⟨⟨v, hv⟩, htl⟩
      refine ⟨⟨Sum.inl v, fun r => ?_⟩, ih htl⟩
      rw [rankCount_ordinalSum_inl, hv r, extCount_ordinalSum]
      split_ifs <;> ring
    · rcases h with ⟨⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩, htl⟩
      refine ⟨⟨⟨Sum.inl v₁, fun r => ?_⟩, ⟨Sum.inl v₂, fun r => ?_⟩, ⟨Sum.inl v₃, fun r => ?_⟩⟩, ih htl⟩
      · rw [rankCount_ordinalSum_inl, ← mul_assoc, hv₁ r, extCount_ordinalSum]; ring
      · rw [rankCount_ordinalSum_inl, ← mul_assoc, hv₂ r, extCount_ordinalSum]; ring
      · rw [rankCount_ordinalSum_inl, ← mul_assoc, hv₃ r, extCount_ordinalSum]; ring

private theorem hasBlockChain_ordinalSum_right {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) {pos : ℕ} {bs : List Bool}
    (h : HasBlockChain Q pos bs) :
    HasBlockChain (P.ordinalSum Q) (Fintype.card V₁ + pos) bs := by
  induction bs generalizing pos with
  | nil => trivial
  | cons b tl ih =>
    cases b
    · rcases h with ⟨⟨v, hv⟩, htl⟩
      refine ⟨⟨Sum.inr v, fun r => ?_⟩, ?_⟩
      · rw [rankCount_ordinalSum_inr, extCount_ordinalSum]
        by_cases hlt : r < Fintype.card V₁
        · rw [if_pos hlt, if_neg (by omega)]
        · rw [if_neg hlt, hv (r - Fintype.card V₁)]
          by_cases heq : r = Fintype.card V₁ + pos
          · rw [if_pos (by omega), if_pos heq]
          · rw [if_neg (by omega), if_neg heq, mul_zero]
      · simpa [Nat.add_assoc] using ih htl
    · rcases h with ⟨⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩, htl⟩
      refine ⟨⟨⟨Sum.inr v₁, fun r => ?_⟩, ⟨Sum.inr v₂, fun r => ?_⟩, ⟨Sum.inr v₃, fun r => ?_⟩⟩, ?_⟩
      · rw [rankCount_ordinalSum_inr, extCount_ordinalSum]
        by_cases hlt : r < Fintype.card V₁
        · rw [if_pos hlt, mul_zero, if_neg (by omega), if_neg (by omega), zero_mul]
        · rw [if_neg hlt, mul_left_comm, hv₁ (r - Fintype.card V₁)]
          have h1 : (r - Fintype.card V₁ = pos) ↔ (r = Fintype.card V₁ + pos) := by omega
          have h2 : (r - Fintype.card V₁ = pos + 1) ↔ (r = Fintype.card V₁ + pos + 1) := by omega
          simp only [h1, h2]; ring
      · rw [rankCount_ordinalSum_inr, extCount_ordinalSum]
        by_cases hlt : r < Fintype.card V₁
        · rw [if_pos hlt, mul_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
        · rw [if_neg hlt, mul_left_comm, hv₂ (r - Fintype.card V₁)]
          have h1 : (r - Fintype.card V₁ = pos) ↔ (r = Fintype.card V₁ + pos) := by omega
          have h2 : (r - Fintype.card V₁ = pos + 1) ↔ (r = Fintype.card V₁ + pos + 1) := by omega
          have h3 : (r - Fintype.card V₁ = pos + 2) ↔ (r = Fintype.card V₁ + pos + 2) := by omega
          simp only [h1, h2, h3]; ring
      · rw [rankCount_ordinalSum_inr, extCount_ordinalSum]
        by_cases hlt : r < Fintype.card V₁
        · rw [if_pos hlt, mul_zero, if_neg (by omega), if_neg (by omega), zero_mul]
        · rw [if_neg hlt, mul_left_comm, hv₃ (r - Fintype.card V₁)]
          have h1 : (r - Fintype.card V₁ = pos + 1) ↔ (r = Fintype.card V₁ + pos + 1) := by omega
          have h2 : (r - Fintype.card V₁ = pos + 2) ↔ (r = Fintype.card V₁ + pos + 2) := by omega
          simp only [h1, h2]; ring
      · simpa [Nat.add_assoc] using ih htl

private theorem hasTElems_of_lt_iff {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (e : V₁ ≃ V₂)
    (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) (hP : HasTElems P 0) :
    HasTElems Q 0 := by
  have hrk : ∀ x r, rankCount P x r = rankCount Q (e x) r := by
    intro x r
    have h1 : rankCount P x r = rankCount (P.equivCongr e) (e x) r := by
      unfold rankCount
      refine Finset.card_bij
        (fun σ _ => (e.symm.trans σ).trans (finCongr (Fintype.card_congr e)))
        (fun σ hσ => by
          rcases Finset.mem_filter.mp hσ with ⟨hσm, hrx⟩
          refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => by
            rw [Fin.lt_def]
            simpa [FinPoset.equivCongr_lt] using Fin.lt_def.mp ((mem_linearExtensions.mp hσm) (e.symm a) (e.symm b) hab), ?_⟩
          simpa using hrx)
        (fun σ₁ _ σ₂ _ heq => Equiv.ext fun z => Fin.ext (by
          have := congrArg (fun τ => (τ (e z)).val) heq
          simpa using this))
        (fun τ hτ => by
          rcases Finset.mem_filter.mp hτ with ⟨hτm, hrx⟩
          refine ⟨(e.trans τ).trans (finCongr (Fintype.card_congr e).symm),
            Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => by
              have hlt : (P.equivCongr e).lt (e a) (e b) := by simpa [FinPoset.equivCongr_lt] using hab
              rw [Fin.lt_def]
              simpa using Fin.lt_def.mp ((mem_linearExtensions.mp hτm) (e a) (e b) hlt), by simpa using hrx⟩, ?_⟩
          exact Equiv.ext fun z => Fin.ext (by simp))
    rw [h1]
    unfold rankCount
    rw [linearExtensions_eq_of_lt_iff_same (P.equivCongr e) Q (fun a b => by simpa [FinPoset.equivCongr_lt] using he (e.symm a) (e.symm b))]
  have hext := extCount_eq_of_lt_iff P Q e he
  rcases hP with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩
  refine ⟨⟨e v₁, fun r => by rw [← hrk, ← hext]; exact hv₁ r⟩,
          ⟨e v₂, fun r => by rw [← hrk, ← hext]; exact hv₂ r⟩,
          ⟨e v₃, fun r => by rw [← hrk, ← hext]; exact hv₃ r⟩⟩

private theorem hasTElems_posetT : HasTElems posetT 0 := by
  have he : extCount posetT = 3 := extCount_posetT
  let σ₀ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := Equiv.refl (Fin 3)
  let σ₁ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := Equiv.swap (0 : Fin 3) 1
  let σ₂ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)
  have hσ₀0 : (σ₀ 0).val = 0 := rfl
  have hσ₀1 : (σ₀ 1).val = 1 := rfl
  have hσ₀2 : (σ₀ 2).val = 2 := rfl
  have hσ₁0 : (σ₁ 0).val = 1 := by
    change ((Equiv.swap (0 : Fin 3) 1) 0).val = 1
    rw [Equiv.swap_apply_left]; rfl
  have hσ₁1 : (σ₁ 1).val = 0 := by
    change ((Equiv.swap (0 : Fin 3) 1) 1).val = 0
    rw [Equiv.swap_apply_right]; rfl
  have hσ₁2 : (σ₁ 2).val = 2 := by
    change ((Equiv.swap (0 : Fin 3) 1) 2).val = 2
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; rfl
  have hσ₂0 : (σ₂ 0).val = 2 := by
    change ((Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) 0)).val = 2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]; rfl
  have hσ₂1 : (σ₂ 1).val = 0 := by
    change ((Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) 1)).val = 0
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; rfl
  have hσ₂2 : (σ₂ 2).val = 1 := by
    have h1 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    change ((Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) 2)).val = 1
    rw [h1, Equiv.swap_apply_right]; rfl
  have hltT : ∀ x y : Fin 3, posetT.lt x y → x = 1 ∧ y = 2 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first
      | exact ⟨rfl, rfl⟩
      | (revert hxy; simp only [posetT, FinPoset.ofBoolLt, FinPoset.ofStrictRel, ltBoolT]; decide)
  have h0m : σ₀ ∈ linearExtensions posetT := mem_linearExtensions.mpr fun x y hxy => by
    rcases hltT x y hxy with ⟨rfl, rfl⟩; rw [Fin.lt_def, hσ₀1, hσ₀2]; decide
  have h1m : σ₁ ∈ linearExtensions posetT := mem_linearExtensions.mpr fun x y hxy => by
    rcases hltT x y hxy with ⟨rfl, rfl⟩; rw [Fin.lt_def, hσ₁1, hσ₁2]; decide
  have h2m : σ₂ ∈ linearExtensions posetT := mem_linearExtensions.mpr fun x y hxy => by
    rcases hltT x y hxy with ⟨rfl, rfl⟩; rw [Fin.lt_def, hσ₂1, hσ₂2]; decide
  have hne01 : σ₀ ≠ σ₁ := fun h => by
    have hv := congrArg (fun τ => (τ 0).val) h; rw [hσ₀0, hσ₁0] at hv; exact Nat.zero_ne_one hv
  have hne12 : σ₁ ≠ σ₂ := fun h => by
    have hv := congrArg (fun τ => (τ 0).val) h; rw [hσ₁0, hσ₂0] at hv; omega
  have h_all : linearExtensions posetT = ({σ₀, σ₁, σ₂} : Finset _) := by
    ext σ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hσ
      have h12 : (σ 1).val < (σ 2).val := Fin.lt_def.mp ((mem_linearExtensions.mp hσ) 1 2 (by decide))
      have hne_01 : (σ 0).val ≠ (σ 1).val := fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective (Fin.ext h))
      have hne_02 : (σ 0).val ≠ (σ 2).val := fun h => (by decide : (0 : Fin 3) ≠ 2) (σ.injective (Fin.ext h))
      have h0lt : (σ 0).val < 3 := (σ 0).isLt
      have h1lt : (σ 1).val < 3 := (σ 1).isLt
      have h2lt : (σ 2).val < 3 := (σ 2).isLt
      have hcases : (σ 0).val = 0 ∨ (σ 0).val = 1 ∨ (σ 0).val = 2 := by omega
      rcases hcases with hc0 | hc1 | hc2
      · left; exact Equiv.ext fun i => by
          fin_cases i
          · exact Fin.ext (by change (σ 0).val = (σ₀ 0).val; rw [hσ₀0]; omega)
          · exact Fin.ext (by change (σ 1).val = (σ₀ 1).val; rw [hσ₀1]; omega)
          · exact Fin.ext (by change (σ 2).val = (σ₀ 2).val; rw [hσ₀2]; omega)
      · right; left; exact Equiv.ext fun i => by
          fin_cases i
          · exact Fin.ext (by change (σ 0).val = (σ₁ 0).val; rw [hσ₁0]; omega)
          · exact Fin.ext (by change (σ 1).val = (σ₁ 1).val; rw [hσ₁1]; omega)
          · exact Fin.ext (by change (σ 2).val = (σ₁ 2).val; rw [hσ₁2]; omega)
      · right; right; exact Equiv.ext fun i => by
          fin_cases i
          · exact Fin.ext (by change (σ 0).val = (σ₂ 0).val; rw [hσ₂0]; omega)
          · exact Fin.ext (by change (σ 1).val = (σ₂ 1).val; rw [hσ₂1]; omega)
          · exact Fin.ext (by change (σ 2).val = (σ₂ 2).val; rw [hσ₂2]; omega)
    · rintro (rfl | rfl | rfl)
      · exact h0m
      · exact h1m
      · exact h2m
  have h10 : rankCount posetT 1 0 = 2 := by
    have h0ne : (σ₀ 1).val ≠ 0 := by rw [hσ₀1]; decide
    have hf : ({σ₀, σ₁, σ₂} : Finset _).filter (fun σ => (σ 1).val = 0) = {σ₁, σ₂} := by
      simp only [Finset.filter_insert, Finset.filter_singleton, h0ne, hσ₁1, hσ₂1, ↓reduceIte]
    unfold rankCount; rw [h_all, hf, Finset.card_pair hne12]
  have h11 : rankCount posetT 1 1 = 1 := by
    unfold rankCount; rw [h_all]; simp [Finset.filter_insert, Finset.filter_singleton, hσ₀1, hσ₁1, hσ₂1]
  have h12 : rankCount posetT 1 2 = 0 := by
    unfold rankCount; rw [h_all]; simp [Finset.filter_insert, Finset.filter_singleton, hσ₀1, hσ₁1, hσ₂1]
  have h00 : rankCount posetT 0 0 = 1 := by
    have h1ne : (σ₁ 0).val ≠ 0 := by rw [hσ₁0]; decide
    have h2ne : (σ₂ 0).val ≠ 0 := by rw [hσ₂0]; decide
    have hf : ({σ₀, σ₁, σ₂} : Finset _).filter (fun σ => (σ 0).val = 0) = insert σ₀ ∅ := by
      simp only [Finset.filter_insert, Finset.filter_singleton, hσ₀0, h1ne, h2ne, ↓reduceIte]
    unfold rankCount
    rw [h_all, hf, Finset.card_insert_of_notMem (Finset.notMem_empty σ₀), Finset.card_empty]
  have h01 : rankCount posetT 0 1 = 1 := by
    unfold rankCount; rw [h_all]; simp [Finset.filter_insert, Finset.filter_singleton, hσ₀0, hσ₁0, hσ₂0]
  have h02 : rankCount posetT 0 2 = 1 := by
    unfold rankCount; rw [h_all]; simp [Finset.filter_insert, Finset.filter_singleton, hσ₀0, hσ₁0, hσ₂0]
  have h20 : rankCount posetT 2 0 = 0 := by
    have h0ne : (σ₀ 2).val ≠ 0 := by rw [hσ₀2]; decide
    have h1ne : (σ₁ 2).val ≠ 0 := by rw [hσ₁2]; decide
    have h2ne : (σ₂ 2).val ≠ 0 := by rw [hσ₂2]; decide
    have hf : ({σ₀, σ₁, σ₂} : Finset _).filter (fun σ => (σ 2).val = 0) = ∅ := by
      simp only [Finset.filter_insert, Finset.filter_singleton, h0ne, h1ne, h2ne, ↓reduceIte]
    unfold rankCount; rw [h_all, hf, Finset.card_empty]
  have h21 : rankCount posetT 2 1 = 1 := by
    unfold rankCount; rw [h_all]; simp [Finset.filter_insert, Finset.filter_singleton, hσ₀2, hσ₁2, hσ₂2]
  have h22 : rankCount posetT 2 2 = 2 := by
    unfold rankCount; rw [h_all]; simp [Finset.filter_insert, Finset.filter_singleton, hσ₀2, hσ₁2, hσ₂2, Finset.card_pair hne01]
  have hge3 : ∀ (v : Fin 3) (r : ℕ), 3 ≤ r → rankCount posetT v r = 0 := by
    intro v r hr
    unfold rankCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ heq
    have hlt : (σ v).val < 3 := (σ v).isLt
    omega
  refine ⟨⟨1, fun r => ?_⟩, ⟨0, fun r => ?_⟩, ⟨2, fun r => ?_⟩⟩
  · rcases r with _ | _ | _ | r
    · simp [h10, he]
    · simp [h11, he]
    · simp [h12, he]
    · simp [hge3 1 (r + 3) (by omega)]
  · rcases r with _ | _ | _ | r
    · simp [h00, he]
    · simp [h01, he]
    · simp [h02, he]
    · simp [hge3 0 (r + 3) (by omega)]
  · rcases r with _ | _ | _ | r
    · simp [h20, he]
    · simp [h21, he]
    · simp [h22, he]
    · simp [hge3 2 (r + 3) (by omega)]

/-- Every `P : SPPoset` in $\mathcal{T} \cup \{\text{chains}\}$ admits a `{1, T}`-block list
realizing its exact element rank distributions. -/
theorem exists_blockList_of_isInTFamilyOrChain {P : SPPoset} (h : P.IsInTFamilyOrChain) :
    ∃ bs : List Bool, tBlockSize bs = P.size ∧ HasBlockChain P.toFinPoset 0 bs := by
  induction h with
  | atom =>
    refine ⟨[false], rfl, ⟨⟨⟨0, by decide⟩, fun r => ?_⟩, trivial⟩⟩
    by_cases hr : r = 0
    · subst hr
      have hs := sum_rankCount SPPoset.atom.toFinPoset ⟨0, by decide⟩
      have hc : Fintype.card SPPoset.atom.Carrier = 1 := SPPoset.atom.card_carrier
      rw [hc, Finset.sum_range_one] at hs
      simpa using hs
    · simp only [if_neg hr]
      unfold rankCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ heq
      have hlt : (σ ⟨0, by decide⟩).val < 1 := by
        have := (σ ⟨0, by decide⟩).isLt
        have hc : Fintype.card SPPoset.atom.Carrier = 1 := SPPoset.atom.card_carrier
        omega
      omega
  | tBlock hT =>
    rename_i Q
    cases Q with
    | atom => exact False.elim hT
    | ordinalSum _ _ => exact False.elim hT
    | parallelSum A B =>
      rcases hT with ⟨hA1, hB2, hBc⟩ | ⟨hB1, hA2, hAc⟩
      · have hAeq : A = .atom := (A.size_eq_one_iff).mp hA1
        have hBeq : B = .ordinalSum .atom .atom := SPPoset.chain_size_two_eq hBc hB2
        subst hAeq; subst hBeq
        refine ⟨[true], rfl, ?_, trivial⟩
        refine hasTElems_of_lt_iff posetT spT.toFinPoset spTEquivFin3.symm ?_ hasTElems_posetT
        intro i j
        have h := (spT_lt_iff_posetT (spTEquivFin3.symm i) (spTEquivFin3.symm j)).symm
        simpa only [Equiv.apply_symm_apply] using h
      · have hBeq : B = .atom := (B.size_eq_one_iff).mp hB1
        have hAeq : A = .ordinalSum .atom .atom := SPPoset.chain_size_two_eq hAc hA2
        subst hAeq; subst hBeq
        refine ⟨[true], rfl, ?_, trivial⟩
        let e : Fin 3 ≃ (SPPoset.parallelSum (.ordinalSum .atom .atom) .atom).Carrier :=
          spTEquivFin3.symm.trans (Equiv.sumComm _ _)
        refine hasTElems_of_lt_iff posetT (SPPoset.parallelSum (.ordinalSum .atom .atom) .atom).toFinPoset e ?_ hasTElems_posetT
        intro i j
        have h := (spT_lt_iff_posetT (spTEquivFin3.symm i) (spTEquivFin3.symm j)).symm
        simp only [Equiv.apply_symm_apply] at h
        rw [h]
        change spT.toFinPoset.lt (spTEquivFin3.symm i) (spTEquivFin3.symm j) ↔
          ((SPPoset.ordinalSum .atom .atom).toFinPoset.parallelSum SPPoset.atom.toFinPoset).lt
            (Equiv.sumComm _ _ (spTEquivFin3.symm i)) (Equiv.sumComm _ _ (spTEquivFin3.symm j))
        rcases spTEquivFin3.symm i with a | a <;> rcases spTEquivFin3.symm j with b | b <;> rfl
  | ordinalSum h1 h2 ih1 ih2 =>
    rename_i A B
    rcases ih1 with ⟨bs₁, hsz₁, hbc₁⟩
    rcases ih2 with ⟨bs₂, hsz₂, hbc₂⟩
    refine ⟨bs₁ ++ bs₂, ?_, ?_⟩
    · rw [tBlockSize_append, hsz₁, hsz₂]; rfl
    · refine hasBlockChain_append
        (hasBlockChain_ordinalSum_left A.toFinPoset B.toFinPoset hbc₁) ?_
      have hpos : 0 + tBlockSize bs₁ = Fintype.card A.Carrier + 0 := by
        rw [Nat.zero_add, Nat.add_zero, hsz₁, A.card_carrier]
      rw [hpos]
      exact hasBlockChain_ordinalSum_right A.toFinPoset B.toFinPoset hbc₂

end CrossPairShuffle

section PascalTableHelper

/-- Precomputed table `[pascalRow 0, pascalRow 1, ..., pascalRow N]` for fast pure-kernel checks. -/
def pascalTableAux : ℕ → List ℕ → List (List ℕ)
  | 0, row => [row]
  | n + 1, row =>
      let next := List.zipWith (· + ·) (0 :: row) (row ++ [0])
      row :: pascalTableAux n next

def pascalTable (N : ℕ) : List (List ℕ) :=
  pascalTableAux N [1]

private theorem pascalTableAux_getD : ∀ (N k i : ℕ), i ≤ N →
    (pascalTableAux N (pascalRow k)).getD i [] = pascalRow (k + i)
  | 0, k, 0, _ => by simp [pascalTableAux]
  | 0, _, _ + 1, hi => by omega
  | _ + 1, k, 0, _ => by simp [pascalTableAux]
  | N + 1, k, i + 1, hi => by
    simp only [pascalTableAux, List.getD_cons_succ]
    have hstep : List.zipWith (· + ·) (0 :: pascalRow k) (pascalRow k ++ [0]) = pascalRow (k + 1) := rfl
    rw [hstep, pascalTableAux_getD N (k + 1) i (by omega)]
    congr 1; omega

theorem pascalTable_getD_eq_choose {N n k : ℕ} (hn : n ≤ N) :
    ((pascalTable N).getD n []).getD k 0 = n.choose k := by
  have hrow : (pascalTable N).getD n [] = pascalRow n := by
    unfold pascalTable
    have h0 : pascalRow 0 = [1] := rfl
    have h := pascalTableAux_getD N 0 n hn
    rw [h0, Nat.zero_add] at h
    exact h
  rw [hrow, pascalRow_getD_eq_choose]


end PascalTableHelper

end PosetBalance
