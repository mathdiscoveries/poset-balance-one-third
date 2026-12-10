/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.SeriesParallelLargeB
public import PosetBalance.SeriesParallelSmallDP
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Range

import Mathlib.Tactic

/-!
# Complete Series-Parallel $\frac{8}{21}$ Gap Theorem & Unique Accumulation Point $\frac{1}{2}$

Re-exports `SeriesParallelTransport`, `SeriesParallelLargeB`, and `SeriesParallelSmallDP`,
and proves `series_parallel_gap_theorem`, `sp_half_is_accumulation_point`,
`series_parallel_spectrum_below_half_finite`, and `series_parallel_unique_accumulation_point`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u v

/-! ## Section 7: Complete Series-Parallel Gap Theorem & Unique Accumulation Point $\frac{1}{2}$ -/

section MainSeriesParallelTheorems

/-- Parallel sum of two `{1, T}`-family/chain posets that is not itself $T$ has $\delta(A + B) \ge \frac{8}{21}$. -/
private theorem parallelSum_tFamily_gap {A B : SPPoset}
    (hA : A.IsInTFamilyOrChain) (hB : B.IsInTFamilyOrChain)
    (hnotT : ¬ (SPPoset.parallelSum A B).IsT) :
    (8 : ℚ) / 21 ≤ posetBalance (SPPoset.parallelSum A B).toFinPoset := by
  suffices hord : ∀ (X Y : SPPoset), X.IsInTFamilyOrChain → Y.IsInTFamilyOrChain →
      X.size ≤ Y.size → ¬ (SPPoset.parallelSum X Y).IsT →
      (8 : ℚ) / 21 ≤ posetBalance (X.toFinPoset.parallelSum Y.toFinPoset) by
    by_cases hle : A.size ≤ B.size
    · exact hord A B hA hB hle hnotT
    · change (8 : ℚ) / 21 ≤ posetBalance (A.toFinPoset.parallelSum B.toFinPoset)
      rw [posetBalance_parallelSum_comm]
      have hnotT' : ¬ (SPPoset.parallelSum B A).IsT := by
        intro h; exact hnotT (by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl h2)
      exact hord B A hB hA (by omega) hnotT'
  intro X Y hX hY hXY hnotT'
  rcases exists_blockList_of_isInTFamilyOrChain hX with ⟨bs₁, hsz₁, hbc₁⟩
  rcases exists_blockList_of_isInTFamilyOrChain hY with ⟨bs₂, hsz₂, hbc₂⟩
  have hXpos := X.size_pos
  have hYpos := Y.size_pos
  have hcX : Fintype.card X.Carrier = X.size := X.card_carrier
  have hcY : Fintype.card Y.Carrier = Y.size := Y.card_carrier
  by_cases hX1 : X.size = 1
  · have hYne2 : Y.size ≠ 2 := by
      intro hY2
      have hYc : Y.IsChain := by
        -- Any block list of size 2 is `[false, false]`, so `Y` cannot contain any `T` block (size 3).
        clear hbc₁ hbc₂ hnotT' hX1 hXpos hYpos hcX hcY hXY hsz₁
        induction hY with
        | atom => simp [SPPoset.size] at hY2
        | tBlock hT =>
          rename_i Q
          cases Q with
          | atom => exact False.elim hT
          | ordinalSum _ _ => exact False.elim hT
          | parallelSum U W =>
            rcases hT with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> (simp [SPPoset.size] at hY2; omega)
        | ordinalSum h1 h2 ih1 ih2 =>
          rename_i U W
          have := U.size_pos; have := W.size_pos
          simp only [SPPoset.size] at hY2
          have hU1 : U = .atom := U.size_eq_one_iff.mp (by omega)
          have hW1 : W = .atom := W.size_eq_one_iff.mp (by omega)
          subst hU1; subst hW1; exact .ordinalSum .atom .atom
      exact hnotT' (Or.inl ⟨hX1, hY2, hYc⟩)
    exact singleton_parallelSum_gap X.toFinPoset (by omega) Y.toFinPoset hbc₂ (by omega)
      (by omega) (by omega)
  · have hX2 : 2 ≤ Fintype.card X.Carrier := by omega
    by_cases hb20 : max (Fintype.card X.Carrier) 20 ≤ Fintype.card Y.Carrier
    · exact le_of_lt (large_b_parallelSum_gap X.toFinPoset Y.toFinPoset hbc₁ (by omega)
        hbc₂ (by omega) hX2 hb20)
    · exact le_of_lt (small_pair_parallelSum_gap X.toFinPoset Y.toFinPoset hbc₁ (by omega)
        hbc₂ (by omega) hX2 (by omega) (by omega))

/-- **Complete Series-Parallel Gap Theorem**:
For every finite non-chain series-parallel poset $P \in \mathcal{SP}$:
1. $\delta(P) \ge \frac{1}{3}$;
2. $\delta(P) = \frac{1}{3} \iff P \in \mathcal{T}$ (ordinal sums of $\mathbf{1}$ and $T = \mathbf{1} + C_2$);
3. If $P \notin \mathcal{T}$, then $\delta(P) \ge \frac{8}{21}$ (attained at $n = 7$ by `spWitness7`). -/
theorem series_parallel_gap_theorem (P : SPPoset) (hnc : ¬ P.IsChain) :
    (1 : ℚ) / 3 ≤ posetBalance P.toFinPoset ∧
    (posetBalance P.toFinPoset = (1 : ℚ) / 3 ↔ P.IsInTFamily) ∧
    (¬ P.IsInTFamily → (8 : ℚ) / 21 ≤ posetBalance P.toFinPoset) := by
  suffices hmain : ∀ S : SPPoset, ¬ S.IsChain →
      (S.IsInTFamily → posetBalance S.toFinPoset = (1 : ℚ) / 3) ∧
      (¬ S.IsInTFamily → (8 : ℚ) / 21 ≤ posetBalance S.toFinPoset) by
    rcases hmain P hnc with ⟨hT, hnotT⟩
    refine ⟨?_, ⟨?_, hT⟩, hnotT⟩
    · by_cases hf : P.IsInTFamily
      · rw [hT hf]
      · exact le_trans (by norm_num) (hnotT hf)
    · intro heq
      by_contra hnf
      have hge := hnotT hnf
      linarith
  intro S
  induction S with
  | atom => intro h; exact False.elim (h .atom)
  | ordinalSum A B ihA ihB =>
    intro hnc'
    refine ⟨SPPoset.posetBalance_of_isInTFamily, fun hnf => ?_⟩
    change (8 : ℚ) / 21 ≤ posetBalance (A.toFinPoset.ordinalSum B.toFinPoset)
    rw [posetBalance_ordinalSum]
    have hnotBoth : ¬ (A.IsInTFamilyOrChain ∧ B.IsInTFamilyOrChain) :=
      fun ⟨hA, hB⟩ => hnf ⟨.ordinalSum hA hB, hnc'⟩
    by_cases hA : A.IsInTFamilyOrChain
    · have hB : ¬ B.IsInTFamilyOrChain := fun h => hnotBoth ⟨hA, h⟩
      have hBnc : ¬ B.IsChain := fun hc => hB hc.isInTFamilyOrChain
      have hBnf : ¬ B.IsInTFamily := fun hf => hB hf.1
      exact le_trans ((ihB hBnc).2 hBnf) (le_max_right _ _)
    · have hAnc : ¬ A.IsChain := fun hc => hA hc.isInTFamilyOrChain
      have hAnf : ¬ A.IsInTFamily := fun hf => hA hf.1
      exact le_trans ((ihA hAnc).2 hAnf) (le_max_left _ _)
  | parallelSum A B ihA ihB =>
    intro hnc'
    refine ⟨SPPoset.posetBalance_of_isInTFamily, fun hnf => ?_⟩
    by_cases hA : A.IsInTFamilyOrChain
    · by_cases hB : B.IsInTFamilyOrChain
      · have hnotT : ¬ (SPPoset.parallelSum A B).IsT :=
          fun hT => hnf ⟨.tBlock hT, hnc'⟩
        exact parallelSum_tFamily_gap hA hB hnotT
      · have hBnc : ¬ B.IsChain := fun hc => hB hc.isInTFamilyOrChain
        have hBnf : ¬ B.IsInTFamily := fun hf => hB hf.1
        exact le_trans ((ihB hBnc).2 hBnf) (posetBalance_le_parallelSum_right A.toFinPoset B.toFinPoset)
    · have hAnc : ¬ A.IsChain := fun hc => hA hc.isInTFamilyOrChain
      have hAnf : ¬ A.IsInTFamily := fun hf => hA hf.1
      exact le_trans ((ihA hAnc).2 hAnf) (posetBalance_le_parallelSum_left A.toFinPoset B.toFinPoset)

/-- $m + 1$-element inductive SP chain $C_{m + 1}$. -/
def spChainSucc : ℕ → SPPoset
  | 0 => .atom
  | n + 1 => .ordinalSum .atom (spChainSucc n)

theorem spChainSucc_size : ∀ n : ℕ, (spChainSucc n).size = n + 1
  | 0 => rfl
  | n + 1 => by simp [spChainSucc, SPPoset.size, spChainSucc_size n]; omega

theorem spChainSucc_isChain : ∀ n : ℕ, (spChainSucc n).IsChain
  | 0 => .atom
  | n + 1 => .ordinalSum .atom (spChainSucc_isChain n)

private theorem spChainSucc_hasUnitElem : ∀ (n p : ℕ), p ≤ n →
    HasUnitElem (spChainSucc n).toFinPoset p
  | 0, 0, _ => by
    change HasUnitElem SPPoset.atom.toFinPoset 0
    let x0 : SPPoset.atom.Carrier := ⟨0, by decide⟩
    refine ⟨x0, fun r => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hs := sum_rankCount SPPoset.atom.toFinPoset x0
      have hc : Fintype.card SPPoset.atom.Carrier = 1 := SPPoset.atom.card_carrier
      rw [hc, Finset.sum_range_one] at hs; simpa using hs
    · rw [if_neg hr]
      unfold rankCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ heq
      have hlt : (σ x0).val < 1 := by
        have := (σ x0).isLt
        have hc : Fintype.card SPPoset.atom.Carrier = 1 := SPPoset.atom.card_carrier
        omega
      omega
  | n + 1, 0, _ => by
    have hu0 : HasUnitElem SPPoset.atom.toFinPoset 0 := spChainSucc_hasUnitElem 0 0 le_rfl
    rcases hu0 with ⟨v, hv⟩
    change HasUnitElem (SPPoset.atom.toFinPoset.ordinalSum (spChainSucc n).toFinPoset) 0
    refine ⟨Sum.inl v, fun r => ?_⟩
    rw [rankCount_ordinalSum_inl, hv r, extCount_ordinalSum]
    split_ifs <;> ring
  | n + 1, p + 1, hp => by
    rcases spChainSucc_hasUnitElem n p (by omega) with ⟨v, hv⟩
    change HasUnitElem (SPPoset.atom.toFinPoset.ordinalSum (spChainSucc n).toFinPoset) (p + 1)
    refine ⟨Sum.inr v, fun r => ?_⟩
    rw [rankCount_ordinalSum_inr, extCount_ordinalSum]
    have hc1 : Fintype.card SPPoset.atom.Carrier = 1 := SPPoset.atom.card_carrier
    rw [hc1]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [if_neg (by omega), hv (r - 1)]
      by_cases hrp : r = p + 1 <;> simp [hrp, show (r - 1 = p) ↔ (r = p + 1) by omega]

private theorem spChainSucc_avgHeight_le (n : ℕ) (y : (spChainSucc n).Carrier) :
    ∃ j : ℕ, j ≤ n ∧ avgHeight (spChainSucc n).toFinPoset y = (j + 1 : ℚ) := by
  have hext : extCount (spChainSucc n).toFinPoset = 1 := by
    clear y
    induction n with
    | zero => exact SPPoset.extCount_atom
    | succ k ih =>
      change extCount (SPPoset.atom.toFinPoset.ordinalSum (spChainSucc k).toFinPoset) = 1
      rw [extCount_ordinalSum, SPPoset.extCount_atom, ih]
  have hne : (linearExtensions (spChainSucc n).toFinPoset).Nonempty :=
    Finset.card_pos.mp (extCount_pos _)
  rcases hne with ⟨σ₀, hσ₀⟩
  have hsing : linearExtensions (spChainSucc n).toFinPoset = {σ₀} := by
    rcases Finset.card_eq_one.mp hext with ⟨τ, hτ⟩
    have : σ₀ = τ := Finset.mem_singleton.mp (hτ ▸ hσ₀)
    rwa [this]
  refine ⟨(σ₀ y).val, ?_, ?_⟩
  · have hlt := (σ₀ y).isLt
    have hc : Fintype.card (spChainSucc n).Carrier = n + 1 := by
      rw [SPPoset.card_carrier, spChainSucc_size]
    omega
  · unfold avgHeight avgRank0
    rw [hsing, Finset.sum_singleton, hext]
    push_cast; ring

/-- Exact balance of $\mathbf{1} + C_{2k}$ for every $k \ge 1$: $\delta(\mathbf{1} + C_{2k}) = \frac{k}{2k + 1}$. -/
theorem posetBalance_atom_parallel_chain_even (k : ℕ) (hk : 1 ≤ k) :
    posetBalance (SPPoset.parallelSum .atom (spChainSucc (2 * k - 1))).toFinPoset =
      (k : ℚ) / (2 * (k : ℚ) + 1) := by
  let Q := spChainSucc (2 * k - 1)
  have hQc : Fintype.card Q.Carrier = 2 * k := by
    rw [SPPoset.card_carrier, spChainSucc_size]; omega
  have hAc : Fintype.card SPPoset.atom.Carrier = 1 := SPPoset.atom.card_carrier
  have hden_pos : (0 : ℚ) < (2 * (k : ℚ) + 1) := by positivity
  change posetBalance (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) = (k : ℚ) / (2 * (k : ℚ) + 1)
  apply le_antisymm
  · rw [posetBalance_le_iff _ (by positivity)]
    rintro (x₁ | y₁) (x₂ | y₂) hinc
    · exact False.elim (hinc.1 (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) x₁ x₂)))
    · have hprob := pairProb_singleton_parallelSum SPPoset.atom.toFinPoset hAc Q.toFinPoset x₁ y₂
      rcases spChainSucc_avgHeight_le (2 * k - 1) y₂ with ⟨j, hj, havg⟩
      rw [hQc, havg] at hprob
      have hsum : pairProb (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inl x₁) (Sum.inr y₂) +
          pairProb (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inr y₂) (Sum.inl x₁) = 1 := by
        have he_ne : (extCount (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (extCount_ne_zero _)
        have hadd := pairBefore_add_pairBefore_of_ne (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset)
          (Sum.inl_ne_inr (a := x₁) (b := y₂))
        unfold pairProb; rw [← add_div]
        have hnum : (pairBefore (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inl x₁) (Sum.inr y₂) : ℚ) +
            (pairBefore (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inr y₂) (Sum.inl x₁) : ℚ) =
            (extCount (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) : ℚ) := by exact_mod_cast hadd
        rw [hnum, div_self he_ne]
      unfold pairBalance
      by_cases hjk : j + 1 ≤ k
      · refine le_trans (min_le_left _ _) ?_
        rw [hprob]; push_cast
        have hjq : (j : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hjk
        exact div_le_div_of_nonneg_right hjq (le_of_lt hden_pos)
      · refine le_trans (min_le_right _ _) ?_
        have hj2 : k ≤ j := by omega
        have hjq : (k : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj2
        have h1 : pairProb (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inr y₂) (Sum.inl x₁) =
            1 - ((j : ℚ) + 1) / (2 * (k : ℚ) + 1) := by push_cast at hprob; linarith
        rw [h1, sub_le_iff_le_add, ← add_div, le_div_iff₀ hden_pos]
        linarith
    · rw [pairBalance_symm]
      have hprob := pairProb_singleton_parallelSum SPPoset.atom.toFinPoset hAc Q.toFinPoset x₂ y₁
      rcases spChainSucc_avgHeight_le (2 * k - 1) y₁ with ⟨j, hj, havg⟩
      rw [hQc, havg] at hprob
      have hsum : pairProb (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inl x₂) (Sum.inr y₁) +
          pairProb (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inr y₁) (Sum.inl x₂) = 1 := by
        have he_ne : (extCount (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (extCount_ne_zero _)
        have hadd := pairBefore_add_pairBefore_of_ne (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset)
          (Sum.inl_ne_inr (a := x₂) (b := y₁))
        unfold pairProb; rw [← add_div]
        have hnum : (pairBefore (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inl x₂) (Sum.inr y₁) : ℚ) +
            (pairBefore (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inr y₁) (Sum.inl x₂) : ℚ) =
            (extCount (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) : ℚ) := by exact_mod_cast hadd
        rw [hnum, div_self he_ne]
      unfold pairBalance
      by_cases hjk : j + 1 ≤ k
      · refine le_trans (min_le_left _ _) ?_
        rw [hprob]; push_cast
        have hjq : (j : ℚ) + 1 ≤ (k : ℚ) := by exact_mod_cast hjk
        exact div_le_div_of_nonneg_right hjq (le_of_lt hden_pos)
      · refine le_trans (min_le_right _ _) ?_
        have hj2 : k ≤ j := by omega
        have hjq : (k : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj2
        have h1 : pairProb (SPPoset.atom.toFinPoset.parallelSum Q.toFinPoset) (Sum.inr y₁) (Sum.inl x₂) =
            1 - ((j : ℚ) + 1) / (2 * (k : ℚ) + 1) := by push_cast at hprob; linarith
        rw [h1, sub_le_iff_le_add, ← add_div, le_div_iff₀ hden_pos]
        linarith
    · exact False.elim ((Q.isChain_iff_no_incomp.mp (spChainSucc_isChain _)) y₁ y₂
        ⟨fun h => hinc.1 (congrArg Sum.inr h), hinc.2.1, hinc.2.2⟩)
  · rcases avgHeight_of_hasUnitElem (by rw [hQc]; omega) (spChainSucc_hasUnitElem (2 * k - 1) (k - 1) (by omega)) with ⟨y, hy⟩
    let x0 : SPPoset.atom.Carrier := ⟨0, by decide⟩
    have hprob := pairProb_singleton_parallelSum SPPoset.atom.toFinPoset hAc Q.toFinPoset x0 y
    rw [hQc, hy] at hprob
    have hkeq : (((k - 1 : ℕ) : ℚ) + 1) = (k : ℚ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    rw [hkeq] at hprob
    push_cast at hprob
    have hbal := pairBalance_ge_of_pairProb_bounds SPPoset.atom.toFinPoset Q.toFinPoset x0 y
      (c := (k : ℚ) / (2 * (k : ℚ) + 1)) (le_of_eq hprob.symm)
      (by rw [hprob, le_sub_iff_add_le, ← add_div, div_le_iff₀ hden_pos]; linarith)
    exact le_trans hbal (le_posetBalance_of_incomp _ ⟨Sum.inl_ne_inr, id, id⟩)

/-- Unconditional proof that $\frac{1}{2}$ is an accumulation point of $\delta(\mathcal{SP})$ from below. -/
theorem sp_half_is_accumulation_point :
    ∀ ε : ℚ, 0 < ε → ∃ P : SPPoset,
      (1 : ℚ) / 2 - ε < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset < 1 / 2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (4 * ε))
  let k' := max k 1
  have hk'_ge1 : 1 ≤ k' := le_max_right k 1
  have hk'_gt : 1 / (4 * ε) < (k' : ℚ) := lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_left k 1))
  refine ⟨SPPoset.parallelSum .atom (spChainSucc (2 * k' - 1)), ?_, ?_⟩
  · rw [posetBalance_atom_parallel_chain_even k' hk'_ge1]
    have hpos : (0 : ℚ) < 2 * (k' : ℚ) + 1 := by positivity
    have h1 : 1 < (k' : ℚ) * (4 * ε) := (div_lt_iff₀ (by positivity)).mp hk'_gt
    rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [posetBalance_atom_parallel_chain_even k' hk'_ge1]
    have hpos : (0 : ℚ) < 2 * (k' : ℚ) + 1 := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith

/-- External conditional hypothesis of Proposition 11 (Aires 2026 Kahn-Saks + AK25b Theorem 1.7):
for every $\varepsilon > 0$, there exists $L \in \mathbb{N}$ such that every finite poset $P$ on `Fin n`
with $\delta(P) \le \frac{1}{2} - \varepsilon$ has incomparability degree $\pi(P) \le L$. -/
def KahnSaksRangeBound : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ L : ℕ, ∀ (n : ℕ) (P : FinPoset (Fin n)),
    posetBalance P ≤ (1 : ℚ) / 2 - ε → ∀ v : Fin n, incompDeg P v ≤ L

theorem sp_ordinal_indecomposable_range_ge_half (A B : SPPoset) :
    ∃ v : (SPPoset.parallelSum A B).Carrier,
      (SPPoset.parallelSum A B).size ≤ 2 * incompDeg (SPPoset.parallelSum A B).toFinPoset v := by
  have hApos := A.size_pos
  have hBpos := B.size_pos
  have hA_ne : Nonempty A.Carrier := Fintype.card_pos_iff.mp (by rw [A.card_carrier]; exact hApos)
  have hB_ne : Nonempty B.Carrier := Fintype.card_pos_iff.mp (by rw [B.card_carrier]; exact hBpos)
  rcases hA_ne with ⟨a0⟩
  rcases hB_ne with ⟨b0⟩
  have hdegA : B.size ≤ incompDeg (SPPoset.parallelSum A B).toFinPoset (Sum.inl a0) := by
    change B.size ≤ incompDeg (A.toFinPoset.parallelSum B.toFinPoset) (Sum.inl a0)
    rw [← B.card_carrier]
    have hsub : (Finset.univ : Finset B.Carrier).image Sum.inr ⊆
        incompNbhd (A.toFinPoset.parallelSum B.toFinPoset) (Sum.inl a0) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inl_ne_inr, id, id⟩⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ] at hle
  have hdegB : A.size ≤ incompDeg (SPPoset.parallelSum A B).toFinPoset (Sum.inr b0) := by
    change A.size ≤ incompDeg (A.toFinPoset.parallelSum B.toFinPoset) (Sum.inr b0)
    rw [← A.card_carrier]
    have hsub : (Finset.univ : Finset A.Carrier).image Sum.inl ⊆
        incompNbhd (A.toFinPoset.parallelSum B.toFinPoset) (Sum.inr b0) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Sum.inr_ne_inl, id, id⟩⟩
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ] at hle
  by_cases hle : A.size ≤ B.size
  · refine ⟨Sum.inl a0, ?_⟩; simp only [SPPoset.size]; omega
  · refine ⟨Sum.inr b0, ?_⟩; simp only [SPPoset.size]; omega

theorem sp_balance_eq_parallelSum_witness (P : SPPoset) (hpos : 0 < posetBalance P.toFinPoset) :
    ∃ A B : SPPoset, posetBalance (SPPoset.parallelSum A B).toFinPoset = posetBalance P.toFinPoset := by
  induction P with
  | atom =>
    have h0 := SPPoset.posetBalance_eq_zero_of_isChain .atom
    linarith
  | parallelSum A B _ _ => exact ⟨A, B, rfl⟩
  | ordinalSum A B ihA ihB =>
    change 0 < posetBalance (A.toFinPoset.ordinalSum B.toFinPoset) at hpos
    change ∃ A₁ B₁, posetBalance (SPPoset.parallelSum A₁ B₁).toFinPoset =
      posetBalance (A.toFinPoset.ordinalSum B.toFinPoset)
    rw [posetBalance_ordinalSum] at hpos ⊢
    rcases le_total (posetBalance A.toFinPoset) (posetBalance B.toFinPoset) with hle | hle
    · rw [max_eq_right hle] at hpos ⊢
      exact ihB hpos
    · rw [max_eq_left hle] at hpos ⊢
      exact ihA hpos

/-- **Proposition 11 (Finiteness of $\delta(\mathcal{SP}) \cap (0, \frac{1}{2} - \varepsilon]$ under Kahn-Saks)**:
Assuming `KahnSaksRangeBound`, for every $\varepsilon > 0$ the set
$\{q \in \mathbb{Q} : \exists P \in \mathcal{SP},\; 0 < \delta(P) \le \frac{1}{2} - \varepsilon \land q = \delta(P)\}$ is finite. -/
theorem series_parallel_spectrum_below_half_finite (hKS : KahnSaksRangeBound)
    (ε : ℚ) (hε : 0 < ε) :
    Set.Finite {q : ℚ | ∃ P : SPPoset,
      0 < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset ≤ (1 : ℚ) / 2 - ε ∧
      posetBalance P.toFinPoset = q} := by
  rcases hKS ε hε with ⟨L, hL⟩
  let f : (Σ n : Fin (2 * L + 1), (Fin n.val → Fin n.val → Bool)) → ℚ := fun p =>
    if h : isStrictPosetBool p.2 = true then posetBalance (FinPoset.ofBoolLt p.2 h) else 0
  have hfin : (Set.range f).Finite := Set.finite_range f
  refine hfin.subset ?_
  rintro q ⟨P, hpos, hle, rfl⟩
  rcases sp_balance_eq_parallelSum_witness P hpos with ⟨A, B, hAB⟩
  let Q := SPPoset.parallelSum A B
  have hQle : posetBalance Q.toFinPoset ≤ (1 : ℚ) / 2 - ε := by rw [hAB]; exact hle
  rcases sp_ordinal_indecomposable_range_ge_half A B with ⟨v, hv⟩
  let e : Q.Carrier ≃ Fin Q.size := (Fintype.equivFin Q.Carrier).trans (finCongr Q.card_carrier)
  let Q' : FinPoset (Fin Q.size) := Q.toFinPoset.equivCongr e
  have hQ'_bal : posetBalance Q' = posetBalance Q.toFinPoset := posetBalance_equivCongr e Q.toFinPoset
  have hQ'_deg : incompDeg Q.toFinPoset v = incompDeg Q' (e v) :=
    incompDeg_eq_of_lt_iff Q.toFinPoset Q' e (fun a b => by simp [Q', FinPoset.equivCongr_lt]) v
  have hdeg_le : incompDeg Q' (e v) ≤ L := hL Q.size Q' (by rw [hQ'_bal]; exact hQle) (e v)
  have hv' : Q.size ≤ 2 * incompDeg Q.toFinPoset v := hv
  have hsz_le : Q.size < 2 * L + 1 := by omega
  let ltB : Fin Q.size → Fin Q.size → Bool := fun i j => decide (Q'.lt i j)
  have hstrict : isStrictPosetBool ltB = true := by
    unfold isStrictPosetBool
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simp only [ltB, Bool.not_eq_true', decide_eq_false_iff_not]; exact Q'.lt_irrefl i
    · rw [List.all_eq_true]
      intro j _
      dsimp only [ltB]
      rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      by_cases hij : Q'.lt i j
      · right
        rw [List.all_eq_true]
        intro k _
        rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
        by_cases hjk : Q'.lt j k
        · exact Or.inr (Q'.lt_trans hij hjk)
        · exact Or.inl hjk
      · exact Or.inl hij
  refine ⟨⟨⟨Q.size, hsz_le⟩, ltB⟩, ?_⟩
  change (if h : isStrictPosetBool ltB = true then posetBalance (FinPoset.ofBoolLt ltB h) else 0) =
    posetBalance P.toFinPoset
  simp only [hstrict, ↓reduceDIte]
  rw [← hAB, ← hQ'_bal]
  refine posetBalance_eq_of_lt_iff_same (FinPoset.ofBoolLt ltB hstrict) Q' ?_
  intro i j
  simp [FinPoset.ofBoolLt_lt, ltB]

/-- **Proposition 11 (Unique Series-Parallel Accumulation Point $\frac{1}{2}$)**:
1. Unconditionally, $\frac{1}{2}$ is an accumulation point of $\delta(\mathcal{SP})$ from below.
2. Assuming `KahnSaksRangeBound`, for every $\varepsilon > 0$ the spectrum
   $\delta(\mathcal{SP}) \cap (0, \frac{1}{2} - \varepsilon]$ is finite, so every value
   strictly below $\frac{1}{2}$ is isolated and $\frac{1}{2}$ is the unique accumulation point. -/
theorem series_parallel_unique_accumulation_point (hKS : KahnSaksRangeBound) :
    (∀ ε : ℚ, 0 < ε → ∃ P : SPPoset,
      (1 : ℚ) / 2 - ε < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset < 1 / 2) ∧
    (∀ ε : ℚ, 0 < ε →
      Set.Finite {q : ℚ | ∃ P : SPPoset,
        0 < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset ≤ (1 : ℚ) / 2 - ε ∧
        posetBalance P.toFinPoset = q}) :=
  ⟨sp_half_is_accumulation_point, series_parallel_spectrum_below_half_finite hKS⟩

end MainSeriesParallelTheorems

/-! ## Section 8: Order-Isomorphism Classification of Unlabeled `{1, T}` Ordinal Sums (Theorem 10) -/

section TFamilyIsoClassification

/-- Order isomorphism between two finite posets `P : FinPoset V₁` and `Q : FinPoset V₂`:
a bijection `toEquiv : V₁ ≃ V₂` preserving and reflecting `≤` (equivalently `<`). -/
structure FinPoset.Iso {V₁ : Type u} {V₂ : Type v} (P : FinPoset V₁) (Q : FinPoset V₂) where
  toEquiv : V₁ ≃ V₂
  map_le_iff' : ∀ x y : V₁, P.le x y ↔ Q.le (toEquiv x) (toEquiv y)

def FinPoset.Iso.refl {V₁ : Type u} (P : FinPoset V₁) : FinPoset.Iso P P where
  toEquiv := Equiv.refl V₁
  map_le_iff' := fun _ _ => Iff.rfl

def FinPoset.Iso.symm {V₁ : Type u} {V₂ : Type v} {P : FinPoset V₁} {Q : FinPoset V₂}
    (e : FinPoset.Iso P Q) : FinPoset.Iso Q P where
  toEquiv := e.toEquiv.symm
  map_le_iff' := fun x y =>
    let hEq : Q.le (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) = Q.le x y :=
      congr (congrArg Q.le (e.toEquiv.apply_symm_apply x)) (e.toEquiv.apply_symm_apply y)
    ⟨fun h => (e.map_le_iff' (e.toEquiv.symm x) (e.toEquiv.symm y)).mpr (Eq.mpr hEq h),
     fun h => Eq.mp hEq ((e.map_le_iff' (e.toEquiv.symm x) (e.toEquiv.symm y)).mp h)⟩

def FinPoset.Iso.trans {V₁ : Type u} {V₂ : Type v} {V₃ : Type*}
    {P : FinPoset V₁} {Q : FinPoset V₂} {R : FinPoset V₃}
    (e₁ : FinPoset.Iso P Q) (e₂ : FinPoset.Iso Q R) : FinPoset.Iso P R where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_le_iff' := fun x y => (e₁.map_le_iff' x y).trans (e₂.map_le_iff' _ _)

theorem FinPoset.Iso.map_lt_iff {V₁ : Type u} {V₂ : Type v} {P : FinPoset V₁} {Q : FinPoset V₂}
    (e : FinPoset.Iso P Q) (x y : V₁) :
    P.lt x y ↔ Q.lt (e.toEquiv x) (e.toEquiv y) := by
  rw [P.lt_iff_le_not_ge, Q.lt_iff_le_not_ge, e.map_le_iff' x y, e.map_le_iff' y x]

def FinPoset.Iso.ofLtIff {V₁ : Type u} {V₂ : Type v} (P : FinPoset V₁) (Q : FinPoset V₂)
    (e : V₁ ≃ V₂) (he : ∀ x y : V₁, P.lt x y ↔ Q.lt (e x) (e y)) : FinPoset.Iso P Q where
  toEquiv := e
  map_le_iff' := fun x y => by
    rw [P.le_iff_eq_or_lt, Q.le_iff_eq_or_lt]
    exact or_congr e.injective.eq_iff.symm (he x y)

def FinPoset.Iso.ordinalSumCongr {V₁ V₂ W₁ W₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {P₁ : FinPoset V₁} {Q₁ : FinPoset W₁} {P₂ : FinPoset V₂} {Q₂ : FinPoset W₂}
    (e₁ : FinPoset.Iso P₁ Q₁) (e₂ : FinPoset.Iso P₂ Q₂) :
    FinPoset.Iso (P₁.ordinalSum P₂) (Q₁.ordinalSum Q₂) :=
  FinPoset.Iso.ofLtIff (P₁.ordinalSum P₂) (Q₁.ordinalSum Q₂)
    (Equiv.sumCongr e₁.toEquiv e₂.toEquiv)
    (fun x y => by
      rcases x with a | a <;> rcases y with b | b
      · exact e₁.map_lt_iff a b
      · exact Iff.rfl
      · exact Iff.rfl
      · exact e₂.map_lt_iff a b)

def FinPoset.Iso.ordinalSumAssoc {V₁ V₂ V₃ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    (P : FinPoset V₁) (Q : FinPoset V₂) (R : FinPoset V₃) :
    FinPoset.Iso ((P.ordinalSum Q).ordinalSum R) (P.ordinalSum (Q.ordinalSum R)) :=
  FinPoset.Iso.ofLtIff ((P.ordinalSum Q).ordinalSum R) (P.ordinalSum (Q.ordinalSum R))
    { toFun := fun x =>
        match x with
        | Sum.inl (Sum.inl a) => Sum.inl a
        | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
        | Sum.inr c => Sum.inr (Sum.inr c)
      invFun := fun y =>
        match y with
        | Sum.inl a => Sum.inl (Sum.inl a)
        | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
        | Sum.inr (Sum.inr c) => Sum.inr c
      left_inv := fun x => by rcases x with ((a | b) | c) <;> rfl
      right_inv := fun y => by rcases y with (a | (b | c)) <;> rfl }
    (fun x y => by
      rcases x with ((a | a) | a) <;> rcases y with ((b | b) | b) <;> exact Iff.rfl)

/-- Single `{1, T}` building block as an `SPPoset`: `false ↦ atom` ($\mathbf{1}$),
`true ↦ spT` ($T = \mathbf{1} + C_2$). -/
def spBlock (b : Bool) : SPPoset :=
  if b then spT else .atom

/-- Canonical right-nested `SPPoset` ordinal sum for a nonempty `{1, T}`-block word `b :: tl`. -/
def spOfNonemptyBlocks : Bool → List Bool → SPPoset
  | b, [] => spBlock b
  | b, b' :: tl => .ordinalSum (spBlock b) (spOfNonemptyBlocks b' tl)

theorem spOfNonemptyBlocks_size (b : Bool) (tl : List Bool) :
    (spOfNonemptyBlocks b tl).size = tBlockSize (b :: tl) := by
  induction tl generalizing b with
  | nil => cases b <;> rfl
  | cons b' tl' ih =>
    cases b <;> simp [spOfNonemptyBlocks, spBlock, SPPoset.size, spT, tBlockSize, ih b']

theorem spOfNonemptyBlocks_isInTFamilyOrChain (b : Bool) (tl : List Bool) :
    (spOfNonemptyBlocks b tl).IsInTFamilyOrChain := by
  have hblk : ∀ c : Bool, (spBlock c).IsInTFamilyOrChain := fun c => by
    cases c
    · exact .atom
    · exact .tBlock (Or.inl ⟨rfl, rfl, .ordinalSum .atom .atom⟩)
  induction tl generalizing b with
  | nil => exact hblk b
  | cons b' tl' ih => exact .ordinalSum (hblk b) (ih b')

theorem spOfNonemptyBlocks_isChain_iff (b : Bool) (tl : List Bool) :
    (spOfNonemptyBlocks b tl).IsChain ↔ (b :: tl).any id = false := by
  induction tl generalizing b with
  | nil =>
    cases b
    · exact ⟨fun _ => rfl, fun _ => .atom⟩
    · constructor
      · intro h; cases h
      · intro h; cases h
  | cons b' tl' ih =>
    cases b
    · rw [List.any_cons]
      simp only [spOfNonemptyBlocks, spBlock, id_eq, Bool.false_or]
      change (SPPoset.ordinalSum .atom (spOfNonemptyBlocks b' tl')).IsChain ↔
        (b' :: tl').any id = false
      constructor
      · intro h
        cases h with
        | ordinalSum _ hQ => exact (ih b').mp hQ
      · intro h
        exact .ordinalSum .atom ((ih b').mpr h)
    · rw [List.any_cons]
      simp only [spOfNonemptyBlocks, spBlock, id_eq, Bool.true_or]
      change (SPPoset.ordinalSum spT (spOfNonemptyBlocks b' tl')).IsChain ↔ true = false
      constructor
      · intro h
        cases h with
        | ordinalSum hT _ => cases hT
      · intro h; cases h

theorem spOfNonemptyBlocks_isInTFamily_iff (b : Bool) (tl : List Bool) :
    (spOfNonemptyBlocks b tl).IsInTFamily ↔ (b :: tl).any id = true := by
  unfold SPPoset.IsInTFamily
  rw [spOfNonemptyBlocks_isChain_iff]
  constructor
  · rintro ⟨_, hnf⟩
    cases h : (b :: tl).any id
    · exact False.elim (hnf h)
    · rfl
  · intro ht
    exact ⟨spOfNonemptyBlocks_isInTFamilyOrChain b tl, fun hf => by rw [ht] at hf; cases hf⟩

private def spOfNonemptyBlocksAppendIso (b₁ : Bool) (tl₁ : List Bool)
    (b₂ : Bool) (tl₂ : List Bool) :
    FinPoset.Iso
      ((spOfNonemptyBlocks b₁ tl₁).toFinPoset.ordinalSum (spOfNonemptyBlocks b₂ tl₂).toFinPoset)
      (spOfNonemptyBlocks b₁ (tl₁ ++ b₂ :: tl₂)).toFinPoset := by
  induction tl₁ generalizing b₁ with
  | nil => exact FinPoset.Iso.refl _
  | cons b₁' tl₁' ih =>
    exact (FinPoset.Iso.ordinalSumAssoc (spBlock b₁).toFinPoset
      (spOfNonemptyBlocks b₁' tl₁').toFinPoset (spOfNonemptyBlocks b₂ tl₂).toFinPoset).trans
      (FinPoset.Iso.ordinalSumCongr (FinPoset.Iso.refl (spBlock b₁).toFinPoset) (ih b₁'))

/-- Elements strictly above every minimal element of `P` (the complement of the first
incomparability component in any `{1, T}` ordinal sum). -/
private def aboveAllMin {V : Type u} (P : FinPoset V) (v : V) : Prop :=
  ∀ m : V, (∀ u : V, ¬ P.lt u m) → P.lt m v

private theorem iso_preserves_minimal {V₁ V₂ : Type*} {P : FinPoset V₁} {Q : FinPoset V₂}
    (e : FinPoset.Iso P Q) (m : V₁) :
    (∀ u : V₁, ¬ P.lt u m) ↔ (∀ u' : V₂, ¬ Q.lt u' (e.toEquiv m)) := by
  constructor
  · intro hm u' hlt
    have h1 : Q.lt (e.toEquiv (e.toEquiv.symm u')) (e.toEquiv m) := by simpa using hlt
    exact hm (e.toEquiv.symm u') ((e.map_lt_iff _ m).mpr h1)
  · intro hm u hlt
    exact hm (e.toEquiv u) ((e.map_lt_iff u m).mp hlt)

private theorem iso_preserves_aboveAllMin {V₁ V₂ : Type*} {P : FinPoset V₁} {Q : FinPoset V₂}
    (e : FinPoset.Iso P Q) (v : V₁) :
    aboveAllMin P v ↔ aboveAllMin Q (e.toEquiv v) := by
  constructor
  · intro hv m' hm'
    have hm : ∀ u : V₁, ¬ P.lt u (e.toEquiv.symm m') :=
      (iso_preserves_minimal e (e.toEquiv.symm m')).mpr (by simpa using hm')
    have hlt := (e.map_lt_iff (e.toEquiv.symm m') v).mp (hv (e.toEquiv.symm m') hm)
    simpa using hlt
  · intro hv m hm
    exact (e.map_lt_iff m v).mpr (hv (e.toEquiv m) ((iso_preserves_minimal e m).mp hm))

private def isoSubposetAboveAllMin {V₁ V₂ : Type*} {P : FinPoset V₁} {Q : FinPoset V₂}
    (e : FinPoset.Iso P Q) :
    FinPoset.Iso (P.subposet (aboveAllMin P)) (Q.subposet (aboveAllMin Q)) :=
  FinPoset.Iso.ofLtIff (P.subposet (aboveAllMin P)) (Q.subposet (aboveAllMin Q))
    { toFun := fun x => ⟨e.toEquiv x.val, (iso_preserves_aboveAllMin e x.val).mp x.property⟩
      invFun := fun y => ⟨e.toEquiv.symm y.val, (iso_preserves_aboveAllMin e.symm y.val).mp y.property⟩
      left_inv := fun x => Subtype.ext (e.toEquiv.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.toEquiv.apply_symm_apply y.val) }
    (fun x y => e.map_lt_iff x.val y.val)

private theorem fin1_eq_zero (u : Fin 1) : u = (0 : Fin 1) :=
  Fin.ext (by omega)

private theorem spOfNonemptyBlocks_false_unique_min (tl : List Bool) :
    ∃ m : (spOfNonemptyBlocks false tl).Carrier,
      ∀ m' : (spOfNonemptyBlocks false tl).Carrier,
        (∀ u, ¬ (spOfNonemptyBlocks false tl).toFinPoset.lt u m') → m' = m := by
  cases tl with
  | nil =>
    refine ⟨(0 : Fin 1), fun m' _ => fin1_eq_zero m'⟩
  | cons b' tl' =>
    refine ⟨Sum.inl (0 : Fin 1), fun m' hm' => ?_⟩
    rcases m' with x | y
    · exact congrArg Sum.inl (fin1_eq_zero x)
    · exact False.elim (hm' (Sum.inl (0 : Fin 1)) trivial)

private theorem spT_min_left :
    ∀ u : spT.Carrier, ¬ spT.toFinPoset.lt u (Sum.inl (0 : Fin 1)) := by
  rintro (u | u) h
  · have hu : u = (0 : Fin 1) := fin1_eq_zero u
    rw [hu] at h
    exact FinPoset.singleton.lt_irrefl (0 : Fin 1) h
  · exact False.elim h

private theorem spT_min_right :
    ∀ u : spT.Carrier, ¬ spT.toFinPoset.lt u (Sum.inr (Sum.inl (0 : Fin 1))) := by
  rintro (u | (u | u)) h
  · exact False.elim h
  · have hu : u = (0 : Fin 1) := fin1_eq_zero u
    rw [hu] at h
    exact FinPoset.singleton.lt_irrefl (0 : Fin 1) h
  · exact False.elim h

private theorem spT_two_min :
    ∃ m₁ m₂ : spT.Carrier, m₁ ≠ m₂ ∧
      (∀ u : spT.Carrier, ¬ spT.toFinPoset.lt u m₁) ∧
      (∀ u : spT.Carrier, ¬ spT.toFinPoset.lt u m₂) :=
  ⟨Sum.inl (0 : Fin 1), Sum.inr (Sum.inl (0 : Fin 1)), Sum.inl_ne_inr,
    spT_min_left, spT_min_right⟩

private theorem spOfNonemptyBlocks_true_two_min (tl : List Bool) :
    ∃ m₁ m₂ : (spOfNonemptyBlocks true tl).Carrier, m₁ ≠ m₂ ∧
      (∀ u, ¬ (spOfNonemptyBlocks true tl).toFinPoset.lt u m₁) ∧
      (∀ u, ¬ (spOfNonemptyBlocks true tl).toFinPoset.lt u m₂) := by
  rcases spT_two_min with ⟨m₁, m₂, hne, hm₁, hm₂⟩
  cases tl with
  | nil => exact ⟨m₁, m₂, hne, hm₁, hm₂⟩
  | cons b' tl' =>
    refine ⟨Sum.inl m₁, Sum.inl m₂, fun h => hne (Sum.inl.inj h), ?_, ?_⟩
    · rintro (u | u) h
      · exact hm₁ u h
      · exact False.elim h
    · rintro (u | u) h
      · exact hm₂ u h
      · exact False.elim h

private theorem not_aboveAllMin_spBlock (b : Bool) (x : (spBlock b).Carrier) :
    ¬ aboveAllMin (spBlock b).toFinPoset x := by
  intro hx
  cases b
  · have hx0 := fin1_eq_zero x
    have hlt := hx x (fun u hu => by
      have hu0 := fin1_eq_zero u
      change FinPoset.singleton.lt u x at hu
      rw [hu0, hx0] at hu
      exact FinPoset.singleton.lt_irrefl (0 : Fin 1) hu)
    exact FinPoset.singleton.lt_irrefl x hlt
  · rcases x with u | (u | u)
    · have h1 := hx (Sum.inl (0 : Fin 1)) spT_min_left
      have hu : u = (0 : Fin 1) := fin1_eq_zero u
      change FinPoset.singleton.lt (0 : Fin 1) u at h1
      rw [hu] at h1
      exact FinPoset.singleton.lt_irrefl (0 : Fin 1) h1
    · have h2 := hx (Sum.inr (Sum.inl (0 : Fin 1))) spT_min_right
      have hu : u = (0 : Fin 1) := fin1_eq_zero u
      change FinPoset.singleton.lt (0 : Fin 1) u at h2
      rw [hu] at h2
      exact FinPoset.singleton.lt_irrefl (0 : Fin 1) h2
    · exact False.elim (hx (Sum.inl (0 : Fin 1)) spT_min_left)

private theorem spPoset_carrier_nonempty (S : SPPoset) : Nonempty S.Carrier :=
  Fintype.card_pos_iff.mp (by rw [S.card_carrier]; exact S.size_pos)

private theorem spOfNonemptyBlocks_cons_aboveAllMin_iff (b b' : Bool) (tl : List Bool)
    (v : (spOfNonemptyBlocks b (b' :: tl)).Carrier) :
    aboveAllMin (spOfNonemptyBlocks b (b' :: tl)).toFinPoset v ↔ ∃ y, v = Sum.inr y := by
  constructor
  · intro hv
    rcases v with x | y
    · exfalso
      apply not_aboveAllMin_spBlock b x
      intro m hm
      have hmP : ∀ u : (spOfNonemptyBlocks b (b' :: tl)).Carrier,
          ¬ (spOfNonemptyBlocks b (b' :: tl)).toFinPoset.lt u (Sum.inl m) := by
        rintro (a | a) h
        · exact hm a h
        · exact False.elim h
      exact hv (Sum.inl m) hmP
    · exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩ m hm
    rcases m with x | z
    · exact trivial
    · rcases spPoset_carrier_nonempty (spBlock b) with ⟨a₀⟩
      exact False.elim (hm (Sum.inl a₀) trivial)

private def spOfNonemptyBlocksConsSubposetIso (b b' : Bool) (tl : List Bool) :
    FinPoset.Iso
      ((spOfNonemptyBlocks b (b' :: tl)).toFinPoset.subposet
        (aboveAllMin (spOfNonemptyBlocks b (b' :: tl)).toFinPoset))
      (spOfNonemptyBlocks b' tl).toFinPoset :=
  FinPoset.Iso.ofLtIff _ _
    { toFun := fun x =>
        match x with
        | ⟨Sum.inr y, _⟩ => y
        | ⟨Sum.inl a, ha⟩ =>
            False.elim (by
              rcases (spOfNonemptyBlocks_cons_aboveAllMin_iff b b' tl (Sum.inl a)).mp ha with ⟨_, h⟩
              cases h)
      invFun := fun y =>
        ⟨Sum.inr y, (spOfNonemptyBlocks_cons_aboveAllMin_iff b b' tl (Sum.inr y)).mpr ⟨y, rfl⟩⟩
      left_inv := fun x => by
        rcases x with ⟨a | y, hx⟩
        · rcases (spOfNonemptyBlocks_cons_aboveAllMin_iff b b' tl (Sum.inl a)).mp hx with ⟨_, h⟩
          cases h
        · rfl
      right_inv := fun _ => rfl }
    (fun x y => by
      rcases x with ⟨a | x', hx⟩
      · rcases (spOfNonemptyBlocks_cons_aboveAllMin_iff b b' tl (Sum.inl a)).mp hx with ⟨_, h⟩
        cases h
      · rcases y with ⟨c | y', hy⟩
        · rcases (spOfNonemptyBlocks_cons_aboveAllMin_iff b b' tl (Sum.inl c)).mp hy with ⟨_, h⟩
          cases h
        · exact Iff.rfl)

/-- **Theorem 10 (Order-Isomorphism Classification of `{1, T}` Ordinal Sums)**:
Two canonical `{1, T}` ordinal sums `spOfNonemptyBlocks b₁ tl₁` and
`spOfNonemptyBlocks b₂ tl₂` are order-isomorphic if and only if their `List Bool` codes
are identical. -/
theorem spOfNonemptyBlocks_iso_iff (b₁ b₂ : Bool) (tl₁ tl₂ : List Bool) :
    Nonempty (FinPoset.Iso (spOfNonemptyBlocks b₁ tl₁).toFinPoset
      (spOfNonemptyBlocks b₂ tl₂).toFinPoset) ↔
    b₁ :: tl₁ = b₂ :: tl₂ := by
  constructor
  · induction tl₁ generalizing b₁ b₂ tl₂ with
    | nil =>
      rintro ⟨e⟩
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · rcases spOfNonemptyBlocks_false_unique_min [] with ⟨m0, hm0⟩
          rcases spOfNonemptyBlocks_true_two_min tl₂ with ⟨m₁, m₂, hne, hm₁, hm₂⟩
          have h1 := hm0 (e.toEquiv.symm m₁) ((iso_preserves_minimal e.symm m₁).mp hm₁)
          have h2 := hm0 (e.toEquiv.symm m₂) ((iso_preserves_minimal e.symm m₂).mp hm₂)
          exact False.elim (hne (e.toEquiv.symm.injective (h1.trans h2.symm)))
        · rcases spOfNonemptyBlocks_true_two_min [] with ⟨m₁, m₂, hne, hm₁, hm₂⟩
          rcases spOfNonemptyBlocks_false_unique_min tl₂ with ⟨m0, hm0⟩
          have h1 := hm0 (e.toEquiv m₁) ((iso_preserves_minimal e m₁).mp hm₁)
          have h2 := hm0 (e.toEquiv m₂) ((iso_preserves_minimal e m₂).mp hm₂)
          exact False.elim (hne (e.toEquiv.injective (h1.trans h2.symm)))
        · rfl
      subst hb
      cases tl₂ with
      | nil => rfl
      | cons b₂' tl₂' =>
        rcases spPoset_carrier_nonempty (spOfNonemptyBlocks b₂' tl₂') with ⟨y⟩
        have hy : aboveAllMin (spOfNonemptyBlocks b₁ (b₂' :: tl₂')).toFinPoset (Sum.inr y) :=
          (spOfNonemptyBlocks_cons_aboveAllMin_iff b₁ b₂' tl₂' (Sum.inr y)).mpr ⟨y, rfl⟩
        have hx := (iso_preserves_aboveAllMin e.symm (Sum.inr y)).mp hy
        exact False.elim (not_aboveAllMin_spBlock b₁ (e.toEquiv.symm (Sum.inr y)) hx)
    | cons b₁' tl₁' ih =>
      rintro ⟨e⟩
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · rcases spOfNonemptyBlocks_false_unique_min (b₁' :: tl₁') with ⟨m0, hm0⟩
          rcases spOfNonemptyBlocks_true_two_min tl₂ with ⟨m₁, m₂, hne, hm₁, hm₂⟩
          have h1 := hm0 (e.toEquiv.symm m₁) ((iso_preserves_minimal e.symm m₁).mp hm₁)
          have h2 := hm0 (e.toEquiv.symm m₂) ((iso_preserves_minimal e.symm m₂).mp hm₂)
          exact False.elim (hne (e.toEquiv.symm.injective (h1.trans h2.symm)))
        · rcases spOfNonemptyBlocks_true_two_min (b₁' :: tl₁') with ⟨m₁, m₂, hne, hm₁, hm₂⟩
          rcases spOfNonemptyBlocks_false_unique_min tl₂ with ⟨m0, hm0⟩
          have h1 := hm0 (e.toEquiv m₁) ((iso_preserves_minimal e m₁).mp hm₁)
          have h2 := hm0 (e.toEquiv m₂) ((iso_preserves_minimal e m₂).mp hm₂)
          exact False.elim (hne (e.toEquiv.injective (h1.trans h2.symm)))
        · rfl
      subst hb
      cases tl₂ with
      | nil =>
        rcases spPoset_carrier_nonempty (spOfNonemptyBlocks b₁' tl₁') with ⟨y⟩
        have hy : aboveAllMin (spOfNonemptyBlocks b₁ (b₁' :: tl₁')).toFinPoset (Sum.inr y) :=
          (spOfNonemptyBlocks_cons_aboveAllMin_iff b₁ b₁' tl₁' (Sum.inr y)).mpr ⟨y, rfl⟩
        have hx := (iso_preserves_aboveAllMin e (Sum.inr y)).mp hy
        exact False.elim (not_aboveAllMin_spBlock b₁ (e.toEquiv (Sum.inr y)) hx)
      | cons b₂' tl₂' =>
        let eSub : FinPoset.Iso (spOfNonemptyBlocks b₁' tl₁').toFinPoset
            (spOfNonemptyBlocks b₂' tl₂').toFinPoset :=
          (spOfNonemptyBlocksConsSubposetIso b₁ b₁' tl₁').symm.trans
            ((isoSubposetAboveAllMin e).trans (spOfNonemptyBlocksConsSubposetIso b₁ b₂' tl₂'))
        have htl := ih b₁' b₂' tl₂' ⟨eSub⟩
        exact congrArg (b₁ :: ·) htl
  · intro heq
    have hb : b₁ = b₂ := (List.cons.inj heq).1
    have htl : tl₁ = tl₂ := (List.cons.inj heq).2
    subst hb; subst htl
    exact ⟨FinPoset.Iso.refl _⟩

private theorem exists_canonical_iso_of_isInTFamilyOrChain {P : SPPoset}
    (h : P.IsInTFamilyOrChain) :
    ∃ (b : Bool) (tl : List Bool),
      Nonempty (FinPoset.Iso P.toFinPoset (spOfNonemptyBlocks b tl).toFinPoset) := by
  induction h with
  | atom => exact ⟨false, [], ⟨FinPoset.Iso.refl _⟩⟩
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
        exact ⟨true, [], ⟨FinPoset.Iso.refl _⟩⟩
      · have hBeq : B = .atom := (B.size_eq_one_iff).mp hB1
        have hAeq : A = .ordinalSum .atom .atom := SPPoset.chain_size_two_eq hAc hA2
        subst hAeq; subst hBeq
        refine ⟨true, [], ⟨FinPoset.Iso.ofLtIff _ _
          { toFun := Sum.swap
            invFun := Sum.swap
            left_inv := fun x => by rcases x with a | b <;> rfl
            right_inv := fun y => by rcases y with a | b <;> rfl } ?_⟩⟩
        rintro (x | x) (y | y) <;> exact Iff.rfl
  | ordinalSum _ _ ih1 ih2 =>
    rcases ih1 with ⟨b₁, tl₁, ⟨e₁⟩⟩
    rcases ih2 with ⟨b₂, tl₂, ⟨e₂⟩⟩
    exact ⟨b₁, tl₁ ++ b₂ :: tl₂,
      ⟨(FinPoset.Iso.ordinalSumCongr e₁ e₂).trans (spOfNonemptyBlocksAppendIso b₁ tl₁ b₂ tl₂)⟩⟩

private theorem spPoset_size_eq_of_iso {P Q : SPPoset}
    (e : FinPoset.Iso P.toFinPoset Q.toFinPoset) : P.size = Q.size := by
  rw [← P.card_carrier, ← Q.card_carrier]
  exact Fintype.card_congr e.toEquiv

private theorem spPoset_isChain_iff_of_iso {P Q : SPPoset}
    (e : FinPoset.Iso P.toFinPoset Q.toFinPoset) : P.IsChain ↔ Q.IsChain := by
  rw [P.isChain_iff_no_incomp, Q.isChain_iff_no_incomp]
  constructor
  · intro hP x' y' hinc
    refine hP (e.toEquiv.symm x') (e.toEquiv.symm y')
      ⟨fun h => hinc.1 (e.toEquiv.symm.injective h), ?_, ?_⟩
    · intro hlt
      exact hinc.2.1 (by simpa using (e.map_lt_iff _ _).mp hlt)
    · intro hlt
      exact hinc.2.2 (by simpa using (e.map_lt_iff _ _).mp hlt)
  · intro hQ x y hinc
    refine hQ (e.toEquiv x) (e.toEquiv y)
      ⟨fun h => hinc.1 (e.toEquiv.injective h), ?_, ?_⟩
    · intro hlt
      exact hinc.2.1 ((e.map_lt_iff x y).mpr hlt)
    · intro hlt
      exact hinc.2.2 ((e.map_lt_iff y x).mpr hlt)

/-- **Theorem 10 (Unique Canonical `{1, T}`-Word per Poset in $\mathcal{T}$)**:
Every `P : SPPoset` in the $\delta = 1/3$ locus $\mathcal{T}$ is order-isomorphic to a unique
canonical `{1, T}` ordinal sum `spOfNonemptyBlocks p.1 p.2` with
`p.1 :: p.2 ∈ (tCompositions P.size).filter (fun bs => bs.any id)`. -/
theorem tFamily_existsUnique_canonical_iso (P : SPPoset) (hF : P.IsInTFamily) :
    ∃! p : Bool × List Bool,
      (p.1 :: p.2) ∈ (tCompositions P.size).filter (fun bs => bs.any id) ∧
      Nonempty (FinPoset.Iso P.toFinPoset (spOfNonemptyBlocks p.1 p.2).toFinPoset) := by
  rcases exists_canonical_iso_of_isInTFamilyOrChain hF.1 with ⟨b, tl, ⟨e⟩⟩
  have hsz : tBlockSize (b :: tl) = P.size := by
    rw [← spOfNonemptyBlocks_size b tl]
    exact (spPoset_size_eq_of_iso e).symm
  have hnc : ¬ (spOfNonemptyBlocks b tl).IsChain :=
    fun hc => hF.2 ((spPoset_isChain_iff_of_iso e).mpr hc)
  have hany : (b :: tl).any id = true :=
    (spOfNonemptyBlocks_isInTFamily_iff b tl).mp
      ⟨spOfNonemptyBlocks_isInTFamilyOrChain b tl, hnc⟩
  refine ⟨(b, tl),
    ⟨List.mem_filter.mpr ⟨(mem_tCompositions_iff P.size (b :: tl)).mpr hsz, hany⟩, ⟨e⟩⟩, ?_⟩
  rintro ⟨b', tl'⟩ ⟨_, ⟨e'⟩⟩
  have heq : b' :: tl' = b :: tl :=
    (spOfNonemptyBlocks_iso_iff b' b tl' tl).mp ⟨e'.symm.trans e⟩
  exact Prod.ext (List.cons.inj heq).1 (List.cons.inj heq).2

/-- Order-isomorphism setoid on $n$-element series-parallel posets in $\mathcal{T}$. -/
def tFamilyIsoSetoid (n : ℕ) : Setoid {P : SPPoset // P.size = n ∧ P.IsInTFamily} where
  r P Q := Nonempty (FinPoset.Iso P.val.toFinPoset Q.val.toFinPoset)
  iseqv :=
    ⟨fun P => ⟨FinPoset.Iso.refl P.val.toFinPoset⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

private def spOfNonemptyList : (bs : List Bool) → bs.any id = true → SPPoset
  | [], h => False.elim (Bool.noConfusion h)
  | b :: tl, _ => spOfNonemptyBlocks b tl

private theorem spOfNonemptyList_size :
    ∀ (bs : List Bool) (h : bs.any id = true), (spOfNonemptyList bs h).size = tBlockSize bs
  | [], h => False.elim (Bool.noConfusion h)
  | b :: tl, _ => spOfNonemptyBlocks_size b tl

private theorem spOfNonemptyList_isInTFamily :
    ∀ (bs : List Bool) (h : bs.any id = true), (spOfNonemptyList bs h).IsInTFamily
  | [], h => False.elim (Bool.noConfusion h)
  | b :: tl, h => (spOfNonemptyBlocks_isInTFamily_iff b tl).mpr h

private theorem spOfNonemptyList_iso_iff :
    ∀ (bs₁ bs₂ : List Bool) (h₁ : bs₁.any id = true) (h₂ : bs₂.any id = true),
      Nonempty (FinPoset.Iso (spOfNonemptyList bs₁ h₁).toFinPoset
        (spOfNonemptyList bs₂ h₂).toFinPoset) ↔ bs₁ = bs₂
  | [], _, h₁, _ => False.elim (Bool.noConfusion h₁)
  | _ :: _, [], _, h₂ => False.elim (Bool.noConfusion h₂)
  | b₁ :: tl₁, b₂ :: tl₂, _, _ => spOfNonemptyBlocks_iso_iff b₁ b₂ tl₁ tl₂

private theorem list_getElem_mem_aux {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
    l[k]'hk ∈ l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => exact List.mem_cons.mpr (Or.inl rfl)
    | succ k' => exact List.mem_cons_of_mem _ (ih (Nat.lt_of_succ_lt_succ hk))

private theorem list_nodup_getElem_inj_aux {α : Type*} {l : List α} (h : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp h with ⟨hnot, hxs⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        change x = xs[j']'(Nat.lt_of_succ_lt_succ hj) at heq
        exfalso
        apply hnot
        rw [heq]
        exact list_getElem_mem_aux (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero =>
        change xs[i']'(Nat.lt_of_succ_lt_succ hi) = x at heq
        exfalso
        apply hnot
        rw [← heq]
        exact list_getElem_mem_aux (Nat.lt_of_succ_lt_succ hi)
      | succ j' =>
        change xs[i']'(Nat.lt_of_succ_lt_succ hi) = xs[j']'(Nat.lt_of_succ_lt_succ hj) at heq
        exact congrArg Nat.succ
          (ih hxs (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem list_mem_exists_getElem_aux {α : Type*} {l : List α} {a : α} (h : a ∈ l) :
    ∃ (k : ℕ) (hk : k < l.length), l[k]'hk = a := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hxs
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · rcases ih hxs with ⟨k, hk, hget⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk, hget⟩

/-- **Theorem 10 (Unlabeled Isomorphism-Class Enumeration of $\mathcal{T}$)**:
For every $n \in \mathbb{N}$, the unlabeled order-isomorphism classes of $n$-element
non-chain $\{1, T\}$ ordinal-sum posets are in bijection with `Fin (narayanaA n - 1)`. -/
theorem tFamily_unlabeled_iso_classes_equiv_fin (n : ℕ) :
    Nonempty (Quotient (tFamilyIsoSetoid n) ≃ Fin (narayanaA n - 1)) := by
  let L : List (List Bool) := (tCompositions n).filter (fun bs => bs.any id)
  have hlen : L.length = narayanaA n - 1 := tFamilyCompositions_count_eq_narayanaA_sub_one n
  have hnodup : L.Nodup := (tCompositions_nodup n).filter _
  let toQuot : Fin L.length → Quotient (tFamilyIsoSetoid n) := fun i =>
    let hbs : L[i.val]'i.isLt ∈ L := list_getElem_mem_aux i.isLt
    let hany : (L[i.val]'i.isLt).any id = true := (List.mem_filter.mp hbs).2
    Quotient.mk (tFamilyIsoSetoid n)
      ⟨spOfNonemptyList (L[i.val]'i.isLt) hany,
       by rw [spOfNonemptyList_size]; exact (mem_tCompositions_iff n _).mp (List.mem_filter.mp hbs).1,
       spOfNonemptyList_isInTFamily _ hany⟩
  have hbij : Function.Bijective toQuot := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hiso : Nonempty (FinPoset.Iso
          (spOfNonemptyList (L[i.val]'i.isLt) (List.mem_filter.mp (list_getElem_mem_aux i.isLt)).2).toFinPoset
          (spOfNonemptyList (L[j.val]'j.isLt) (List.mem_filter.mp (list_getElem_mem_aux j.isLt)).2).toFinPoset) :=
        Quotient.exact hij
      have hget : L[i.val]'i.isLt = L[j.val]'j.isLt :=
        (spOfNonemptyList_iso_iff _ _ _ _).mp hiso
      exact Fin.ext (list_nodup_getElem_inj_aux hnodup i.isLt j.isLt hget)
    · intro q
      refine Quotient.inductionOn q fun ⟨P, hP_sz, hP_F⟩ => ?_
      rcases (tFamily_existsUnique_canonical_iso P hP_F).exists with ⟨⟨b, tl⟩, hmem, hiso⟩
      rw [hP_sz] at hmem
      rcases list_mem_exists_getElem_aux hmem with ⟨k, hk, hget⟩
      refine ⟨⟨k, hk⟩, Quotient.sound ?_⟩
      have hany_bt : (b :: tl).any id = true := (List.mem_filter.mp hmem).2
      have hsame : Nonempty (FinPoset.Iso
          (spOfNonemptyList (L[k]'hk) (List.mem_filter.mp (list_getElem_mem_aux hk)).2).toFinPoset
          (spOfNonemptyBlocks b tl).toFinPoset) :=
        (spOfNonemptyList_iso_iff (L[k]'hk) (b :: tl) _ hany_bt).mpr hget
      rcases hsame with ⟨e₁⟩
      rcases hiso with ⟨e₂⟩
      exact ⟨e₁.trans e₂.symm⟩
  exact ⟨(Equiv.ofBijective toQuot hbij).symm.trans (finCongr hlen)⟩

end TFamilyIsoClassification


end PosetBalance
