/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.SeriesParallelTransport

import Mathlib.Tactic

/-!
# Series-Parallel Singleton & Large-$b$ Shuffle-Step Gap Bounds

Proves the $a = 1$ singleton gap `singleton_parallelSum_gap`, the pure-$\mathbb{N}$ central
binomial bound `central_binom_sq_lower`, sub-Markov monotonicity `deltaTerm_subMarkov_step`,
and the uniform large-$b$ gap `large_b_parallelSum_gap` for all $2 \le a \le b$, $b \ge \max(a, 20)$.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u v

/-! ## Section 4: Singleton Case $a = 1$ ($P_1 = \mathbf{1}, P_2 \in \mathcal{T} \cup \{\text{chains}\}$) -/

section SingletonCase

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem avgHeight_of_hasUnitElem {P : FinPoset V} {pos : ℕ} (hpos : pos < Fintype.card V)
    (h : HasUnitElem P pos) : ∃ y : V, avgHeight P y = (pos + 1 : ℚ) := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  have hsum := sum_rankCount_mul_succ P v
  have he_ne : (extCount P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero P)
  have hnat : ∑ i ∈ Finset.range (Fintype.card V), (i + 1) * rankCount P v i =
      (pos + 1) * extCount P := by
    rw [Finset.sum_eq_single pos]
    · rw [hv pos, if_pos rfl]
    · intro i _ hne; rw [hv i, if_neg hne, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hpos))
  rw [hnat] at hsum
  push_cast at hsum
  have : avgHeight P v * (extCount P : ℚ) = ((pos : ℚ) + 1) * (extCount P : ℚ) := hsum.symm
  exact mul_right_cancel₀ he_ne this

private theorem avgHeight_of_hasTElems {P : FinPoset V} {pos : ℕ} (hpos : pos + 2 < Fintype.card V)
    (h : HasTElems P pos) :
    (∃ y₁ : V, avgHeight P y₁ = (pos : ℚ) + 4 / 3) ∧
    (∃ y₂ : V, avgHeight P y₂ = (pos : ℚ) + 2) ∧
    (∃ y₃ : V, avgHeight P y₃ = (pos : ℚ) + 8 / 3) := by
  rcases h with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩
  have he_ne : (extCount P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero P)
  refine ⟨⟨v₁, ?_⟩, ⟨v₂, ?_⟩, ⟨v₃, ?_⟩⟩
  · have hsum := sum_rankCount_mul_succ P v₁
    have hnat : 3 * (∑ i ∈ Finset.range (Fintype.card V), (i + 1) * rankCount P v₁ i) =
        (3 * pos + 4) * extCount P := by
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (Fintype.card V),
          3 * ((i + 1) * rankCount P v₁ i) =
            (i + 1) * ((if i = pos then 2 else if i = pos + 1 then 1 else 0) * extCount P) := by
        intro i _; rw [← hv₁ i]; ring
      rw [Finset.sum_congr rfl hterm]
      have hsub : ({pos, pos + 1} : Finset ℕ) ⊆ Finset.range (Fintype.card V) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : pos ≠ pos + 1)]
        simp only [ite_true, show ¬(pos + 1 = pos) by omega, ite_false]
        ring
      · intro i _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
    have hq : 3 * (avgHeight P v₁ * (extCount P : ℚ)) = (3 * (pos : ℚ) + 4) * (extCount P : ℚ) := by
      rw [← hsum]; exact_mod_cast hnat
    have hq2 : (3 * avgHeight P v₁) * (extCount P : ℚ) = (3 * (pos : ℚ) + 4) * (extCount P : ℚ) := by
      linarith
    have := mul_right_cancel₀ he_ne hq2
    linarith
  · have hsum := sum_rankCount_mul_succ P v₂
    have hnat : 3 * (∑ i ∈ Finset.range (Fintype.card V), (i + 1) * rankCount P v₂ i) =
        (3 * pos + 6) * extCount P := by
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (Fintype.card V),
          3 * ((i + 1) * rankCount P v₂ i) =
            (i + 1) * ((if i = pos then 1 else if i = pos + 1 then 1 else if i = pos + 2 then 1 else 0) * extCount P) := by
        intro i _; rw [← hv₂ i]; ring
      rw [Finset.sum_congr rfl hterm]
      have hsub : ({pos, pos + 1, pos + 2} : Finset ℕ) ⊆ Finset.range (Fintype.card V) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega : pos + 1 ≠ pos + 2)]
        simp only [ite_true, show ¬(pos + 1 = pos) by omega, show ¬(pos + 2 = pos) by omega,
          show ¬(pos + 2 = pos + 1) by omega, ite_false]
        ring
      · intro i _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2.1, hnot.2.2]
    have hq : 3 * (avgHeight P v₂ * (extCount P : ℚ)) = (3 * (pos : ℚ) + 6) * (extCount P : ℚ) := by
      rw [← hsum]; exact_mod_cast hnat
    have hq2 : (3 * avgHeight P v₂) * (extCount P : ℚ) = (3 * (pos : ℚ) + 6) * (extCount P : ℚ) := by
      linarith
    have := mul_right_cancel₀ he_ne hq2
    linarith
  · have hsum := sum_rankCount_mul_succ P v₃
    have hnat : 3 * (∑ i ∈ Finset.range (Fintype.card V), (i + 1) * rankCount P v₃ i) =
        (3 * pos + 8) * extCount P := by
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (Fintype.card V),
          3 * ((i + 1) * rankCount P v₃ i) =
            (i + 1) * ((if i = pos + 1 then 1 else if i = pos + 2 then 2 else 0) * extCount P) := by
        intro i _; rw [← hv₃ i]; ring
      rw [Finset.sum_congr rfl hterm]
      have hsub : ({pos + 1, pos + 2} : Finset ℕ) ⊆ Finset.range (Fintype.card V) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega : pos + 1 ≠ pos + 2)]
        simp only [ite_true, show ¬(pos + 2 = pos + 1) by omega, ite_false]
        ring
      · intro i _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [hnot.1, hnot.2]
    have hq : 3 * (avgHeight P v₃ * (extCount P : ℚ)) = (3 * (pos : ℚ) + 8) * (extCount P : ℚ) := by
      rw [← hsum]; exact_mod_cast hnat
    have hq2 : (3 * avgHeight P v₃) * (extCount P : ℚ) = (3 * (pos : ℚ) + 8) * (extCount P : ℚ) := by
      linarith
    have := mul_right_cancel₀ he_ne hq2
    linarith

/-- Every nonempty `{1, T}`-block chain on $Q$ hits every target $t \in [\mathrm{pos} + \frac{1}{2}, \mathrm{pos} + |bs| + \frac{1}{2}]$ within $\frac{5}{6}$. -/
private theorem exists_avgHeight_near_of_hasBlockChain {Q : FinPoset V}
    {pos : ℕ} {bs : List Bool} (hne : bs ≠ []) (hbc : HasBlockChain Q pos bs)
    (hlen : pos + tBlockSize bs ≤ Fintype.card V)
    (t : ℚ) (ht_lo : (pos : ℚ) + 1 / 2 ≤ t)
    (ht_hi : t ≤ ((pos + tBlockSize bs : ℕ) : ℚ) + 1 / 2) :
    ∃ y : V, |avgHeight Q y - t| ≤ 5 / 6 := by
  induction bs generalizing pos with
  | nil => exact False.elim (hne rfl)
  | cons b tl ih =>
    cases b with
    | false =>
      simp only [tBlockSize] at hlen ht_hi
      rcases avgHeight_of_hasUnitElem (by omega) hbc.1 with ⟨y0, hy0⟩
      by_cases ht1 : t ≤ (pos : ℚ) + 11 / 6
      · refine ⟨y0, ?_⟩
        rw [hy0, abs_le]
        constructor <;> linarith
      · have htl_ne : tl ≠ [] := by
          intro hnil; subst hnil
          simp only [tBlockSize, Nat.add_zero] at ht_hi
          push_cast at ht_hi; linarith
        refine ih htl_ne hbc.2 (by omega) ?_ ?_
        · push_cast; linarith
        · push_cast at ht_hi ⊢; linarith
    | true =>
      simp only [tBlockSize] at hlen ht_hi
      rcases avgHeight_of_hasTElems (by omega) hbc.1 with ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩⟩
      by_cases ht1 : t ≤ (pos : ℚ) + 13 / 6
      · refine ⟨y1, ?_⟩; rw [hy1, abs_le]; constructor <;> linarith
      · by_cases ht2 : t ≤ (pos : ℚ) + 17 / 6
        · refine ⟨y2, ?_⟩; rw [hy2, abs_le]; constructor <;> linarith
        · by_cases ht3 : t ≤ (pos : ℚ) + 7 / 2
          · refine ⟨y3, ?_⟩; rw [hy3, abs_le]; constructor <;> linarith
          · have htl_ne : tl ≠ [] := by
              intro hnil; subst hnil
              simp only [tBlockSize, Nat.add_zero] at ht_hi
              push_cast at ht_hi; linarith
            refine ih htl_ne hbc.2 (by omega) ?_ ?_
            · push_cast; linarith
            · push_cast at ht_hi ⊢; linarith

theorem pairBalance_ge_of_pairProb_bounds {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x : V₁) (y : V₂) {c : ℚ}
    (hlo : c ≤ pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y))
    (hhi : pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) ≤ 1 - c) :
    c ≤ pairBalance (P.parallelSum Q) (Sum.inl x) (Sum.inr y) := by
  have hsum : pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) +
      pairProb (P.parallelSum Q) (Sum.inr y) (Sum.inl x) = 1 := by
    have he_ne : (extCount (P.parallelSum Q) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (extCount_ne_zero _)
    have hadd := pairBefore_add_pairBefore_of_ne (P.parallelSum Q)
      (Sum.inl_ne_inr (a := x) (b := y))
    unfold pairProb
    rw [← add_div]
    have hnum : (pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) : ℚ) +
        (pairBefore (P.parallelSum Q) (Sum.inr y) (Sum.inl x) : ℚ) =
        (extCount (P.parallelSum Q) : ℚ) := by exact_mod_cast hadd
    rw [hnum, div_self he_ne]
  unfold pairBalance
  rw [le_min_iff]
  exact ⟨hlo, by linarith⟩

/-- Singleton parallel-sum gap theorem: for $|P| = 1$ and $Q \in \mathcal{T} \cup \{\text{chains}\}$
with $|Q| \ne 2$, $\delta(P + Q) \ge \frac{8}{21}$. -/
theorem singleton_parallelSum_gap {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (hP1 : Fintype.card V₁ = 1)
    (Q : FinPoset V₂) {bs : List Bool}
    (hbc : HasBlockChain Q 0 bs) (hsz : tBlockSize bs = Fintype.card V₂)
    (hb_pos : 1 ≤ Fintype.card V₂) (hb_ne2 : Fintype.card V₂ ≠ 2) :
    (8 : ℚ) / 21 ≤ posetBalance (P.parallelSum Q) := by
  have hx_ex : Nonempty V₁ := Fintype.card_pos_iff.mp (by omega)
  rcases hx_ex with ⟨x⟩
  have hgoal_of_y : ∀ y : V₂,
      (8 : ℚ) / 21 ≤ min (avgHeight Q y / ((Fintype.card V₂ + 1 : ℕ) : ℚ))
        (1 - avgHeight Q y / ((Fintype.card V₂ + 1 : ℕ) : ℚ)) →
      (8 : ℚ) / 21 ≤ posetBalance (P.parallelSum Q) := by
    intro y hy
    have hprob := pairProb_singleton_parallelSum P hP1 Q x y
    rw [le_min_iff] at hy
    have hbal := pairBalance_ge_of_pairProb_bounds P Q x y (c := (8 : ℚ) / 21)
      (by rw [hprob]; exact hy.1) (by rw [hprob]; linarith [hy.2])
    exact le_trans hbal (le_posetBalance_of_incomp (P.parallelSum Q) ⟨Sum.inl_ne_inr, id, id⟩)
  by_cases hb6 : 6 ≤ Fintype.card V₂
  · have hne : bs ≠ [] := by intro h; subst h; simp [tBlockSize] at hsz; omega
    have hnear := exists_avgHeight_near_of_hasBlockChain hne hbc (by omega)
      (((Fintype.card V₂ + 1 : ℕ) : ℚ) / 2)
      (by push_cast; have : (1 : ℚ) ≤ (Fintype.card V₂ : ℚ) := (by exact_mod_cast hb_pos); linarith)
      (by rw [Nat.zero_add, hsz]; push_cast; have : (1 : ℚ) ≤ (Fintype.card V₂ : ℚ) := (by exact_mod_cast hb_pos); linarith)
    rcases hnear with ⟨y, hy⟩
    refine hgoal_of_y y ?_
    rw [abs_le] at hy
    have hb_q : (7 : ℚ) ≤ ((Fintype.card V₂ + 1 : ℕ) : ℚ) := by
      have : 7 ≤ Fintype.card V₂ + 1 := by omega
      exact_mod_cast this
    have hb_p : (0 : ℚ) < ((Fintype.card V₂ + 1 : ℕ) : ℚ) := by linarith
    rw [le_min_iff]
    constructor
    · rw [le_div_iff₀ hb_p]; linarith
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hb_p]; linarith
  · have hcases : Fintype.card V₂ = 1 ∨ Fintype.card V₂ = 3 ∨
        Fintype.card V₂ = 4 ∨ Fintype.card V₂ = 5 := by omega
    rcases hcases with h1 | h3 | h4 | h5
    · -- b = 1: bs = [false]
      cases bs with
      | nil => simp [tBlockSize] at hsz; omega
      | cons b tl =>
        cases b
        · rcases avgHeight_of_hasUnitElem (by omega) hbc.1 with ⟨y, hy⟩
          refine hgoal_of_y y ?_; rw [hy, h1]; norm_num
        · simp [tBlockSize] at hsz; omega
    · -- b = 3: bs = [false, false, false] or [true]
      cases bs with
      | nil => simp [tBlockSize] at hsz; omega
      | cons b1 tl1 =>
        cases b1
        · cases tl1 with
          | nil => simp [tBlockSize] at hsz; omega
          | cons b2 tl2 =>
            cases b2
            · rcases avgHeight_of_hasUnitElem (by omega) hbc.2.1 with ⟨y, hy⟩
              refine hgoal_of_y y ?_; rw [hy, h3]; norm_num
            · simp [tBlockSize] at hsz; omega
        · rcases avgHeight_of_hasTElems (by omega) hbc.1 with ⟨_, ⟨y, hy⟩, _⟩
          refine hgoal_of_y y ?_; rw [hy, h3]; norm_num
    · -- b = 4: bs = [false, false, ...] or [false, true] or [true, false]
      cases bs with
      | nil => simp [tBlockSize] at hsz; omega
      | cons b1 tl1 =>
        cases b1
        · cases tl1 with
          | nil => simp [tBlockSize] at hsz; omega
          | cons b2 tl2 =>
            cases b2
            · rcases avgHeight_of_hasUnitElem (by omega) hbc.2.1 with ⟨y, hy⟩
              refine hgoal_of_y y ?_; rw [hy, h4]; norm_num
            · rcases avgHeight_of_hasTElems (by omega) hbc.2.1 with ⟨⟨y, hy⟩, _, _⟩
              refine hgoal_of_y y ?_; rw [hy, h4]; norm_num
        · rcases avgHeight_of_hasTElems (by omega) hbc.1 with ⟨_, ⟨y, hy⟩, _⟩
          refine hgoal_of_y y ?_; rw [hy, h4]; norm_num
    · -- b = 5: bs starts with true (y3 = 8/3) or false then true (y2 = 3) or false, false, ... (y at 2 -> 3)
      cases bs with
      | nil => simp [tBlockSize] at hsz; omega
      | cons b1 tl1 =>
        cases b1
        · cases tl1 with
          | nil => simp [tBlockSize] at hsz; omega
          | cons b2 tl2 =>
            cases b2
            · cases tl2 with
              | nil => simp [tBlockSize] at hsz; omega
              | cons b3 tl3 =>
                cases b3
                · rcases avgHeight_of_hasUnitElem (by omega) hbc.2.2.1 with ⟨y, hy⟩
                  refine hgoal_of_y y ?_; rw [hy, h5]; norm_num
                · rcases avgHeight_of_hasTElems (by omega) hbc.2.2.1 with ⟨⟨y, hy⟩, _, _⟩
                  refine hgoal_of_y y ?_; rw [hy, h5]; norm_num
            · rcases avgHeight_of_hasTElems (by omega) hbc.2.1 with ⟨_, ⟨y, hy⟩, _⟩
              refine hgoal_of_y y ?_; rw [hy, h5]; norm_num
        · rcases avgHeight_of_hasTElems (by omega) hbc.1 with ⟨_, _, ⟨y, hy⟩⟩
          refine hgoal_of_y y ?_; rw [hy, h5]; norm_num

end SingletonCase

/-! ## Section 5: Analytic & Monotone Shuffle-Step Bound ($2 \le a \le b$, $b \ge \max(a, 20)$) -/

section LargeBShuffleBound

/-- Pure-$\mathbb{N}$ lower bound on central binomials: $16^m \le \binom{2m}{m}^2 (4m + 1)$ for all $m$. -/
theorem central_binom_sq_lower (m : ℕ) :
    16 ^ m ≤ (2 * m).choose m ^ 2 * (4 * m + 1) := by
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
            = (2 * m + 2).choose (m + 1) * (m + 1) * (m + 1) := by rw [show 2 * (m + 1) = 2 * m + 2 by ring]
          _ = (2 * m + 2) * ((2 * m + 1).choose m * (m + 1)) := by rw [hstep1]; ring
          _ = (2 * m + 2) * ((2 * m + 1).choose (m + 1) * (m + 1)) := by rw [hsymm]
          _ = (2 * m + 2) * ((2 * m + 1) * (2 * m).choose m) := by rw [hstep2]
          _ = (2 * (2 * m + 1) * (2 * m).choose m) * (m + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
    have hpoly : 16 * (m + 1) ^ 2 * (4 * m + 1) ≤
        4 * (2 * m + 1) ^ 2 * (4 * (m + 1) + 1) := by
      have hid : 4 * (2 * m + 1) ^ 2 * (4 * (m + 1) + 1) =
          16 * (m + 1) ^ 2 * (4 * m + 1) + 4 := by ring
      omega
    have hpos : 0 < (m + 1) ^ 2 * (4 * m + 1) := by positivity
    have hscaled : 16 ^ (m + 1) * ((m + 1) ^ 2 * (4 * m + 1)) ≤
        ((2 * (m + 1)).choose (m + 1) ^ 2 * (4 * (m + 1) + 1)) *
        ((m + 1) ^ 2 * (4 * m + 1)) := by
      calc 16 ^ (m + 1) * ((m + 1) ^ 2 * (4 * m + 1))
          = 16 ^ m * (16 * (m + 1) ^ 2 * (4 * m + 1)) := by rw [pow_succ]; ring
        _ ≤ ((2 * m).choose m ^ 2 * (4 * m + 1)) * (4 * (2 * m + 1) ^ 2 * (4 * (m + 1) + 1)) :=
            Nat.mul_le_mul ih hpoly
        _ = ((2 * (m + 1)).choose (m + 1) * (m + 1)) ^ 2 * (4 * (m + 1) + 1) * (4 * m + 1) := by
            rw [hbinom]; ring
        _ = ((2 * (m + 1)).choose (m + 1) ^ 2 * (4 * (m + 1) + 1)) *
            ((m + 1) ^ 2 * (4 * m + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hscaled hpos

private theorem choose_succ_mul_sub (n k : ℕ) (hk : k ≤ n) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
  have h1 := choose_succ_succ_mul n (n - k)
  have hs1 : (n + 1).choose (n - k + 1) = (n + 1).choose k := by
    have := Nat.choose_symm (show k ≤ n + 1 by omega)
    rw [show n + 1 - k = n - k + 1 by omega] at this
    exact this
  have hs2 : n.choose (n - k) = n.choose k := Nat.choose_symm hk
  rw [hs1, hs2, show n - k + 1 = n + 1 - k by omega] at h1
  exact h1

/-- Exact sub-Markov recurrence step in $b$: if $M \cdot \text{deltaTerm } a\, b\, i\, t < \binom{a + b}{a}$
for all $0 \le t \le b$, then the strict bound also holds at $b + 1$ for all $0 \le s \le b + 1$. -/
theorem deltaTerm_subMarkov_step {a b i M : ℕ} (hi : i < a)
    (hM : ∀ t ≤ b, M * deltaTerm a b i t < (a + b).choose a) :
    ∀ s ≤ b + 1, M * deltaTerm a (b + 1) i s < (a + (b + 1)).choose a := by
  intro s hs
  have hden : (a + (b + 1)).choose a * (b + 1) = (a + b + 1) * (a + b).choose a := by
    have h := choose_succ_mul_sub (a + b) a (by omega)
    have hsub : a + b + 1 - a = b + 1 := by omega
    rw [hsub] at h
    simpa [Nat.add_assoc] using h
  have hkey : (b + 1) * (M * deltaTerm a (b + 1) i s) <
      (b + 1) * (a + (b + 1)).choose a := by
    rw [mul_comm (b + 1) ((a + (b + 1)).choose a), hden]
    by_cases hs0 : s = 0
    · subst hs0
      have hdt : (b + 1) * deltaTerm a (b + 1) i 0 =
          (a - 1 - i + (b + 1)) * deltaTerm a b i 0 := by
        unfold deltaTerm
        simp only [Nat.add_zero, Nat.choose_self, one_mul, Nat.sub_zero]
        have h := choose_succ_mul_sub (a - 1 - i + b) (a - 1 - i) (by omega)
        have hsub : a - 1 - i + b + 1 - (a - 1 - i) = b + 1 := by omega
        rw [hsub, mul_comm _ (b + 1)] at h
        simpa [Nat.add_assoc] using h
      have ht0 := hM 0 (Nat.zero_le b)
      calc (b + 1) * (M * deltaTerm a (b + 1) i 0)
          = M * ((b + 1) * deltaTerm a (b + 1) i 0) := by ring
        _ = (a - 1 - i + (b + 1)) * (M * deltaTerm a b i 0) := by rw [hdt]; ring
        _ < (a - 1 - i + (b + 1)) * (a + b).choose a :=
            Nat.mul_lt_mul_of_pos_left ht0 (by omega)
        _ ≤ (a + b + 1) * (a + b).choose a := Nat.mul_le_mul_right _ (by omega)
    · by_cases hsb : s = b + 1
      · subst hsb
        have hdt : (b + 1) * deltaTerm a (b + 1) i (b + 1) =
            (i + (b + 1)) * deltaTerm a b i b := by
          unfold deltaTerm
          simp only [Nat.sub_self, Nat.add_zero, Nat.choose_self, mul_one]
          have h := choose_succ_mul_sub (i + b) i (by omega)
          have hsub : i + b + 1 - i = b + 1 := by omega
          rw [hsub, mul_comm _ (b + 1)] at h
          simpa [Nat.add_assoc] using h
        have htb := hM b le_rfl
        calc (b + 1) * (M * deltaTerm a (b + 1) i (b + 1))
            = M * ((b + 1) * deltaTerm a (b + 1) i (b + 1)) := by ring
          _ = (i + (b + 1)) * (M * deltaTerm a b i b) := by rw [hdt]; ring
          _ < (i + (b + 1)) * (a + b).choose a :=
              Nat.mul_lt_mul_of_pos_left htb (by omega)
          _ ≤ (a + b + 1) * (a + b).choose a := Nat.mul_le_mul_right _ (by omega)
      · have hs_pos : 1 ≤ s := by omega
        have hs_le : s ≤ b := by omega
        have h1 : s * (i + s).choose i = (i + s) * (i + (s - 1)).choose i := by
          have h := choose_succ_mul_sub (i + (s - 1)) i (by omega)
          have heq1 : i + (s - 1) + 1 = i + s := by omega
          have heq2 : i + (s - 1) + 1 - i = s := by omega
          rw [heq2, heq1, mul_comm _ s] at h
          exact h
        have h2 : (b + 1 - s) * (a - 1 - i + (b + 1 - s)).choose (a - 1 - i) =
            (a - 1 - i + (b + 1 - s)) * (a - 1 - i + (b - s)).choose (a - 1 - i) := by
          have h := choose_succ_mul_sub (a - 1 - i + (b - s)) (a - 1 - i) (by omega)
          have heq1 : a - 1 - i + (b - s) + 1 = a - 1 - i + (b + 1 - s) := by omega
          have heq2 : a - 1 - i + (b - s) + 1 - (a - 1 - i) = b + 1 - s := by omega
          rw [heq2, heq1, mul_comm _ (b + 1 - s)] at h
          exact h
        have hdt : (b + 1) * deltaTerm a (b + 1) i s =
            (i + s) * deltaTerm a b i (s - 1) +
            (a - 1 - i + (b + 1 - s)) * deltaTerm a b i s := by
          unfold deltaTerm
          have hsplit : b + 1 = s + (b + 1 - s) := by omega
          calc (b + 1) * ((i + s).choose i * (a - 1 - i + (b + 1 - s)).choose (a - 1 - i))
              = (s + (b + 1 - s)) * ((i + s).choose i * (a - 1 - i + (b + 1 - s)).choose (a - 1 - i)) := by
                rw [← hsplit]
            _ = (s * (i + s).choose i) * (a - 1 - i + (b + 1 - s)).choose (a - 1 - i) +
                (i + s).choose i * ((b + 1 - s) * (a - 1 - i + (b + 1 - s)).choose (a - 1 - i)) := by ring
            _ = (i + s) * ((i + (s - 1)).choose i * (a - 1 - i + (b - (s - 1))).choose (a - 1 - i)) +
                (a - 1 - i + (b + 1 - s)) * ((i + s).choose i * (a - 1 - i + (b - s)).choose (a - 1 - i)) := by
                rw [h1, h2, show b - (s - 1) = b + 1 - s by omega]; ring
        have ht1 := hM (s - 1) (by omega)
        have ht2 := hM s hs_le
        have hw : (i + s) + (a - 1 - i + (b + 1 - s)) = a + b := by omega
        calc (b + 1) * (M * deltaTerm a (b + 1) i s)
            = M * ((b + 1) * deltaTerm a (b + 1) i s) := by ring
          _ = (i + s) * (M * deltaTerm a b i (s - 1)) +
              (a - 1 - i + (b + 1 - s)) * (M * deltaTerm a b i s) := by rw [hdt]; ring
          _ < (i + s) * (a + b).choose a +
              (a - 1 - i + (b + 1 - s)) * (a + b).choose a :=
              Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left ht1 (by omega))
                (Nat.mul_lt_mul_of_pos_left ht2 (by omega))
          _ = ((i + s) + (a - 1 - i + (b + 1 - s))) * (a + b).choose a := by ring
          _ = (a + b) * (a + b).choose a := by rw [hw]
          _ ≤ (a + b + 1) * (a + b).choose a := Nat.mul_le_mul_right _ (by omega)
  exact Nat.lt_of_mul_lt_mul_left hkey

private theorem deltaTerm_subMarkov_ge {a b0 b i M : ℕ} (hi : i < a) (hb : b0 ≤ b)
    (hM : ∀ t ≤ b0, M * deltaTerm a b0 i t < (a + b0).choose a) :
    ∀ s ≤ b, M * deltaTerm a b i s < (a + b).choose a := by
  induction b with
  | zero =>
    have h0 : b0 = 0 := by omega
    subst h0; exact hM
  | succ k ih =>
    by_cases hle : b0 ≤ k
    · exact deltaTerm_subMarkov_step hi (ih hle)
    · have heq : b0 = k + 1 := by omega
      subst heq; exact hM

private theorem deltaTerm_diag_symm {a r s : ℕ} (hr : r < a) (hs : s ≤ a) :
    deltaTerm a a r s = deltaTerm a a (a - 1 - r) (a - s) := by
  unfold deltaTerm
  have h1 : a - 1 - (a - 1 - r) = r := by omega
  have h2 : a - (a - s) = s := by omega
  rw [h1, h2, mul_comm]

private theorem deltaTerm_diag_le_mode {a r : ℕ} (ha : 1 ≤ a) (hr : 2 * r ≤ a - 1) :
    ∀ s ≤ a, deltaTerm a a r s ≤ deltaTerm a a r r := by
  have hr_lt : r < a := by omega
  let q := a - 1 - r
  have hrq : r ≤ q := by dsimp [q]; omega
  -- Step comparison: `(s + 1) * (q + a - s) * delta(s + 1) = (r + s + 1) * (a - s) * delta(s)`
  have hratio : ∀ s < a,
      (s + 1) * (q + (a - s)) * deltaTerm a a r (s + 1) =
        (r + (s + 1)) * (a - s) * deltaTerm a a r s := by
    intro s hs
    unfold deltaTerm
    have h1 := choose_succ_mul_sub (r + s) r (by omega)
    have h1' : (r + (s + 1)).choose r * (s + 1) = (r + (s + 1)) * (r + s).choose r := by
      simpa [Nat.add_assoc, show r + s + 1 - r = s + 1 by omega] using h1
    have h2 := choose_succ_mul_sub (q + (a - (s + 1))) q (by omega)
    have h2' : (q + (a - s)).choose q * (a - s) = (q + (a - s)) * (q + (a - (s + 1))).choose q := by
      have he1 : q + (a - (s + 1)) + 1 = q + (a - s) := by omega
      have he2 : q + (a - (s + 1)) + 1 - q = a - s := by omega
      rw [he2, he1] at h2; exact h2
    calc (s + 1) * (q + (a - s)) * ((r + (s + 1)).choose r * (q + (a - (s + 1))).choose q)
        = ((r + (s + 1)).choose r * (s + 1)) * ((q + (a - s)) * (q + (a - (s + 1))).choose q) := by ring
      _ = ((r + (s + 1)) * (r + s).choose r) * ((q + (a - s)).choose q * (a - s)) := by rw [h1', ← h2']
      _ = (r + (s + 1)) * (a - s) * ((r + s).choose r * (q + (a - s)).choose q) := by ring
  have hinc : ∀ s < r, deltaTerm a a r s ≤ deltaTerm a a r (s + 1) := by
    intro s hs
    have h := hratio s (by omega)
    have hcmp : (s + 1) * (q + (a - s)) ≤ (r + (s + 1)) * (a - s) := by
      have ha_eq : a = r + q + 1 := by dsimp [q]; omega
      zify [show s ≤ a by omega]
      have hs_z : (s : ℤ) + 1 ≤ (r : ℤ) := by omega
      have ha_z : (a : ℤ) = (r : ℤ) + (q : ℤ) + 1 := by omega
      have hq_z : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hr_z : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      nlinarith
    have hpos : 0 < (s + 1) * (q + (a - s)) := Nat.mul_pos (Nat.succ_pos s) (by omega)
    have hmul : (s + 1) * (q + (a - s)) * deltaTerm a a r s ≤
        (s + 1) * (q + (a - s)) * deltaTerm a a r (s + 1) := by
      rw [h]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have hdec : ∀ s, r ≤ s → s < a → deltaTerm a a r (s + 1) ≤ deltaTerm a a r s := by
    intro s hrs hsa
    have h := hratio s hsa
    have hcmp : (r + (s + 1)) * (a - s) ≤ (s + 1) * (q + (a - s)) := by
      have ha_eq : a = r + q + 1 := by dsimp [q]; omega
      zify [show s ≤ a by omega]
      have hrs_z : (r : ℤ) ≤ (s : ℤ) := by omega
      have hrq_z : (r : ℤ) ≤ (q : ℤ) := by dsimp [q]; omega
      have ha_z : (a : ℤ) = (r : ℤ) + (q : ℤ) + 1 := by omega
      have hq_z : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      have hr_z : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      nlinarith
    have hpos : 0 < (s + 1) * (q + (a - s)) := Nat.mul_pos (Nat.succ_pos s) (by omega)
    have hmul : (s + 1) * (q + (a - s)) * deltaTerm a a r (s + 1) ≤
        (s + 1) * (q + (a - s)) * deltaTerm a a r s := by
      rw [h]; exact Nat.mul_le_mul_right _ hcmp
    exact Nat.le_of_mul_le_mul_left hmul hpos
  intro s hs
  by_cases hsr : s ≤ r
  · have hup : ∀ d, d ≤ r → deltaTerm a a r (r - d) ≤ deltaTerm a a r r := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := hinc (r - (d + 1)) (by omega)
        rw [show r - (d + 1) + 1 = r - d by omega] at hstep
        exact le_trans hstep (ih (by omega))
    simpa [show r - (r - s) = s by omega] using hup (r - s) (by omega)
  · have hdn : ∀ d, r + d ≤ a → deltaTerm a a r (r + d) ≤ deltaTerm a a r r := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep := hdec (r + d) (by omega) (by omega)
        exact le_trans hstep (ih (by omega))
    simpa [show r + (s - r) = s by omega] using hdn (s - r) (by omega)

/-- Pure-$\mathbb{N}$ analytic step bound for all $a \ge 25$, $b \ge a$, and mid-window 0-indexed ranks $i$:
$7 \cdot \text{deltaTerm } a\, b\, i\, s < \binom{a + b}{a}$. -/
theorem deltaTerm_ge_25_lt_one_seventh {a b i s : ℕ}
    (ha : 25 ≤ a) (hab : a ≤ b) (hi_lt : i < a)
    (hi_lo : a ≤ 2 * i + 6) (hi_hi : 2 * i + 1 ≤ a + 5) (hs : s ≤ b) :
    7 * deltaTerm a b i s < (a + b).choose a := by
  refine deltaTerm_subMarkov_ge hi_lt hab ?_ s hs
  -- Prove at `b = a` using symmetry to reduce to `r ≤ q`:
  suffices hsym : ∀ r : ℕ, 2 * r ≤ a - 1 → a ≤ 2 * r + 6 →
      7 * deltaTerm a a r r < (a + a).choose a by
    intro t ht
    by_cases hir : 2 * i ≤ a - 1
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left 7 (deltaTerm_diag_le_mode (by omega) hir t ht))
        (hsym i hir hi_lo)
    · let r := a - 1 - i
      have hr : 2 * r ≤ a - 1 := by dsimp [r]; omega
      have hr_lo : a ≤ 2 * r + 6 := by dsimp [r]; omega
      rw [deltaTerm_diag_symm hi_lt ht]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 7 (deltaTerm_diag_le_mode (by omega) hr (a - t) (by omega)))
        (hsym r hr hr_lo)
  intro r hr hr_lo
  let q := a - 1 - r
  have hrq_sum : r + q = a - 1 := by dsimp [q]; omega
  have hdt_eq : deltaTerm a a r r = (2 * r).choose r * (2 * q + 1).choose q := by
    unfold deltaTerm
    rw [show r + r = 2 * r by omega, show a - 1 - r + (a - r) = 2 * q + 1 by dsimp [q]; omega]
  have hq_step : (2 * q + 1).choose q < 2 * (2 * q).choose q := by
    have h := choose_succ_mul_sub (2 * q) q (by omega)
    rw [show 2 * q + 1 - q = q + 1 by omega] at h
    have h2 : (2 * q + 1).choose q * (q + 1) < (2 * (2 * q).choose q) * (q + 1) := by
      rw [h]
      have hcb_pos : 0 < (2 * q).choose q := Nat.choose_pos (by omega)
      calc (2 * q + 1) * (2 * q).choose q
          < (2 * q + 2) * (2 * q).choose q := Nat.mul_lt_mul_of_pos_right (by omega) hcb_pos
        _ = (2 * (2 * q).choose q) * (q + 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hdt_lt : deltaTerm a a r r < 2 * (2 * r).choose r * (2 * q).choose q := by
    rw [hdt_eq]
    have hcr_pos : 0 < (2 * r).choose r := Nat.choose_pos (by omega)
    calc (2 * r).choose r * (2 * q + 1).choose q
        < (2 * r).choose r * (2 * (2 * q).choose q) := Nat.mul_lt_mul_of_pos_left hq_step hcr_pos
      _ = 2 * (2 * r).choose r * (2 * q).choose q := by ring
  have hbr := central_binom_sq_bound r
  have hbq := central_binom_sq_bound q
  have hba := central_binom_sq_lower a
  have hpoly : 49 * (4 * a + 1) ≤ 4 * (3 * r + 1) * (3 * q + 1) := by
    have hz : (49 : ℤ) * (4 * (a : ℤ) + 1) ≤ 4 * (3 * (r : ℤ) + 1) * (3 * (q : ℤ) + 1) := by
      have ha_z : (25 : ℤ) ≤ (a : ℤ) := by omega
      have hsum_z : (r : ℤ) + (q : ℤ) = (a : ℤ) - 1 := by omega
      have hdiff_z : (q : ℤ) - (r : ℤ) ≤ 5 := by dsimp [q]; omega
      have hdiff_ge : (0 : ℤ) ≤ (q : ℤ) - (r : ℤ) := by dsimp [q]; omega
      have hdiff_sq : ((q : ℤ) - (r : ℤ)) ^ 2 ≤ 25 := by nlinarith
      have h4rq : 4 * (r : ℤ) * (q : ℤ) = ((a : ℤ) - 1) ^ 2 - ((q : ℤ) - (r : ℤ)) ^ 2 := by
        nlinarith
      have hquad : (0 : ℤ) ≤ ((a : ℤ) - 25) * (9 * (a : ℤ) + 23) := by nlinarith
      nlinarith
    exact_mod_cast hz
  have h16_split : 16 ^ a = 16 * (16 ^ r * 16 ^ q) := by
    rw [← pow_add, hrq_sum, ← pow_succ']
    congr 1; omega
  have hsq_lt : (7 * deltaTerm a a r r) ^ 2 * ((3 * r + 1) * (3 * q + 1) * 16 ^ a) <
      ((2 * a).choose a) ^ 2 * ((3 * r + 1) * (3 * q + 1) * 16 ^ a) := by
    have hpos_fac : 0 < (3 * r + 1) * (3 * q + 1) * 16 ^ a := by positivity
    have hdt_sq : (7 * deltaTerm a a r r) ^ 2 < 196 * (2 * r).choose r ^ 2 * (2 * q).choose q ^ 2 := by
      have h7 : 7 * deltaTerm a a r r < 14 * (2 * r).choose r * (2 * q).choose q := by
        calc 7 * deltaTerm a a r r
            < 7 * (2 * (2 * r).choose r * (2 * q).choose q) :=
              Nat.mul_lt_mul_of_pos_left hdt_lt (by decide)
          _ = 14 * (2 * r).choose r * (2 * q).choose q := by ring
      have hsq := Nat.pow_lt_pow_left h7 (by decide : 2 ≠ 0)
      calc (7 * deltaTerm a a r r) ^ 2
          < (14 * (2 * r).choose r * (2 * q).choose q) ^ 2 := hsq
        _ = 196 * (2 * r).choose r ^ 2 * (2 * q).choose q ^ 2 := by ring
    calc (7 * deltaTerm a a r r) ^ 2 * ((3 * r + 1) * (3 * q + 1) * 16 ^ a)
        < (196 * (2 * r).choose r ^ 2 * (2 * q).choose q ^ 2) *
          ((3 * r + 1) * (3 * q + 1) * 16 ^ a) :=
          Nat.mul_lt_mul_of_pos_right hdt_sq hpos_fac
      _ = 196 * ((2 * r).choose r ^ 2 * (3 * r + 1)) *
          ((2 * q).choose q ^ 2 * (3 * q + 1)) * 16 ^ a := by ring
      _ ≤ 196 * 16 ^ r * 16 ^ q * ((2 * a).choose a ^ 2 * (4 * a + 1)) := by
          have h1 := Nat.mul_le_mul hbr hbq
          have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 196 h1) hba
          simpa [mul_assoc] using h2
      _ = ((2 * a).choose a) ^ 2 * (4 * (49 * (4 * a + 1)) * (16 ^ r * 16 ^ q)) := by ring
      _ ≤ ((2 * a).choose a) ^ 2 * (4 * (4 * (3 * r + 1) * (3 * q + 1)) * (16 ^ r * 16 ^ q)) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left 4 hpoly
      _ = ((2 * a).choose a) ^ 2 * ((3 * r + 1) * (3 * q + 1) * (16 * (16 ^ r * 16 ^ q))) := by ring
      _ = ((2 * a).choose a) ^ 2 * ((3 * r + 1) * (3 * q + 1) * 16 ^ a) := by rw [← h16_split]
  have hsq2 : (7 * deltaTerm a a r r) ^ 2 < ((2 * a).choose a) ^ 2 :=
    Nat.lt_of_mul_lt_mul_right hsq_lt
  rw [show a + a = 2 * a by omega]
  by_contra hge
  have hle : (2 * a).choose a ≤ 7 * deltaTerm a a r r := Nat.le_of_not_lt hge
  have := Nat.pow_le_pow_left hle 2
  omega


/-- 0-indexed mid-window rank bounds for $a \ge 2$. -/
def inMidWindow0 (a i : ℕ) : Prop :=
  if a = 2 then i = 0
  else if a = 3 then i = 0 ∨ i = 1
  else max 1 ((a - 1) / 2 - 2) ≤ i ∧ i ≤ min (a - 2) ((a - 1) / 2 + 2)

/-- Pure-kernel `Bool` verifier of $7 \cdot \text{deltaTerm } a\, (\max(a, 20))\, i\, s < \binom{a + b}{a}$
across $a \in [aLo, aHi]$. -/
def stage1DeltaCheckRange (aLo aHi : ℕ) : Bool :=
  let tbl := pascalTable 48
  (List.range (aHi + 1 - aLo)).all fun idx =>
    let a := aLo + idx
    let b := max a 20
    let denom := (tbl.getD (a + b) []).getD a 0
    let iList : List ℕ :=
      if a == 2 then [0]
      else if a == 3 then [0, 1]
      else
        let mid0 := (a - 1) / 2
        let lo := max 1 (mid0 - 2)
        let hi := min (a - 2) (mid0 + 2)
        (List.range (hi + 1 - lo)).map (lo + ·)
    iList.all fun i =>
      (List.range (b + 1)).all fun s =>
        let dt := ((tbl.getD (i + s) []).getD i 0) *
          ((tbl.getD (a - 1 - i + (b - s)) []).getD (a - 1 - i) 0)
        decide (7 * dt < denom)

theorem stage1DeltaCheck_lo_true : stage1DeltaCheckRange 2 13 = true := by decide
theorem stage1DeltaCheck_hi_true : stage1DeltaCheckRange 14 24 = true := by decide

/-- Unified step bound: for ALL $a \ge 2$, $b \ge \max(a, 20)$, $i$ in the 0-indexed mid-window,
and $0 \le s \le b$, $7 \cdot \text{deltaTerm } a\, b\, i\, s < \binom{a + b}{a}$. -/
theorem deltaTerm_lt_one_seventh_of_ge_20 {a b i s : ℕ}
    (ha : 2 ≤ a) (hb : max a 20 ≤ b) (hi : inMidWindow0 a i) (hs : s ≤ b) :
    7 * deltaTerm a b i s < (a + b).choose a := by
  by_cases ha24 : a ≤ 24
  · have hhi_lt : i < a := by
      unfold inMidWindow0 at hi
      split_ifs at hi <;> omega
    refine deltaTerm_subMarkov_ge hhi_lt hb ?_ s hs
    intro t ht
    have hinner : ((if (a == 2) = true then [0]
        else if (a == 3) = true then [0, 1]
        else (List.range (min (a - 2) ((a - 1) / 2 + 2) + 1 - max 1 ((a - 1) / 2 - 2))).map
          (max 1 ((a - 1) / 2 - 2) + ·)).all fun i =>
        (List.range (max a 20 + 1)).all fun s =>
          decide (7 * (((pascalTable 48).getD (i + s) []).getD i 0 *
            ((pascalTable 48).getD (a - 1 - i + (max a 20 - s)) []).getD (a - 1 - i) 0) <
            ((pascalTable 48).getD (a + max a 20) []).getD a 0)) = true := by
      have hrun : ∀ aLo aHi, stage1DeltaCheckRange aLo aHi = true → aLo ≤ a → a ≤ aHi →
          ((if (a == 2) = true then [0]
            else if (a == 3) = true then [0, 1]
            else (List.range (min (a - 2) ((a - 1) / 2 + 2) + 1 - max 1 ((a - 1) / 2 - 2))).map
              (max 1 ((a - 1) / 2 - 2) + ·)).all fun i =>
            (List.range (max a 20 + 1)).all fun s =>
              decide (7 * (((pascalTable 48).getD (i + s) []).getD i 0 *
                ((pascalTable 48).getD (a - 1 - i + (max a 20 - s)) []).getD (a - 1 - i) 0) <
                ((pascalTable 48).getD (a + max a 20) []).getD a 0)) = true := by
        intro aLo aHi hchk hlo hhi
        unfold stage1DeltaCheckRange at hchk
        dsimp only at hchk
        rw [List.all_eq_true] at hchk
        have hmem : a - aLo ∈ List.range (aHi + 1 - aLo) := List.mem_range.mpr (by omega)
        have hstep := hchk (a - aLo) hmem
        have ha_eq : aLo + (a - aLo) = a := by omega
        simpa only [ha_eq] using hstep
      by_cases h13 : a ≤ 13
      · exact hrun 2 13 stage1DeltaCheck_lo_true ha h13
      · exact hrun 14 24 stage1DeltaCheck_hi_true (by omega) ha24
    simp only [List.all_eq_true] at hinner
    have hi_mem : i ∈ (if (a == 2) = true then [0]
        else if (a == 3) = true then [0, 1]
        else (List.range (min (a - 2) ((a - 1) / 2 + 2) + 1 - max 1 ((a - 1) / 2 - 2))).map
          (max 1 ((a - 1) / 2 - 2) + ·)) := by
      unfold inMidWindow0 at hi
      by_cases h2 : a = 2
      · subst h2; simp at hi ⊢; exact hi
      · by_cases h3 : a = 3
        · subst h3; simp at hi ⊢; exact hi
        · simp only [beq_iff_eq, h2, h3, ite_false] at hi ⊢
          rw [List.mem_map]
          refine ⟨i - max 1 ((a - 1) / 2 - 2), List.mem_range.mpr (by omega), by omega⟩
    have ht_chk := hinner i hi_mem t (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at ht_chk
    rw [pascalTable_getD_eq_choose (by omega),
        pascalTable_getD_eq_choose (by omega),
        pascalTable_getD_eq_choose (by omega)] at ht_chk
    exact ht_chk
  · have ha25 : 25 ≤ a := by omega
    have hab : a ≤ b := le_trans (le_max_left a 20) hb
    unfold inMidWindow0 at hi
    rw [if_neg (by omega), if_neg (by omega)] at hi
    exact deltaTerm_ge_25_lt_one_seventh ha25 hab (by omega) (by omega) (by omega) hs

/-- Every `{1, T}`-block chain of size $a \ge 2$ contains an element $x$ whose 0-indexed rank
support lies wholly inside `inMidWindow0 a`. -/
private theorem exists_midWindow_elem {V : Type u} [Fintype V] [DecidableEq V]
    {P : FinPoset V} {bs : List Bool} (hbc : HasBlockChain P 0 bs)
    (hsz : tBlockSize bs = Fintype.card V) (ha : 2 ≤ Fintype.card V) :
    ∃ x : V, ∀ i : ℕ, rankCount P x i ≠ 0 → inMidWindow0 (Fintype.card V) i := by
  set a := Fintype.card V
  have hcover : ∀ (pos : ℕ) (l : List Bool) (p : ℕ), HasBlockChain P pos l →
      pos ≤ p → p < pos + tBlockSize l →
      HasUnitElem P p ∨
        ∃ L : ℕ, L ≤ p ∧ p ≤ L + 2 ∧ L + 3 ≤ pos + tBlockSize l ∧ HasTElems P L := by
    intro pos l
    induction l generalizing pos with
    | nil => intro p _ h1 h2; simp [tBlockSize] at h2; omega
    | cons b tl ih =>
      intro p hbc' h1 h2
      cases b with
      | false =>
        simp only [tBlockSize] at h2 ⊢
        by_cases hp : p = pos
        · subst hp; exact Or.inl hbc'.1
        · rcases ih (pos + 1) p hbc'.2 (by omega) (by omega) with hu | ⟨L, hL1, hL2, hL3, hT⟩
          · exact Or.inl hu
          · exact Or.inr ⟨L, hL1, hL2, by omega, hT⟩
      | true =>
        simp only [tBlockSize] at h2 ⊢
        by_cases hp : p ≤ pos + 2
        · exact Or.inr ⟨pos, h1, hp, by omega, hbc'.1⟩
        · rcases ih (pos + 3) p hbc'.2 (by omega) (by omega) with hu | ⟨L, hL1, hL2, hL3, hT⟩
          · exact Or.inl hu
          · exact Or.inr ⟨L, hL1, hL2, by omega, hT⟩
  by_cases ha2 : a = 2
  · cases bs with
    | nil => simp [tBlockSize] at hsz; omega
    | cons b tl =>
      cases b
      · rcases hbc.1 with ⟨x, hx⟩
        refine ⟨x, fun i hi => ?_⟩
        have hi0 : i = 0 := by by_contra hne; exact hi (by rw [hx i, if_neg hne])
        unfold inMidWindow0; rw [if_pos ha2]; exact hi0
      · simp [tBlockSize] at hsz; omega
  · by_cases ha3 : a = 3
    · cases bs with
      | nil => simp [tBlockSize] at hsz; omega
      | cons b1 tl1 =>
        cases b1
        · cases tl1 with
          | nil => simp [tBlockSize] at hsz; omega
          | cons b2 tl2 =>
            cases b2
            · rcases hbc.2.1 with ⟨x, hx⟩
              refine ⟨x, fun i hi => ?_⟩
              have hi1 : i = 1 := by by_contra hne; exact hi (by rw [hx i, if_neg hne])
              unfold inMidWindow0; rw [if_neg ha2, if_pos ha3]; exact Or.inr hi1
            · simp [tBlockSize] at hsz; omega
        · rcases hbc.1.1 with ⟨x, hx⟩
          refine ⟨x, fun i hi => ?_⟩
          have hi01 : i = 0 ∨ i = 1 := by
            by_contra hnot
            push Not at hnot
            have h0 := hx i
            rw [if_neg hnot.1, if_neg hnot.2, zero_mul] at h0
            omega
          unfold inMidWindow0; rw [if_neg ha2, if_pos ha3]; exact hi01
    · have ha4 : 4 ≤ a := by omega
      let mid0 := (a - 1) / 2
      have hmid_lt : mid0 < 0 + tBlockSize bs := by dsimp [mid0]; omega
      rcases hcover 0 bs mid0 hbc (Nat.zero_le _) hmid_lt with ⟨x, hx⟩ | ⟨L, hL1, hL2, hL3, hT⟩
      · refine ⟨x, fun i hi => ?_⟩
        have him : i = mid0 := by by_contra hne; exact hi (by rw [hx i, if_neg hne])
        unfold inMidWindow0; rw [if_neg ha2, if_neg ha3]
        dsimp [mid0] at him; omega
      · by_cases hL0 : L = 0
        · subst hL0
          rcases hT.2.2 with ⟨x, hx⟩
          refine ⟨x, fun i hi => ?_⟩
          have hi12 : i = 1 ∨ i = 2 := by
            by_contra hnot; push Not at hnot
            have h0 := hx i; rw [if_neg hnot.1, if_neg hnot.2, zero_mul] at h0; omega
          unfold inMidWindow0; rw [if_neg ha2, if_neg ha3]
          dsimp [mid0] at hL1 hL2; omega
        · rcases hT.1 with ⟨x, hx⟩
          refine ⟨x, fun i hi => ?_⟩
          have hiL : i = L ∨ i = L + 1 := by
            by_contra hnot; push Not at hnot
            have h0 := hx i; rw [if_neg hnot.1, if_neg hnot.2, zero_mul] at h0; omega
          unfold inMidWindow0; rw [if_neg ha2, if_neg ha3]
          dsimp [mid0] at hL1 hL2; omega

/-- Large-$b$ parallel-sum gap theorem ($2 \le a$, $b \ge \max(a, 20)$):
for all $P, Q \in \mathcal{T} \cup \{\text{chains}\}$, $\frac{8}{21} < \delta(P + Q)$. -/
theorem large_b_parallelSum_gap {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) {bs₁ bs₂ : List Bool}
    (hbc₁ : HasBlockChain P 0 bs₁) (hsz₁ : tBlockSize bs₁ = Fintype.card V₁)
    (hbc₂ : HasBlockChain Q 0 bs₂) (hsz₂ : tBlockSize bs₂ = Fintype.card V₂)
    (ha : 2 ≤ Fintype.card V₁) (hb : max (Fintype.card V₁) 20 ≤ Fintype.card V₂) :
    (8 : ℚ) / 21 < posetBalance (P.parallelSum Q) := by
  set a := Fintype.card V₁
  set b := Fintype.card V₂
  rcases exists_midWindow_elem hbc₁ hsz₁ ha with ⟨x, hx_win⟩
  have hden_pos : (0 : ℚ) < ((a + b).choose a : ℚ) * (extCount P : ℚ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (extCount_pos P))
  -- Define step `D s` and cumulative `F k = ∑ s ∈ range k, D s`:
  let D : ℕ → ℚ := fun s =>
    (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (deltaTerm a b i s : ℚ)) /
      (((a + b).choose a : ℚ) * (extCount P : ℚ))
  let F : ℕ → ℚ := fun k => ∑ s ∈ Finset.range k, D s
  have hD_lt : ∀ s ≤ b, D s < (1 : ℚ) / 7 := by
    intro s hs
    dsimp [D]
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℚ) < 7), one_mul, Finset.sum_mul]
    have hsum_rk : ∑ i ∈ Finset.range a, (rankCount P x i : ℚ) = (extCount P : ℚ) := by
      exact_mod_cast sum_rankCount P x
    have hrhs : ((a + b).choose a : ℚ) * (extCount P : ℚ) =
        ∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * ((a + b).choose a : ℚ) := by
      rw [← Finset.sum_mul, hsum_rk, mul_comm]
    rw [hrhs]
    have hex_nz : ∃ i ∈ Finset.range a, rankCount P x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ Finset.range a, rankCount P x i = 0 := Finset.sum_eq_zero hall
      exact extCount_ne_zero P (by rw [← sum_rankCount P x]; exact h0)
    refine Finset.sum_lt_sum ?_ ?_
    · intro i _
      by_cases hrk : rankCount P x i = 0
      · simp [hrk]
      · have hlt := deltaTerm_lt_one_seventh_of_ge_20 ha hb (hx_win i hrk) hs
        have hlt_q : (7 : ℚ) * (deltaTerm a b i s : ℚ) < ((a + b).choose a : ℚ) := by exact_mod_cast hlt
        have hrk_pos : (0 : ℚ) < (rankCount P x i : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrk)
        nlinarith
    · rcases hex_nz with ⟨i₀, hi₀, hrk₀⟩
      refine ⟨i₀, hi₀, ?_⟩
      have hlt := deltaTerm_lt_one_seventh_of_ge_20 ha hb (hx_win i₀ hrk₀) hs
      have hlt_q : (7 : ℚ) * (deltaTerm a b i₀ s : ℚ) < ((a + b).choose a : ℚ) := by exact_mod_cast hlt
      have hrk_pos : (0 : ℚ) < (rankCount P x i₀ : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hrk₀)
      nlinarith
  have hD_nn : ∀ s, 0 ≤ D s := fun s => div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt hden_pos)
  have hF_succ : ∀ k, F (k + 1) = F k + D k := fun k => Finset.sum_range_succ D k
  have hF_top : F (b + 1) = 1 := by
    dsimp [F, D]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.range a,
        ∑ s ∈ Finset.range (b + 1), (rankCount P x i : ℚ) * (deltaTerm a b i s : ℚ) =
          (rankCount P x i : ℚ) * ((a + b).choose a : ℚ) := by
      intro i hi
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast sum_deltaTerm_eq_choose (a := a) (b := b) (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    have hsum_rk : ∑ i ∈ Finset.range a, (rankCount P x i : ℚ) = (extCount P : ℚ) := by
      exact_mod_cast sum_rankCount P x
    rw [hsum_rk, mul_comm, div_self (ne_of_gt hden_pos)]
  have hprob_unit : ∀ (pos : ℕ), pos < b → HasUnitElem Q pos →
      ∃ y : V₂, pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) = F (pos + 1) := by
    intro pos hpos ⟨y, hy⟩
    refine ⟨y, ?_⟩
    unfold pairProb
    rw [pairBefore_parallelSum_cross, extCount_parallelSum]
    change ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
      rankCount P x i * rankCount Q y j * shufflePrefix a b i j : ℕ) : ℚ) /
      (((a + b).choose a * extCount P * extCount Q : ℕ) : ℚ) = F (pos + 1)
    have hQ_ne : (extCount Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero Q)
    have hinner : ∀ i ∈ Finset.range a,
        ∑ j ∈ Finset.range b, rankCount P x i * rankCount Q y j * shufflePrefix a b i j =
          rankCount P x i * extCount Q * shufflePrefix a b i pos := by
      intro i _
      rw [Finset.sum_eq_single pos]
      · rw [hy pos, if_pos rfl]
      · intro j _ hne; rw [hy j, if_neg hne, mul_zero, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hpos))
    rw [Finset.sum_congr rfl hinner]
    dsimp [F, D]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hsw : ∑ i ∈ Finset.range a, ∑ s ∈ Finset.range (pos + 1),
        (rankCount P x i : ℚ) * (deltaTerm a b i s : ℚ) =
        ∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i pos : ℚ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]; unfold shufflePrefix; push_cast; rfl
    rw [hsw]
    have hnum : ((∑ i ∈ Finset.range a, rankCount P x i * extCount Q * shufflePrefix a b i pos : ℕ) : ℚ) =
        (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i pos : ℚ)) * (extCount Q : ℚ) := by
      push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hnum]
    push_cast
    rw [mul_div_mul_right _ _ hQ_ne]
  have hprob_T : ∀ (pos : ℕ), pos + 2 < b → HasTElems Q pos →
      (∃ y₁ : V₂, pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y₁) =
        F (pos + 1) + (1 : ℚ) / 3 * D (pos + 1)) ∧
      (∃ y₃ : V₂, pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y₃) =
        F (pos + 3) - (1 : ℚ) / 3 * D (pos + 2)) := by
    intro pos hpos ⟨⟨y₁, hy₁⟩, _, ⟨y₃, hy₃⟩⟩
    have hQ_ne : (extCount Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero Q)
    have hF_shuf : ∀ p, F (p + 1) =
        (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i p : ℚ)) /
          (((a + b).choose a : ℚ) * (extCount P : ℚ)) := by
      intro p
      dsimp [F, D]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]; unfold shufflePrefix; push_cast; rfl
    constructor
    · refine ⟨y₁, ?_⟩
      unfold pairProb
      rw [pairBefore_parallelSum_cross, extCount_parallelSum]
      change ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        rankCount P x i * rankCount Q y₁ j * shufflePrefix a b i j : ℕ) : ℚ) /
        (((a + b).choose a * extCount P * extCount Q : ℕ) : ℚ) = F (pos + 1) + (1 : ℚ) / 3 * D (pos + 1)
      have h3sum : 3 * ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          rankCount P x i * rankCount Q y₁ j * shufflePrefix a b i j =
          extCount Q * (2 * ∑ i ∈ Finset.range a, rankCount P x i * shufflePrefix a b i pos +
            ∑ i ∈ Finset.range a, rankCount P x i * shufflePrefix a b i (pos + 1)) := by
        rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        have hsub : ({pos, pos + 1} : Finset ℕ) ⊆ Finset.range b := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          exact Finset.mem_range.mpr (by omega)
        have hterm : ∀ j ∈ Finset.range b,
            3 * (rankCount P x i * rankCount Q y₁ j * shufflePrefix a b i j) =
              rankCount P x i * ((if j = pos then 2 else if j = pos + 1 then 1 else 0) * extCount Q) *
                shufflePrefix a b i j := by
          intro j _; rw [← hy₁ j]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : pos ≠ pos + 1)]
          simp only [ite_true, show ¬(pos + 1 = pos) by omega, ite_false]; ring
        · intro j _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [hnot.1, hnot.2]
      have hq3 : (3 : ℚ) * ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          rankCount P x i * rankCount Q y₁ j * shufflePrefix a b i j : ℕ) : ℚ) =
          (extCount Q : ℚ) * (2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i pos : ℚ)) +
            (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ))) := by
        exact_mod_cast h3sum
      have hcomb : F (pos + 1) + (1 : ℚ) / 3 * D (pos + 1) =
          (2 * F (pos + 1) + F (pos + 2)) / 3 := by rw [hF_succ (pos + 1)]; ring
      rw [hcomb, hF_shuf pos, hF_shuf (pos + 1)]
      have hden_ne : ((a + b).choose a : ℚ) * (extCount P : ℚ) ≠ 0 := ne_of_gt hden_pos
      have hdiv_eq : ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          rankCount P x i * rankCount Q y₁ j * shufflePrefix a b i j : ℕ) : ℚ) =
          (extCount Q : ℚ) * (2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i pos : ℚ)) +
            (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ))) / 3 := by
        linarith
      rw [hdiv_eq]
      push_cast
      rw [div_div,
        show (extCount Q : ℚ) * (2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i pos : ℚ)) +
          (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ))) /
          (3 * (((a + b).choose a : ℚ) * (extCount P : ℚ) * (extCount Q : ℚ))) =
          ((2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i pos : ℚ)) +
          (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ))) * (extCount Q : ℚ)) /
          ((3 * (((a + b).choose a : ℚ) * (extCount P : ℚ))) * (extCount Q : ℚ)) by congr 1 <;> ring]
      rw [mul_div_mul_right _ _ hQ_ne]
      rw [← mul_div_assoc, ← add_div, div_div, mul_comm _ (3 : ℚ)]
    · refine ⟨y₃, ?_⟩
      unfold pairProb
      rw [pairBefore_parallelSum_cross, extCount_parallelSum]
      change ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        rankCount P x i * rankCount Q y₃ j * shufflePrefix a b i j : ℕ) : ℚ) /
        (((a + b).choose a * extCount P * extCount Q : ℕ) : ℚ) = F (pos + 3) - (1 : ℚ) / 3 * D (pos + 2)
      have h3sum : 3 * ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          rankCount P x i * rankCount Q y₃ j * shufflePrefix a b i j =
          extCount Q * (∑ i ∈ Finset.range a, rankCount P x i * shufflePrefix a b i (pos + 1) +
            2 * ∑ i ∈ Finset.range a, rankCount P x i * shufflePrefix a b i (pos + 2)) := by
        rw [Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        have hsub : ({pos + 1, pos + 2} : Finset ℕ) ⊆ Finset.range b := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          exact Finset.mem_range.mpr (by omega)
        have hterm : ∀ j ∈ Finset.range b,
            3 * (rankCount P x i * rankCount Q y₃ j * shufflePrefix a b i j) =
              rankCount P x i * ((if j = pos + 1 then 1 else if j = pos + 2 then 2 else 0) * extCount Q) *
                shufflePrefix a b i j := by
          intro j _; rw [← hy₃ j]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : pos + 1 ≠ pos + 2)]
          simp only [ite_true, show ¬(pos + 2 = pos + 1) by omega, ite_false]; ring
        · intro j _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [hnot.1, hnot.2]
      have hq3 : (3 : ℚ) * ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          rankCount P x i * rankCount Q y₃ j * shufflePrefix a b i j : ℕ) : ℚ) =
          (extCount Q : ℚ) * ((∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ)) +
            2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 2) : ℚ))) := by
        exact_mod_cast h3sum
      have hcomb : F (pos + 3) - (1 : ℚ) / 3 * D (pos + 2) =
          (F (pos + 2) + 2 * F (pos + 3)) / 3 := by rw [hF_succ (pos + 2)]; ring
      rw [hcomb, hF_shuf (pos + 1), hF_shuf (pos + 2)]
      have hden_ne : ((a + b).choose a : ℚ) * (extCount P : ℚ) ≠ 0 := ne_of_gt hden_pos
      have hdiv_eq : ((∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
          rankCount P x i * rankCount Q y₃ j * shufflePrefix a b i j : ℕ) : ℚ) =
          (extCount Q : ℚ) * ((∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ)) +
            2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 2) : ℚ))) / 3 := by
        linarith
      rw [hdiv_eq]
      push_cast
      rw [div_div,
        show (extCount Q : ℚ) * ((∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ)) +
          2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 2) : ℚ))) /
          (3 * (((a + b).choose a : ℚ) * (extCount P : ℚ) * (extCount Q : ℚ))) =
          (((∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 1) : ℚ)) +
          2 * (∑ i ∈ Finset.range a, (rankCount P x i : ℚ) * (shufflePrefix a b i (pos + 2) : ℚ))) * (extCount Q : ℚ)) /
          ((3 * (((a + b).choose a : ℚ) * (extCount P : ℚ))) * (extCount Q : ℚ)) by congr 1 <;> ring]
      rw [mul_div_mul_right _ _ hQ_ne]
      rw [← mul_div_assoc, ← add_div, div_div, mul_comm _ (3 : ℚ)]
  -- Walk `bs₂` with the single invariant `F pos ≤ 9 / 21`:
  have hwalk : ∀ (pos : ℕ) (l : List Bool), HasBlockChain Q pos l →
      pos + tBlockSize l = b → F pos ≤ (9 : ℚ) / 21 →
      ∃ y : V₂, (8 : ℚ) / 21 < pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) ∧
        pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) < (13 : ℚ) / 21 := by
    intro pos l
    induction l generalizing pos with
    | nil =>
      intro _ hpb hle
      simp only [tBlockSize, Nat.add_zero] at hpb
      subst hpb
      have htop := hF_top
      rw [hF_succ] at htop
      have hdb := hD_lt b le_rfl
      linarith
    | cons blk tl ih =>
      intro hbc hpb hle
      cases blk with
      | false =>
        simp only [tBlockSize] at hpb
        rcases hprob_unit pos (by omega) hbc.1 with ⟨y, hy⟩
        have hdp := hD_lt pos (by omega)
        have hfp1 : F (pos + 1) < (13 : ℚ) / 21 := by rw [hF_succ]; linarith
        by_cases hgt : (8 : ℚ) / 21 < F (pos + 1)
        · exact ⟨y, by rw [hy]; exact hgt, by rw [hy]; exact hfp1⟩
        · exact ih (pos + 1) hbc.2 (by omega) (by linarith)
      | true =>
        simp only [tBlockSize] at hpb
        rcases hprob_T pos (by omega) hbc.1 with ⟨⟨y₁, hy₁⟩, ⟨y₃, hy₃⟩⟩
        have hd0 := hD_lt pos (by omega)
        have hd1 := hD_lt (pos + 1) (by omega)
        have hd2 := hD_lt (pos + 2) (by omega)
        have hp1_lt : F (pos + 1) + (1 : ℚ) / 3 * D (pos + 1) < (13 : ℚ) / 21 := by
          rw [hF_succ]; linarith
        by_cases hgt1 : (8 : ℚ) / 21 < F (pos + 1) + (1 : ℚ) / 3 * D (pos + 1)
        · exact ⟨y₁, by rw [hy₁]; exact hgt1, by rw [hy₁]; exact hp1_lt⟩
        · have hp3_lt : F (pos + 3) - (1 : ℚ) / 3 * D (pos + 2) < (13 : ℚ) / 21 := by
            rw [hF_succ (pos + 2), hF_succ (pos + 1)]; linarith
          by_cases hgt3 : (8 : ℚ) / 21 < F (pos + 3) - (1 : ℚ) / 3 * D (pos + 2)
          · exact ⟨y₃, by rw [hy₃]; exact hgt3, by rw [hy₃]; exact hp3_lt⟩
          · exact ih (pos + 3) hbc.2 (by omega) (by linarith)
  have hF0 : F 0 ≤ (9 : ℚ) / 21 := by dsimp [F]; norm_num
  rcases hwalk 0 bs₂ hbc₂ (by omega) hF0 with ⟨y, hlo, hhi⟩
  have hsum : pairProb (P.parallelSum Q) (Sum.inl x) (Sum.inr y) +
      pairProb (P.parallelSum Q) (Sum.inr y) (Sum.inl x) = 1 := by
    have he_ne : (extCount (P.parallelSum Q) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero _)
    have hadd := pairBefore_add_pairBefore_of_ne (P.parallelSum Q) (Sum.inl_ne_inr (a := x) (b := y))
    unfold pairProb; rw [← add_div]
    have hnum : (pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) : ℚ) +
        (pairBefore (P.parallelSum Q) (Sum.inr y) (Sum.inl x) : ℚ) =
        (extCount (P.parallelSum Q) : ℚ) := by exact_mod_cast hadd
    rw [hnum, div_self he_ne]
  have hbal : (8 : ℚ) / 21 < pairBalance (P.parallelSum Q) (Sum.inl x) (Sum.inr y) := by
    unfold pairBalance; rw [lt_min_iff]; exact ⟨hlo, by linarith⟩
  exact lt_of_lt_of_le hbal (le_posetBalance_of_incomp (P.parallelSum Q) ⟨Sum.inl_ne_inr, id, id⟩)

end LargeBShuffleBound

end PosetBalance
