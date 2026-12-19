/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.TightenedTowerChainGap

import Mathlib.Tactic

/-!
# Tightened Slot Bound: Exact $S^\dagger(D)$ Evaluations, Monotonicity, and Five-Branch Envelope

Proves `sDagger_strict_lt_totalSlotBound`, `sDagger_strictMono`, `etaDagger_strictAnti`,
exact evaluations at $D = 3, 7, 8, 9, 10$ (`sDagger_three`, `sDagger_seven`,
`sDagger_eight`, `sDagger_nine`, `sDagger_ten`), `etaDagger_seven_ratios`,
and the five-branch $D \ge 7$ envelope `acpp_sharpened_eta_dagger_bound`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section TightenedBoundsSection

/-- **Strict Improvement for ALL $D \ge 3$**:
$S^\dagger(D) < D(D + 2)(D + 1)^{D - 2} = \texttt{totalSlotBound } D$. -/
theorem sDagger_strict_lt_totalSlotBound (D : ℕ) (hD : 3 ≤ D) :
    sDagger D < totalSlotBound D := by
  unfold sDagger
  have hnot2 : ¬ D ≤ 2 := by omega
  simp only [hnot2, ↓reduceIte]
  split_ifs with h3
  · subst h3; unfold totalSlotBound; norm_num
  · have hD4 : 4 ≤ D := by omega
    apply max_lt
    · unfold totalSlotBound
      have hpow : (D + 1) ^ (D - 2) = (D + 1) * (D + 1) ^ (D - 3) := by
        have : D - 2 = (D - 3) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      rw [hpow]
      have hpos : 0 < D * (D + 2) * (D + 1) ^ (D - 3) :=
        Nat.mul_pos (by nlinarith) (pow_pos (by omega) _)
      have : D * (D + 2) * ((D + 1) * (D + 1) ^ (D - 3)) =
          (D + 1) * (D * (D + 2) * (D + 1) ^ (D - 3)) := by ring
      rw [this]
      nlinarith
    · rw [Finset.sup_lt_iff (totalSlotBound_pos (by omega))]
      intro m hm
      have hm_le : m ≤ D * (D - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hmD : D ≤ m
      · -- m ≥ D -> karamataBound D m ≤ D ^ D < totalSlotBound D!
        apply lt_of_le_of_lt (min_le_left _ _)
        have hq : 1 ≤ m / D := Nat.div_pos hmD (by omega)
        have h1 : D + 1 - m / D ≤ D := by omega
        have h2 : D - m / D ≤ D := by omega
        have hrem : m % D < D := Nat.mod_lt m (by omega)
        have hkar_le : karamataBound D m ≤ D ^ D := by
          unfold karamataBound
          calc (D + 1 - m / D) ^ (D - m % D) * (D - m / D) ^ (m % D)
              ≤ D ^ (D - m % D) * D ^ (m % D) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
            _ = D ^ (D - m % D + m % D) := (pow_add _ _ _).symm
            _ = D ^ D := by congr 1; omega
        have hDD_lt : D ^ D < totalSlotBound D := by
          unfold totalSlotBound
          have hpow_lt : D ^ (D - 2) < (D + 1) ^ (D - 2) :=
            Nat.pow_lt_pow_left (by omega) (by omega)
          have hbase : D ^ 2 < D * (D + 2) := by nlinarith
          have hsplit : D ^ D = D ^ 2 * D ^ (D - 2) := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit]
          exact lt_trans (Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by omega) _))
            (Nat.mul_lt_mul_of_pos_left hpow_lt (by nlinarith))
        exact lt_of_le_of_lt hkar_le hDD_lt
      · -- m < D: if h(D, m) ≥ 3 then turanChainBound D m ≤ M_ch(D, 3) * (D + 1)^(D - 3) < totalSlotBound D!
        have hm_lt_D : m < D := by omega
        by_cases hh3 : 3 ≤ turanChainLen D m
        · apply lt_of_le_of_lt (min_le_right _ _)
          have hh_le_D : turanChainLen D m ≤ D := by
            unfold turanChainLen
            have hlt : (D * D + D + 2 * m - 1) / (D + 2 * m) < D + 1 :=
              (Nat.div_lt_iff_lt_mul (by omega : 0 < D + 2 * m)).mpr (by
                have h1 : D * D + D + 2 * m - 1 < D * D + D + 2 * m := by omega
                have h2 : D * D + D + 2 * m ≤ (D + 1) * (D + 2 * m) := by nlinarith
                omega)
            omega
          calc turanChainBound D m
              = chainGapBound D (turanChainLen D m) * (D + 1) ^ (D - turanChainLen D m) := rfl
            _ ≤ chainGapBound D 3 * (D + 1) ^ (D - 3) :=
                chainGapBound_mul_pow_anti (by omega) hh3 hh_le_D
            _ < (D * (D + 2) * (D + 1)) * (D + 1) ^ (D - 3) :=
                Nat.mul_lt_mul_of_pos_right (chainGapBound_three_lt D hD) (pow_pos (by omega) _)
            _ = totalSlotBound D := by
                unfold totalSlotBound
                have hpow : (D + 1) ^ (D - 2) = (D + 1) * (D + 1) ^ (D - 3) := by
                  have : D - 2 = (D - 3) + 1 := by omega
                  rw [this, pow_succ, mul_comm]
                rw [hpow]; ring
        · -- When can m < D have turanChainLen D m ≤ 2? Only (D, m) ∈ {(4, 2), (4, 3), (5, 4)}!
          have hh_lt3 : turanChainLen D m ≤ 2 := by omega
          have h2_ineq : D * D ≤ 2 * (D + 2 * m) := by
            unfold turanChainLen at hh_lt3
            have hlt : D * D + D + 2 * m - 1 < 3 * (D + 2 * m) := by
              have := (Nat.div_lt_iff_lt_mul (by omega : 0 < D + 2 * m)).mp (by omega : (D * D + D + 2 * m - 1) / (D + 2 * m) < 3)
              linarith
            omega
          -- Since m ≤ D - 1, D^2 ≤ 2*(D + 2*(D - 1)) = 6D - 4 -> D ≤ 5!
          have hD_le5 : D ≤ 5 := by
            by_contra hnot
            have h6 : 6 ≤ D := by omega
            nlinarith
          have hD5 : D = 4 ∨ D = 5 := by omega
          apply lt_of_le_of_lt (min_le_left _ _)
          rcases hD5 with rfl | rfl
          · have hm23 : m = 2 ∨ m = 3 := by omega
            rcases hm23 with rfl | rfl <;> (unfold karamataBound totalSlotBound; norm_num)
          · have hm4 : m = 4 := by omega
            subst hm4
            unfold karamataBound totalSlotBound; norm_num

/-- **Strict Monotonicity of $S^\dagger(D)$ for ALL $D \ge 3$**:
$3 \le D_1 < D_2 \implies S^\dagger(D_1) < S^\dagger(D_2)$. -/
theorem sDagger_strictMono {D₁ D₂ : ℕ} (hD₁ : 3 ≤ D₁) (hlt : D₁ < D₂) :
    sDagger D₁ < sDagger D₂ := by
  have hstep : ∀ D : ℕ, 3 ≤ D → sDagger D < sDagger (D + 1) := by
    intro D hD
    have h1 : sDagger D < totalSlotBound D := sDagger_strict_lt_totalSlotBound D hD
    have h2 : totalSlotBound D < (D + 1) * ((D + 1) + 2) * ((D + 1) + 1) ^ ((D + 1) - 3) := by
      unfold totalSlotBound
      have hexp : (D + 1) - 3 = D - 2 := by omega
      rw [hexp]
      have hmul : D * (D + 2) < (D + 1) * ((D + 1) + 2) := by nlinarith
      have hpow : (D + 1) ^ (D - 2) ≤ ((D + 1) + 1) ^ (D - 2) :=
        Nat.pow_le_pow_left (by omega) _
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hmul (pow_pos (by omega) _))
        (Nat.mul_le_mul_left _ hpow)
    have h3 : (D + 1) * ((D + 1) + 2) * ((D + 1) + 1) ^ ((D + 1) - 3) ≤ sDagger (D + 1) := by
      unfold sDagger
      have hn2 : ¬ D + 1 ≤ 2 := by omega
      have hn3 : ¬ D + 1 = 3 := by omega
      simp only [hn2, hn3, ↓reduceIte]
      exact le_max_left _ _
    exact lt_of_lt_of_le (lt_trans h1 h2) h3
  -- Induction on k where D₂ = D₁ + 1 + k.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, D₂ = D₁ + 1 + k := ⟨D₂ - D₁ - 1, by omega⟩
  subst hk
  induction k with
  | zero => exact hstep D₁ hD₁
  | succ k ih =>
    have heq : D₁ + 1 + (k + 1) = (D₁ + 1 + k) + 1 := by omega
    rw [heq]
    exact lt_trans (ih (by omega)) (hstep (D₁ + 1 + k) (by omega))

theorem sDagger_pos {D : ℕ} (hD : 1 ≤ D) : 0 < sDagger D := by
  unfold sDagger
  split_ifs with h2 h3
  · exact totalSlotBound_pos hD
  · norm_num
  · exact lt_of_lt_of_le (Nat.mul_pos (by nlinarith) (pow_pos (by omega) _)) (le_max_left _ _)

theorem etaDagger_strictAnti {D₁ D₂ : ℕ} (hD₁ : 3 ≤ D₁) (hlt : D₁ < D₂) :
    etaDagger D₂ < etaDagger D₁ := by
  unfold etaDagger
  have h1 : (0 : ℚ) < 2500 * (sDagger D₁ : ℚ) := by
    have := sDagger_pos (by omega : 1 ≤ D₁); positivity
  have h2 : (0 : ℚ) < 2500 * (sDagger D₂ : ℚ) := by
    have := sDagger_pos (by omega : 1 ≤ D₂); positivity
  rw [div_lt_div_iff₀ h2 h1]
  have hs : (sDagger D₁ : ℚ) < (sDagger D₂ : ℚ) := Nat.cast_lt.mpr (sDagger_strictMono hD₁ hlt)
  linarith

theorem etaDagger_anti {D₁ D₂ : ℕ} (hD₁ : 3 ≤ D₁) (hle : D₁ ≤ D₂) :
    etaDagger D₂ ≤ etaDagger D₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (etaDagger_strictAnti hD₁ hlt)

-- Pure-Nat recursive sum matching `Finset.Icc` with zero `Finset`/`Multiset` kernel reduction overhead.
private def natSumFrom (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => f a + natSumFrom f (a + 1) k

private theorem sum_Icc_eq_natSumFrom (f : ℕ → ℕ) (a b : ℕ) :
    ∑ x ∈ Finset.Icc a b, f x = natSumFrom f a (b + 1 - a) := by
  by_cases h : a ≤ b
  · have haux : ∀ (k : ℕ) (x : ℕ), ∑ y ∈ Finset.Icc x (x + k), f y = natSumFrom f x (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro x
        simp [natSumFrom]
      | succ k ih =>
        intro x
        have hins : Finset.Icc x (x + (k + 1)) = insert x (Finset.Icc (x + 1) (x + 1 + k)) := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (x + 1)]
        rfl
    have heq1 : b = a + (b - a) := by omega
    have heq2 : b + 1 - a = (b - a) + 1 := by omega
    rw [heq2]
    conv_lhs => rw [heq1]
    exact haux (b - a) a
  · have h0 : b + 1 - a = 0 := by omega
    have hemp : Finset.Icc a b = ∅ := by
      ext y; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [h0, natSumFrom, hemp, Finset.sum_empty]

private def chain4CountRec (D s₁ s₂ : ℕ) : ℕ :=
  natSumFrom (fun x₁ =>
    min (D + 1) (x₁ + 1) *
      natSumFrom (fun x₂ => min (D + 1) (2 * D - x₂)) (max s₂ x₁) (s₂ + D + 1 - max s₂ x₁))
    s₁ (D + 1)

private theorem chain4Count_eq_rec (D s₁ s₂ : ℕ) :
    chain4Count D s₁ s₂ = chain4CountRec D s₁ s₂ := by
  unfold chain4Count chain4CountRec
  rw [sum_Icc_eq_natSumFrom, show s₁ + D + 1 - s₁ = D + 1 by omega]
  have hfun : (fun x₁ => min (D + 1) (x₁ + 1) * ∑ x₂ ∈ Finset.Icc (max s₂ x₁) (s₂ + D), min (D + 1) (2 * D - x₂)) =
      (fun x₁ => min (D + 1) (x₁ + 1) *
        natSumFrom (fun x₂ => min (D + 1) (2 * D - x₂)) (max s₂ x₁) (s₂ + D + 1 - max s₂ x₁)) := by
    funext x₁; rw [sum_Icc_eq_natSumFrom]
  rw [hfun]

private theorem chain4_rec_check_4 : ∀ s₁ s₂ : Fin 4, s₁.val ≤ s₂.val → chain4CountRec 4 s₁.val s₂.val ≤ 221 := by decide
private theorem chain4_rec_check_5 : ∀ s₁ s₂ : Fin 5, s₁.val ≤ s₂.val → chain4CountRec 5 s₁.val s₂.val ≤ 472 := by decide
private theorem chain4_rec_check_6 : ∀ s₁ s₂ : Fin 6, s₁.val ≤ s₂.val → chain4CountRec 6 s₁.val s₂.val ≤ 876 := by decide
private theorem chain4_rec_check_7 : ∀ s₁ s₂ : Fin 7, s₁.val ≤ s₂.val → chain4CountRec 7 s₁.val s₂.val ≤ 1507 := by decide
private theorem chain4_rec_check_8 : ∀ s₁ s₂ : Fin 8, s₁.val ≤ s₂.val → chain4CountRec 8 s₁.val s₂.val ≤ 2457 := by decide
private theorem chain4_rec_check_9 : ∀ s₁ s₂ : Fin 9, s₁.val ≤ s₂.val → chain4CountRec 9 s₁.val s₂.val ≤ 3764 := by decide
private theorem chain4_rec_check_10 : ∀ s₁ s₂ : Fin 10, s₁.val ≤ s₂.val → chain4CountRec 10 s₁.val s₂.val ≤ 5518 := by decide

theorem chainGapBound_four_4 : chainGapBound 4 4 ≤ 221 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_4 s₁ s₂ h
theorem chainGapBound_four_5 : chainGapBound 5 4 ≤ 472 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_5 s₁ s₂ h
theorem chainGapBound_four_6 : chainGapBound 6 4 ≤ 876 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_6 s₁ s₂ h
theorem chainGapBound_four_7 : chainGapBound 7 4 ≤ 1507 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_7 s₁ s₂ h
theorem chainGapBound_four_8 : chainGapBound 8 4 ≤ 2457 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_8 s₁ s₂ h
theorem chainGapBound_four_9 : chainGapBound 9 4 ≤ 3764 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_9 s₁ s₂ h
theorem chainGapBound_four_10_le : chainGapBound 10 4 ≤ 5518 :=
  chainGapBound_four_le_of_check (by decide) fun s₁ s₂ h => by rw [chain4Count_eq_rec]; exact chain4_rec_check_10 s₁ s₂ h
theorem chainGapBound_four_10_ge : 5518 ≤ chainGapBound 10 4 := by
  have h := chain4Count_le_chainGapBound_four (D := 10) (s₁ := 2) (s₂ := 6) (by decide) (by decide) (by decide) (by decide)
  have hv : chain4Count 10 2 6 = 5518 := by rw [chain4Count_eq_rec]; decide
  omega

/-- Helper reducing `turanChainBound D m` upper check to the cap-4 evaluator `m3`, `m4`. -/
private def sDaggerCap4Val (D m3 m4 m : ℕ) : ℕ :=
  let h := turanChainLen D m
  let ch := if h ≤ 1 then D + 1
            else if h = 2 then D * (D + 2)
            else if h = 3 then m3
            else m4
  let hc := min h 4
  min (karamataBound D m) (ch * (D + 1) ^ (D - hc))

private theorem turanChainBound_le_cap4 (D m3 m4 m : ℕ) (hD : 4 ≤ D)
    (hm3 : chainGapBound D 3 = m3) (hm4 : chainGapBound D 4 ≤ m4)
    (hm : m ≤ D * (D - 1) / 2) :
    min (karamataBound D m) (turanChainBound D m) ≤ sDaggerCap4Val D m3 m4 m := by
  apply min_le_min_left
  unfold turanChainBound
  have hh_le_D : turanChainLen D m ≤ D := by
    unfold turanChainLen
    have hlt : (D * D + D + 2 * m - 1) / (D + 2 * m) < D + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < D + 2 * m)).mpr (by
        have h1 : D * D + D + 2 * m - 1 < D * D + D + 2 * m := by omega
        have h2 : D * D + D + 2 * m ≤ (D + 1) * (D + 2 * m) := by nlinarith
        omega)
    omega
  have hh_pos : 1 ≤ turanChainLen D m := by
    unfold turanChainLen
    rw [Nat.le_div_iff_mul_le (by omega : 0 < D + 2 * m)]
    have hDD : 1 ≤ D * D := by nlinarith
    omega
  set h := turanChainLen D m
  by_cases h1 : h ≤ 1
  · have heq : h = 1 := by omega
    rw [heq]
    have hc1 : chainGapBound D 1 ≤ D + 1 := by
      refine Finset.sup_le fun s _ => ?_
      unfold chainTupleCount
      have hle : (Finset.univ.filter (fun x : Fin 1 → Fin (2 * D) =>
          (∀ i j : Fin 1, i ≤ j → (x i).val ≤ (x j).val) ∧
          (∀ i : Fin 1, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))).card ≤
          (Finset.Icc (s 0).val ((s 0).val + D)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x 0).val)
          (fun x hx => by
            rw [Finset.mem_coe, Finset.mem_filter] at hx
            rw [Finset.mem_coe, Finset.mem_Icc]; exact hx.2.2 0)
          (fun a _ b _ heq => by funext i; fin_cases i; exact Fin.ext heq)
      rw [Nat.card_Icc] at hle; omega
    simp only [show (1 : ℕ) ≤ 1 by decide, ↓reduceIte, show min 1 4 = 1 by decide]
    exact Nat.mul_le_mul_right _ hc1
  · by_cases h2 : h = 2
    · rw [h2]
      simp only [show ¬ (2 ≤ 1) by decide, ↓reduceIte, show min 2 4 = 2 by decide]
      exact Nat.mul_le_mul_right _ (chainGapBound_two_le D (by omega))
    · by_cases h3 : h = 3
      · rw [h3]
        simp only [show ¬ (3 ≤ 1) by decide, show ¬ (3 = 2) by decide, ↓reduceIte,
          show min 3 4 = 3 by decide, hm3]
        exact le_refl _
      · have hge4 : 4 ≤ h := by omega
        have hmin4 : min h 4 = 4 := min_eq_right hge4
        simp only [h1, h2, h3, ↓reduceIte, hmin4]
        calc chainGapBound D h * (D + 1) ^ (D - h)
            ≤ chainGapBound D 4 * (D + 1) ^ (D - 4) :=
              chainGapBound_mul_pow_anti (by omega) hge4 hh_le_D
          _ ≤ m4 * (D + 1) ^ (D - 4) := Nat.mul_le_mul_right _ hm4

private theorem cap4_check_7 : ∀ m : Fin 22, sDaggerCap4Val 7 352 1507 m.val ≤ 1075648 := by decide
private theorem cap4_check_8 : ∀ m : Fin 29, sDaggerCap4Val 8 504 2457 m.val ≤ 18874368 := by decide
private theorem cap4_check_9 : ∀ m : Fin 37, sDaggerCap4Val 9 700 3764 m.val ≤ 387420489 := by decide
private theorem cap4_check_10 : ∀ m : Fin 46, sDaggerCap4Val 10 935 5518 m.val ≤ 9775473598 := by decide

private theorem sDagger_eq_of_ge_four {D : ℕ} (hD : 4 ≤ D) :
    sDagger D = max (D * (D + 2) * (D + 1) ^ (D - 3))
      ((Finset.range (D * (D - 1) / 2 + 1)).sup
        (fun m => min (karamataBound D m) (turanChainBound D m))) := by
  unfold sDagger
  have h1 : ¬ D ≤ 2 := by omega
  have h2 : ¬ D = 3 := by omega
  simp only [h1, h2, ↓reduceIte]

private theorem karamataBound_eq {D m q r : ℕ} (hq : m / D = q) (hr : m % D = r) :
    karamataBound D m = (D + 1 - q) ^ (D - r) * (D - q) ^ r := by
  unfold karamataBound; rw [hq, hr]

private theorem turanChainBound_eq_of_len {D m h c : ℕ}
    (hh : turanChainLen D m = h) (hc : chainGapBound D h = c) :
    turanChainBound D m = c * (D + 1) ^ (D - h) := by
  unfold turanChainBound; rw [hh, hc]

private theorem sDagger_eq_of_cert {D m3 m4 N B mWit : ℕ}
    (hD : 4 ≤ D) (hm3 : chainGapBound D 3 = m3) (hm4 : chainGapBound D 4 ≤ m4)
    (hN : D * (D - 1) / 2 + 1 = N)
    (hleft : D * (D + 2) * (D + 1) ^ (D - 3) ≤ B)
    (hcap : ∀ m : Fin N, sDaggerCap4Val D m3 m4 m.val ≤ B)
    (hmWit_lt : mWit < N)
    (hkar_ge : B ≤ karamataBound D mWit)
    (htur_ge : B ≤ turanChainBound D mWit) :
    sDagger D = B := by
  rw [sDagger_eq_of_ge_four hD]
  apply le_antisymm
  · refine max_le hleft (Finset.sup_le fun m hm => ?_)
    have hlt_raw : m < D * (D - 1) / 2 + 1 := Finset.mem_range.mp hm
    have hlt : m < N := hN ▸ hlt_raw
    exact le_trans (turanChainBound_le_cap4 D m3 m4 m hD hm3 hm4 (by omega)) (hcap ⟨m, hlt⟩)
  · refine le_trans ?_ (le_max_right _ _)
    have hmem : mWit ∈ Finset.range (D * (D - 1) / 2 + 1) :=
      Finset.mem_range.mpr (hN.symm ▸ hmWit_lt)
    refine le_trans ?_ (Finset.le_sup (f := fun m => min (karamataBound D m) (turanChainBound D m)) hmem)
    exact le_min hkar_ge htur_ge

theorem sDagger_three : sDagger 3 = 42 := by unfold sDagger; norm_num

/-- Exact evaluation $S^\dagger(7) = 1{,}075{,}648$ (attained at $m = 5, h = 3$, improving
$2{,}064{,}384$ by exact factor $4608/2401$). -/
theorem sDagger_seven : sDagger 7 = 1075648 := by
  have hm3 : chainGapBound 7 3 = 352 := by rw [chainGapBound_three 7 (by decide)]; decide
  exact sDagger_eq_of_cert (D := 7) (m3 := 352) (m4 := 1507) (N := 22) (B := 1075648) (mWit := 5)
    (by decide) hm3 chainGapBound_four_7 (by decide) (by decide) cap4_check_7 (by decide)
    (by rw [karamataBound_eq (D := 7) (m := 5) (q := 0) (r := 5) (by decide) (by decide)]; decide)
    (by rw [turanChainBound_eq_of_len (D := 7) (m := 5) (h := 3) (c := 352)
          (by unfold turanChainLen; decide) hm3]; decide)

theorem sDagger_eight : sDagger 8 = 18874368 := by
  have hm3 : chainGapBound 8 3 = 504 := by rw [chainGapBound_three 8 (by decide)]; decide
  exact sDagger_eq_of_cert (D := 8) (m3 := 504) (m4 := 2457) (N := 29) (B := 18874368) (mWit := 7)
    (by decide) hm3 chainGapBound_four_8 (by decide) (by decide) cap4_check_8 (by decide)
    (by rw [karamataBound_eq (D := 8) (m := 7) (q := 0) (r := 7) (by decide) (by decide)]; decide)
    (by rw [turanChainBound_eq_of_len (D := 8) (m := 7) (h := 3) (c := 504)
          (by unfold turanChainLen; decide) hm3]; decide)

theorem sDagger_nine : sDagger 9 = 387420489 := by
  have hm3 : chainGapBound 9 3 = 700 := by rw [chainGapBound_three 9 (by decide)]; decide
  exact sDagger_eq_of_cert (D := 9) (m3 := 700) (m4 := 3764) (N := 37) (B := 387420489) (mWit := 9)
    (by decide) hm3 chainGapBound_four_9 (by decide) (by decide) cap4_check_9 (by decide)
    (by rw [karamataBound_eq (D := 9) (m := 9) (q := 1) (r := 0) (by decide) (by decide)]; decide)
    (by rw [turanChainBound_eq_of_len (D := 9) (m := 9) (h := 3) (c := 700)
          (by unfold turanChainLen; decide) hm3]; decide)

theorem sDagger_ten : sDagger 10 = 9775473598 := by
  have hm3 : chainGapBound 10 3 = 935 := by rw [chainGapBound_three 10 (by decide)]; decide
  have hm4 : chainGapBound 10 4 = 5518 := le_antisymm chainGapBound_four_10_le chainGapBound_four_10_ge
  exact sDagger_eq_of_cert (D := 10) (m3 := 935) (m4 := 5518) (N := 46) (B := 9775473598) (mWit := 10)
    (by decide) hm3 chainGapBound_four_10_le (by decide) (by decide) cap4_check_10 (by decide)
    (by rw [karamataBound_eq (D := 10) (m := 10) (q := 1) (r := 0) (by decide) (by decide)]; decide)
    (by rw [turanChainBound_eq_of_len (D := 10) (m := 10) (h := 4) (c := 5518)
          (by unfold turanChainLen; decide) hm4]; decide)

/-- Exact ratio $S^\star(7) / S^\dagger(7) = 4608 / 2401$ and exact evaluation
$\eta_7^\dagger = \frac{309}{2{,}689{,}120{,}000}$ with
$\lfloor \eta_7^\dagger / \eta_7^{\mathrm{ACPP}} \rfloor = 6{,}511{,}622{,}731{,}034{,}927$. -/
theorem etaDagger_seven_ratios :
    (totalSlotBound 7 : ℚ) / (sDagger 7 : ℚ) = 4608 / 2401 ∧
    etaDagger 7 = 309 / 2689120000 ∧
    (6511622731034927 : ℚ) < etaDagger 7 / etaACPP 7 ∧
    etaDagger 7 / etaACPP 7 < 6511622731034928 := by
  unfold etaDagger
  rw [totalSlotBound_seven, sDagger_seven, etaACPP_seven]
  norm_num

/-- **Theorem 7(1) Scalar Five-Branch $D \ge 7$ Tightened Envelope (`acpp_sharpened_eta_dagger_bound`)**:
For every $D \ge 7$ and every real $\delta$ satisfying the scalar premise `Theorem11CaseDagger D δ`
with $r_D^\dagger = 1 / S^\dagger(D)$, proves $C_{\mathrm{BFT}} + \eta_D^\dagger < \delta$.
For the conditional finite-poset application under $\pi(P) \le D$ and
`1 / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P`, see `acpp_small_range_poset_bridge`. -/
theorem acpp_sharpened_eta_dagger_bound (D : ℕ) (hD : 7 ≤ D) (δ : ℝ)
    (hbranch : Theorem11CaseDagger D δ) :
    cBFT + (etaDagger D : ℝ) < δ := by
  have hc_hi : cBFT < (cBFTHi : ℝ) := cBFT_rat_bracket.2
  have hc_num : (cBFTHi : ℝ) < (2764 / 10000 : ℝ) := by unfold cBFTHi sqrt5Lo; norm_num
  have heta7_q : etaDagger D ≤ 309 / 2689120000 := by
    have h1 := etaDagger_anti (by decide : 3 ≤ 7) hD
    rw [etaDagger_seven_ratios.2.1] at h1
    exact h1
  have heta7_r : (etaDagger D : ℝ) ≤ (309 / 2689120000 : ℝ) := by
    have h1 : (etaDagger D : ℝ) ≤ ((309 / 2689120000 : ℚ) : ℝ) := Rat.cast_mono heta7_q
    push_cast at h1; exact h1
  rcases hbranch with hA | hB | hC | ⟨R, S, hR_lo, hR_hi, hS_hi, hquad, hδ⟩ | ⟨M, hM, hδ⟩
  · linarith
  · linarith
  · linarith
  · -- Case D non-rigid: same quadratic envelope as caseD_quadratic_envelope_rat with etaDagger D ≤ 309/2689120000!
    have hrpos : 0 < rDagger D := by
      unfold rDagger
      have : (0 : ℚ) < (sDagger D : ℚ) := Nat.cast_pos.mpr (sDagger_pos (by omega))
      positivity
    have hR_pos_strict : 0 < R := lt_of_lt_of_le hrpos hR_lo
    have hR_pos : 0 ≤ R := le_of_lt hR_pos_strict
    have heta_pos : 0 < etaDagger D := by
      unfold etaDagger
      have : (0 : ℚ) < (sDagger D : ℚ) := Nat.cast_pos.mpr (sDagger_pos (by omega))
      positivity
    have hexc : ExceedsCBFTPlusRat (S / 2) (etaDagger D) := by
      unfold caseDQuad at hquad
      have hS_gt_s0 : (276393 / 500000 : ℚ) < S := by
        by_contra hle_not
        have hle : S ≤ 276393 / 500000 := le_of_not_gt hle_not
        let s0 : ℚ := 276393 / 500000
        have hq_s0 : 0 < 5 * s0 ^ 2 - 10 * s0 + 4 := by norm_num [s0]
        have hR_term : 0 ≤ R * (2 * s0 - R) := mul_nonneg hR_pos (by dsimp [s0]; linarith only [hR_hi])
        have hdiff : 5 * s0 ^ 2 - 2 * (5 - R) * s0 + (4 - R ^ 2) ≤
            5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2) := by
          have hid_s : (5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)) -
              (5 * s0 ^ 2 - 2 * (5 - R) * s0 + (4 - R ^ 2)) =
              (s0 - S) * (2 * (5 - R) - 5 * (S + s0)) := by ring
          have hf1 : 0 ≤ s0 - S := by dsimp [s0]; linarith only [hle]
          have hf2 : 0 ≤ 2 * (5 - R) - 5 * (S + s0) := by dsimp [s0]; linarith only [hle, hR_hi]
          linarith [mul_nonneg hf1 hf2]
        have hsum_id : 5 * s0 ^ 2 - 2 * (5 - R) * s0 + (4 - R ^ 2) =
            (5 * s0 ^ 2 - 10 * s0 + 4) + R * (2 * s0 - R) := by ring
        linarith only [hq_s0, hR_term, hdiff, hsum_id, hquad]
      by_cases hR_cut : R ≤ 1 / 50000
      · right
        have heta_eq : etaDagger D = (309 / 2500 : ℚ) * rDagger D := by
          unfold etaDagger rDagger; ring
        have heta_le_R : etaDagger D ≤ (309 / 2500 : ℚ) * R := by
          rw [heta_eq]; exact mul_le_mul_of_nonneg_left hR_lo (by norm_num)
        refine ⟨by linarith only [hS_hi, heta_pos], ?_⟩
        have hid : (5 - 10 * (S / 2 - etaDagger D)) ^ 2 - 5 =
            5 * (5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)) +
            (5 * R ^ 2 - 10 * R * S + 20 * etaDagger D * (5 - 5 * S) + 100 * etaDagger D ^ 2) := by ring
        have h5S_pos : 0 < 5 - 5 * S := by linarith only [hS_hi]
        have h5S_lt : 5 - 5 * S ≤ 5 - 5 * (276393 / 500000 : ℚ) := by linarith only [hS_gt_s0]
        have hterm1 : 20 * etaDagger D * (5 - 5 * S) ≤
            20 * ((309 / 2500 : ℚ) * R) * (5 - 5 * (276393 / 500000 : ℚ)) := by
          have hm := mul_le_mul heta_le_R h5S_lt (le_of_lt h5S_pos) (by positivity)
          linarith only [hm]
        have hterm2 : 100 * etaDagger D ^ 2 ≤ 100 * (309 / 2500 : ℚ) ^ 2 * R ^ 2 := by
          have hsq := pow_le_pow_left₀ (le_of_lt heta_pos) heta_le_R 2
          calc 100 * etaDagger D ^ 2
              ≤ 100 * ((309 / 2500 : ℚ) * R) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = 100 * (309 / 2500 : ℚ) ^ 2 * R ^ 2 := by ring
        have hRS_lt : 10 * R * (276393 / 500000 : ℚ) < 10 * R * S :=
          mul_lt_mul_of_pos_left hS_gt_s0 (by positivity)
        have hbr : (5 + 100 * (309 / 2500 : ℚ) ^ 2) * R -
            10 * (276393 / 500000 : ℚ) +
            20 * (309 / 2500 : ℚ) * (5 - 5 * (276393 / 500000 : ℚ)) < 0 := by
          linarith only [hR_cut]
        have hcoeff := mul_neg_of_pos_of_neg hR_pos_strict hbr
        have hcoeff_exp : R * ((5 + 100 * (309 / 2500 : ℚ) ^ 2) * R -
            10 * (276393 / 500000 : ℚ) +
            20 * (309 / 2500 : ℚ) * (5 - 5 * (276393 / 500000 : ℚ))) =
            5 * R ^ 2 - 10 * R * (276393 / 500000 : ℚ) +
            20 * ((309 / 2500 : ℚ) * R) * (5 - 5 * (276393 / 500000 : ℚ)) +
            100 * (309 / 2500 : ℚ) ^ 2 * R ^ 2 := by ring
        linarith only [hid, hquad, hterm1, hterm2, hRS_lt, hcoeff, hcoeff_exp]
      · have hR_gt_cut : (1 / 50000 : ℚ) < R := lt_of_not_ge hR_cut
        right
        let s1 : ℚ := 55279 / 100000
        have hS_gt_s1 : s1 < S := by
          by_contra hle_not
          have hle : S ≤ s1 := le_of_not_gt hle_not
          have h_end1 : 0 < 5 * s1 ^ 2 - 2 * (5 - (1 / 50000 : ℚ)) * s1 + (4 - (1 / 50000 : ℚ) ^ 2) := by
            norm_num [s1]
          have h_end2 : 0 < 5 * s1 ^ 2 - 2 * (5 - 1) * s1 + (4 - 1 ^ 2) := by norm_num [s1]
          have h_conc : 0 < 5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2) := by
            have hid_r : 5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2) =
                (5 * s1 ^ 2 - 2 * (5 - (1 / 50000 : ℚ)) * s1 + (4 - (1 / 50000 : ℚ) ^ 2)) *
                  ((1 - R) / (1 - (1 / 50000 : ℚ))) +
                (5 * s1 ^ 2 - 2 * (5 - 1) * s1 + (4 - 1 ^ 2)) *
                  ((R - (1 / 50000 : ℚ)) / (1 - (1 / 50000 : ℚ))) +
                (R - (1 / 50000 : ℚ)) * (1 - R) := by ring
            have hw1 : 0 ≤ (1 - R) / (1 - (1 / 50000 : ℚ)) := div_nonneg (by linarith only [hR_hi]) (by norm_num)
            have hw2 : 0 < (R - (1 / 50000 : ℚ)) / (1 - (1 / 50000 : ℚ)) := div_pos (by linarith only [hR_gt_cut]) (by norm_num)
            have hw3 : 0 ≤ (R - (1 / 50000 : ℚ)) * (1 - R) := mul_nonneg (by linarith only [hR_gt_cut]) (by linarith only [hR_hi])
            rw [hid_r]
            exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt h_end1) hw1) (mul_pos h_end2 hw2)) hw3
          have hdiff : 5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2) ≤
              5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2) := by
            have hid_s : (5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)) -
                (5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2)) =
                (s1 - S) * (2 * (5 - R) - 5 * (S + s1)) := by ring
            have hf1 : 0 ≤ s1 - S := by linarith only [hle]
            have hf2 : 0 ≤ 2 * (5 - R) - 5 * (S + s1) := by dsimp [s1] at hle ⊢; linarith only [hle, hR_hi]
            linarith only [hid_s, mul_nonneg hf1 hf2]
          linarith only [h_conc, hdiff, hquad]
        have hw_pos : 0 < 5 - 10 * (S / 2 - etaDagger D) := by linarith only [hS_hi, heta_pos]
        have hw_lt : 5 - 10 * (S / 2 - etaDagger D) < sqrt5Lo := by
          unfold sqrt5Lo; dsimp [s1] at hS_gt_s1; linarith only [hS_gt_s1, heta7_q]
        have hsq_lo : sqrt5Lo ^ 2 < 5 := by unfold sqrt5Lo; norm_num
        exact ⟨hw_pos, lt_trans (pow_lt_pow_left₀ hw_lt (le_of_lt hw_pos) (by decide)) hsq_lo⟩
    have hr := exceedsCBFTPlusRat_imp_real hexc (by linarith only [heta7_q])
    have hr' : cBFT + (etaDagger D : ℝ) < (S : ℝ) / 2 := by simpa using hr
    exact lt_of_lt_of_le hr' hδ
  · -- Rigid branch: 6 * 309 * (D + 1) < 2500 * sDagger D for all D ≥ 7!
    have hslot_gt : 6 * 309 * (D + 1) < 2500 * sDagger D := by
      have hdm1 : D * (D + 2) * (D + 1) ^ (D - 3) ≤ sDagger D := by
        unfold sDagger
        have hn2 : ¬ D ≤ 2 := by omega
        have hn3 : ¬ D = 3 := by omega
        simp only [hn2, hn3, ↓reduceIte]
        exact le_max_left _ _
      have hpow : D + 1 ≤ (D + 1) ^ (D - 3) := by
        calc D + 1 = (D + 1) ^ 1 := (pow_one _).symm
          _ ≤ (D + 1) ^ (D - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      have hbase : 6 * 309 < 2500 * (D * (D + 2)) := by nlinarith
      calc 6 * 309 * (D + 1)
          < 2500 * (D * (D + 2)) * (D + 1) := Nat.mul_lt_mul_of_pos_right hbase (by omega)
        _ ≤ 2500 * (D * (D + 2)) * (D + 1) ^ (D - 3) := Nat.mul_le_mul_left _ hpow
        _ = 2500 * (D * (D + 2) * (D + 1) ^ (D - 3)) := by ring
        _ ≤ 2500 * sDagger D := Nat.mul_le_mul_left 2500 hdm1
    have heta_lt_rigid : etaDagger D < (1 : ℚ) / (6 * (D + 1 : ℚ)) := by
      unfold etaDagger
      have hp1 : (0 : ℚ) < 2500 * (sDagger D : ℚ) := by
        have := sDagger_pos (by omega : 1 ≤ D); positivity
      have hp2 : (0 : ℚ) < 6 * (D + 1 : ℚ) := by positivity
      rw [div_lt_div_iff₀ hp1 hp2]
      have hcast : ((6 * 309 * (D + 1) : ℕ) : ℚ) < ((2500 * sDagger D : ℕ) : ℚ) :=
        Nat.cast_lt.mpr hslot_gt
      push_cast at hcast; linarith
    have heta_lt_M : (etaDagger D : ℝ) < (M : ℝ) / 6 := by
      have hdiv : (1 : ℚ) / (6 * (D + 1 : ℚ)) = ((1 : ℚ) / (D + 1 : ℚ)) / 6 := by
        rw [div_div, mul_comm]
      rw [hdiv] at heta_lt_rigid
      have hq : etaDagger D < M / 6 := by linarith
      have h1 : (etaDagger D : ℝ) < ((M / 6 : ℚ) : ℝ) := Rat.cast_strictMono hq
      push_cast at h1; exact h1
    linarith


end TightenedBoundsSection

end PosetBalance
