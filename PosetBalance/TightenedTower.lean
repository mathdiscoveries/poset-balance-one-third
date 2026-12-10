/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.TightenedTowerSlotBound
public import PosetBalance.TightenedTowerBounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Tightened Canopy Certificates and $2^{-2^{2^{66}}}$ Three-Level Tower

Re-exports `TightenedTowerKaramata`, `TightenedTowerChainGap`, `TightenedTowerSlotBound`,
and `TightenedTowerBounds`, and proves `weighted_telescoping_antichain_sum`,
`K_dagger_thresholds_exact_ceil`, `tightened_canopy_certificates`, and
`eps_dagger_three_level_tower`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section WeightedTelescopingAndCanopy

/-- **Weighted Telescoping Antichain Identity (Theorem 7(2) / Sharpened ACPP Prop. 6.2)**:
For any integer $b \ge 2$ and any real weights $a : \mathrm{Fin}\,b \to \mathbb{R}$,
$$\frac{b - 1}{b} \sum_{i = 0}^{b - 1} a_i \;\le\; \sum_{i = 0}^{b - 2} \max(a_i, a_{i + 1}).$$ -/
theorem weighted_telescoping_antichain_sum {b : ℕ} (hb : 2 ≤ b) (a : Fin b → ℝ) :
    ((b - 1 : ℕ) : ℝ) / (b : ℝ) * (∑ i : Fin b, a i) ≤
      ∑ i : Fin (b - 1),
        max (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le b 1)⟩)
            (a ⟨i.val + 1,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 1)
                (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ i : Fin (b - 1),
      (1 - ((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val, by omega⟩ +
      (((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val + 1, by omega⟩ ≤
      max (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) := by
    intro i
    have hθ_lo : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / (b : ℝ) := by positivity
    have hθ_hi : ((i.val + 1 : ℕ) : ℝ) / (b : ℝ) ≤ 1 := by
      rw [div_le_one hb_pos]
      exact_mod_cast (by have := i.isLt; omega : i.val + 1 ≤ b)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩)) (by linarith : 0 ≤ 1 - ((i.val + 1 : ℕ) : ℝ) / (b : ℝ))
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩)) hθ_lo
    linarith
  have htelescope :
      ∑ i : Fin (b - 1),
        ((1 - ((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val, by omega⟩ +
         (((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val + 1, by omega⟩) =
      ((b - 1 : ℕ) : ℝ) / (b : ℝ) * (∑ i : Fin b, a i) := by
    rw [Finset.sum_add_distrib]
    -- Re-index both sums over Fin b (the first misses b - 1 with coeff 0, the second misses 0 with coeff 0)!
    have hsum1 :
        ∑ i : Fin (b - 1), (1 - ((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val, by omega⟩ =
        ∑ k : Fin b, (1 - ((k.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a k := by
      have hlast_zero : (1 - (((b - 1) + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨b - 1, by omega⟩ = 0 := by
        have hbb : (b - 1) + 1 = b := by omega
        rw [hbb, div_self (ne_of_gt hb_pos)]; ring
      have herase := Finset.add_sum_erase Finset.univ
        (fun k : Fin b => (1 - ((k.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a k)
        (Finset.mem_univ (⟨b - 1, by omega⟩ : Fin b))
      rw [hlast_zero, zero_add] at herase
      rw [← herase]
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩)
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
          have hval : i.val = b - 1 := congrArg Fin.val h
          have := i.isLt; omega, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := b)) h))
        (fun k hk => by
          have hne := (Finset.mem_erase.mp hk).1
          have hlt : k.val < b - 1 := by
            have := k.isLt
            have hne' : k.val ≠ b - 1 := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hsum2 :
        ∑ i : Fin (b - 1), (((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val + 1, by omega⟩ =
        ∑ k : Fin b, ((k.val : ℝ) / (b : ℝ)) * a k := by
      have hzero : ((0 : ℝ) / (b : ℝ)) * a ⟨0, by omega⟩ = 0 := by ring
      have herase := Finset.add_sum_erase Finset.univ
        (fun k : Fin b => ((k.val : ℝ) / (b : ℝ)) * a k)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin b))
      dsimp at herase
      rw [Nat.cast_zero, hzero, zero_add] at herase
      rw [← herase]
      refine Finset.sum_bij (fun i _ => ⟨i.val + 1, by omega⟩)
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
          have hval : i.val + 1 = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk => by
          have hne := (Finset.mem_erase.mp hk).1
          have hpos : 1 ≤ k.val := by
            have hne' : k.val ≠ 0 := fun h => hne (Fin.ext h)
            omega
          exact ⟨⟨k.val - 1, by have := k.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun _ _ => by simp)
    rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    rw [hb1]
    have hne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
    push_cast
    field_simp
    ring
  calc ((b - 1 : ℕ) : ℝ) / (b : ℝ) * (∑ i : Fin b, a i)
      = ∑ i : Fin (b - 1),
          ((1 - ((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val, by omega⟩ +
           (((i.val + 1 : ℕ) : ℝ) / (b : ℝ)) * a ⟨i.val + 1, by omega⟩) := htelescope.symm
    _ ≤ ∑ i : Fin (b - 1), max (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) :=
        Finset.sum_le_sum fun i _ => hterm i

/-- Adjacent-pair existence corollary of `weighted_telescoping_antichain_sum`:
if $h_0 \le \dots \le h_{b - 1}$ has nonnegative span $H = h_{b - 1} - h_0 \ge 0$ and
$\sum a_i \ge b^2 / 2$ with $a_i > 0$, some adjacent pair satisfies
$(h_{j + 1} - h_j) / \max(a_j, a_{j + 1}) \le \frac{2 H}{b(b - 1)}$. -/
theorem exists_adjacent_antichain_pair_bound {b : ℕ} (hb : 2 ≤ b)
    (h a : Fin b → ℝ) (hspan_nn : h ⟨0, by omega⟩ ≤ h ⟨b - 1, by omega⟩)
    (ha_pos : ∀ i, 0 < a i)
    (ha_sum : (b : ℝ) ^ 2 / 2 ≤ ∑ i : Fin b, a i) :
    ∃ j : Fin (b - 1),
      (h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩) /
        max (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩) ≤
      2 * (h ⟨b - 1, by omega⟩ - h ⟨0, by omega⟩) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmax_sum : (b : ℝ) * ((b - 1 : ℕ) : ℝ) / 2 ≤
      ∑ j : Fin (b - 1), max (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩) := by
    have ht := weighted_telescoping_antichain_sum hb a
    have hmul : ((b - 1 : ℕ) : ℝ) / (b : ℝ) * ((b : ℝ) ^ 2 / 2) ≤
        ((b - 1 : ℕ) : ℝ) / (b : ℝ) * (∑ i : Fin b, a i) :=
      mul_le_mul_of_nonneg_left ha_sum (div_nonneg (le_of_lt hb1_pos) (le_of_lt hb_pos))
    have hsimp : ((b - 1 : ℕ) : ℝ) / (b : ℝ) * ((b : ℝ) ^ 2 / 2) =
        (b : ℝ) * ((b - 1 : ℕ) : ℝ) / 2 := by
      have hne : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
      field_simp
    linarith
  have hspan : ∑ j : Fin (b - 1), (h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩) =
      h ⟨b - 1, by omega⟩ - h ⟨0, by omega⟩ := by
    have hgen : ∀ (m : ℕ) (hm : m < b),
        ∑ j : Fin m, (h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩) =
        h ⟨m, hm⟩ - h ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        ring
    exact hgen (b - 1) (by omega)
  by_contra hnot
  push Not at hnot
  let C := 2 * (h ⟨b - 1, by omega⟩ - h ⟨0, by omega⟩) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (by linarith) (mul_nonneg (le_of_lt hb_pos) (le_of_lt hb1_pos))
  have hgt_term : ∀ j : Fin (b - 1),
      C * max (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩) <
      h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩ := by
    intro j
    have hm_pos : 0 < max (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩) :=
      lt_of_lt_of_le (ha_pos _) (le_max_left _ _)
    exact (lt_div_iff₀ hm_pos).mp (hnot j)
  have hne_fin : (Finset.univ : Finset (Fin (b - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ j : Fin (b - 1), C * max (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩) <
      ∑ j : Fin (b - 1), (h ⟨j.val + 1, by omega⟩ - h ⟨j.val, by omega⟩) :=
    Finset.sum_lt_sum_of_nonempty hne_fin fun j _ => hgt_term j
  rw [← Finset.mul_sum, hspan] at hsum_lt
  have hC_ge : C * ((b : ℝ) * ((b - 1 : ℕ) : ℝ) / 2) = h ⟨b - 1, by omega⟩ - h ⟨0, by omega⟩ := by
    dsimp [C]
    have h1 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
    have h2 : ((b - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hb1_pos
    field_simp
  have hmul_le := mul_le_mul_of_nonneg_left hmax_sum hC_nn
  linarith

/-- Exact `ℝ` ceiling characterization of the three tightened large-width thresholds
$K_{1/3}^\dagger = 98{,}470{,}091{,}648$, $K_{\mathrm{BFT}}^\dagger = 1{,}569{,}398{,}780$,
and $K_{\mathrm{BFT}}^{\dagger, 10^{-5}} = 1{,}473{,}102{,}812$. -/
theorem K_dagger_thresholds_exact_ceil :
    ((K_one_third_dagger - 1 : ℕ) : ℝ) < 2 * Real.sqrt 3 * (982000000 : ℝ) / (17273 / 500000 : ℝ) ∧
    2 * Real.sqrt 3 * (982000000 : ℝ) / (17273 / 500000 : ℝ) ≤ (K_one_third_dagger : ℝ) ∧
    ((K_BFT_dagger - 1 : ℕ) : ℝ) < 2 * Real.sqrt 3 * (40800000 : ℝ) / (90057 / 1000000 : ℝ) ∧
    2 * Real.sqrt 3 * (40800000 : ℝ) / (90057 / 1000000 : ℝ) ≤ (K_BFT_dagger : ℝ) ∧
    ((K_BFT_dagger_1e5 - 1 : ℕ) : ℝ) < 2 * Real.sqrt 3 * (38900000 : ℝ) / (22869 / 250000 : ℝ) ∧
    2 * Real.sqrt 3 * (38900000 : ℝ) / (22869 / 250000 : ℝ) ≤ (K_BFT_dagger_1e5 : ℝ) := by
  rcases sqrt3_rat_bracket with ⟨hlo, hhi⟩
  have hlo' : (1732050807568877 / 1000000000000000 : ℝ) < Real.sqrt 3 := by
    unfold sqrt3Lo at hlo; push_cast at hlo; exact hlo
  have hhi' : Real.sqrt 3 < (1732050807568878 / 1000000000000000 : ℝ) := by
    unfold sqrt3Hi at hhi; push_cast at hhi; exact hhi
  unfold K_one_third_dagger K_BFT_dagger K_BFT_dagger_1e5
  norm_num at *
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Degree-5 Taylor upper bound on `Real.exp u` for `0 ≤ u ≤ 1`. -/
private theorem exp_le_taylor5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 100 := by
  have hb := Real.exp_bound' hu0 hu1 (n := 5) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

/-- Degree-4 Taylor lower bound on `Real.exp u` for `0 ≤ u`. -/
private theorem taylor4_le_exp {u : ℝ} (hu0 : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
  have hb := Real.sum_le_exp_of_nonneg hu0 5
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

/-- 7-step squaring upper bound for `Real.exp x = (Real.exp (x / 128)) ^ 128`. -/
private theorem exp_le_of_sq7 {x r0 r1 r2 r3 r4 r5 r6 r7 : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x / 128 ≤ 1)
    (h0 : 1 + (x / 128) + (x / 128) ^ 2 / 2 + (x / 128) ^ 3 / 6 + (x / 128) ^ 4 / 24 + (x / 128) ^ 5 / 100 ≤ r0)
    (h1 : r0 ^ 2 ≤ r1) (h2 : r1 ^ 2 ≤ r2) (h3 : r2 ^ 2 ≤ r3) (h4 : r3 ^ 2 ≤ r4)
    (h5 : r4 ^ 2 ≤ r5) (h6 : r5 ^ 2 ≤ r6) (h7 : r6 ^ 2 ≤ r7) :
    Real.exp x ≤ r7 := by
  have hu0 : 0 ≤ x / 128 := by linarith
  have he0 : Real.exp (x / 128) ≤ r0 := le_trans (exp_le_taylor5 hu0 hx1) h0
  have he_nn : 0 ≤ Real.exp (x / 128) := le_of_lt (Real.exp_pos _)
  have he1 : Real.exp (x / 128) ^ 2 ≤ r1 := le_trans (pow_le_pow_left₀ he_nn he0 2) h1
  have he2 : Real.exp (x / 128) ^ 4 ≤ r2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) he1 2) h2
  have he3 : Real.exp (x / 128) ^ 8 ≤ r3 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) he2 2) h3
  have he4 : Real.exp (x / 128) ^ 16 ≤ r4 := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) he3 2) h4
  have he5 : Real.exp (x / 128) ^ 32 ≤ r5 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) he4 2) h5
  have he6 : Real.exp (x / 128) ^ 64 ≤ r6 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) he5 2) h6
  have he7 : Real.exp (x / 128) ^ 128 ≤ r7 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) he6 2) h7
  have hEq : Real.exp x = Real.exp (x / 128) ^ 128 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hEq]; exact he7

/-- 7-step squaring lower bound for `Real.exp x = (Real.exp (x / 128)) ^ 128`. -/
private theorem le_exp_of_sq7 {x r0 r1 r2 r3 r4 r5 r6 r7 : ℝ}
    (hx0 : 0 ≤ x) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (hr4 : 0 ≤ r4) (hr5 : 0 ≤ r5) (hr6 : 0 ≤ r6)
    (h0 : r0 ≤ 1 + (x / 128) + (x / 128) ^ 2 / 2 + (x / 128) ^ 3 / 6 + (x / 128) ^ 4 / 24)
    (h1 : r1 ≤ r0 ^ 2) (h2 : r2 ≤ r1 ^ 2) (h3 : r3 ≤ r2 ^ 2) (h4 : r4 ≤ r3 ^ 2)
    (h5 : r5 ≤ r4 ^ 2) (h6 : r6 ≤ r5 ^ 2) (h7 : r7 ≤ r6 ^ 2) :
    r7 ≤ Real.exp x := by
  have he0 : r0 ≤ Real.exp (x / 128) := le_trans h0 (taylor4_le_exp (by linarith))
  have he1 : r1 ≤ Real.exp (x / 128) ^ 2 := le_trans h1 (pow_le_pow_left₀ hr0 he0 2)
  have he2 : r2 ≤ Real.exp (x / 128) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    exact le_trans h2 (pow_le_pow_left₀ hr1 he1 2)
  have he3 : r3 ≤ Real.exp (x / 128) ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul]
    exact le_trans h3 (pow_le_pow_left₀ hr2 he2 2)
  have he4 : r4 ≤ Real.exp (x / 128) ^ 16 := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul]
    exact le_trans h4 (pow_le_pow_left₀ hr3 he3 2)
  have he5 : r5 ≤ Real.exp (x / 128) ^ 32 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul]
    exact le_trans h5 (pow_le_pow_left₀ hr4 he4 2)
  have he6 : r6 ≤ Real.exp (x / 128) ^ 64 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul]
    exact le_trans h6 (pow_le_pow_left₀ hr5 he5 2)
  have he7 : r7 ≤ Real.exp (x / 128) ^ 128 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul]
    exact le_trans h7 (pow_le_pow_left₀ hr6 he6 2)
  have hEq : Real.exp x = Real.exp (x / 128) ^ 128 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hEq]; exact he7

/-- 8-step squaring lower bound for `Real.exp x = (Real.exp (x / 256)) ^ 256`. -/
private theorem le_exp_of_sq8 {x r0 r1 r2 r3 r4 r5 r6 r7 r8 : ℝ}
    (hx0 : 0 ≤ x) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hr3 : 0 ≤ r3)
    (hr4 : 0 ≤ r4) (hr5 : 0 ≤ r5) (hr6 : 0 ≤ r6) (hr7 : 0 ≤ r7)
    (h0 : r0 ≤ 1 + (x / 256) + (x / 256) ^ 2 / 2 + (x / 256) ^ 3 / 6 + (x / 256) ^ 4 / 24)
    (h1 : r1 ≤ r0 ^ 2) (h2 : r2 ≤ r1 ^ 2) (h3 : r3 ≤ r2 ^ 2) (h4 : r4 ≤ r3 ^ 2)
    (h5 : r5 ≤ r4 ^ 2) (h6 : r6 ≤ r5 ^ 2) (h7 : r7 ≤ r6 ^ 2) (h8 : r8 ≤ r7 ^ 2) :
    r8 ≤ Real.exp x := by
  have he0 : r0 ≤ Real.exp (x / 256) := le_trans h0 (taylor4_le_exp (by linarith))
  have he1 : r1 ≤ Real.exp (x / 256) ^ 2 := le_trans h1 (pow_le_pow_left₀ hr0 he0 2)
  have he2 : r2 ≤ Real.exp (x / 256) ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact le_trans h2 (pow_le_pow_left₀ hr1 he1 2)
  have he3 : r3 ≤ Real.exp (x / 256) ^ 8 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul]; exact le_trans h3 (pow_le_pow_left₀ hr2 he2 2)
  have he4 : r4 ≤ Real.exp (x / 256) ^ 16 := by
    rw [show (16 : ℕ) = 8 * 2 by rfl, pow_mul]; exact le_trans h4 (pow_le_pow_left₀ hr3 he3 2)
  have he5 : r5 ≤ Real.exp (x / 256) ^ 32 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul]; exact le_trans h5 (pow_le_pow_left₀ hr4 he4 2)
  have he6 : r6 ≤ Real.exp (x / 256) ^ 64 := by
    rw [show (64 : ℕ) = 32 * 2 by rfl, pow_mul]; exact le_trans h6 (pow_le_pow_left₀ hr5 he5 2)
  have he7 : r7 ≤ Real.exp (x / 256) ^ 128 := by
    rw [show (128 : ℕ) = 64 * 2 by rfl, pow_mul]; exact le_trans h7 (pow_le_pow_left₀ hr6 he6 2)
  have he8 : r8 ≤ Real.exp (x / 256) ^ 256 := by
    rw [show (256 : ℕ) = 128 * 2 by rfl, pow_mul]; exact le_trans h8 (pow_le_pow_left₀ hr7 he7 2)
  have hEq : Real.exp x = Real.exp (x / 256) ^ 256 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hEq]; exact he8

/-- Exact canopy concentration envelope from ACPP Lemma 6.7 with free parameter $\eta \in (0, 1)$. -/
noncomputable def canopyConcentration (G₀ τ c_ell : ℝ) : ℝ :=
  2 * Real.exp 1 * G₀ * Real.log G₀ * (1 / G₀ + Real.sqrt 3 / τ) *
    (1 / Real.log G₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * Real.log G₀)) *
    Real.exp (-Real.sqrt (c_ell - (τ / Real.log G₀) ^ 2) * Real.log G₀)

/-- Exact canopy balance deficit from sharpened Proposition 6.2 with free parameter $\eta \in (0, 1)$. -/
noncomputable def canopyDeficit (G₀ τ c_ell η : ℝ) : ℝ :=
  8 * Real.sqrt 3 * c_ell * G₀ * (Real.log G₀) ^ 2 /
    (τ ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1))

/-- Generic certificate checker reducing a real canopy triple `(concentration, deficit, margin)`
to rational brackets `(lg_lo, lg_hi, sc_hi, alpha_lo, g_pow_lo)`. -/
private theorem canopy_cert_of_brackets
    {G₀ τ c_ell η target lg_lo lg_hi sc_hi alpha_lo g_pow_lo : ℝ}
    (hG : 1 < G₀) (hτ : 0 < τ) (hη_lo : 0 < η) (hη_hi : η < 1)
    (hlg_lo_pos : 0 < lg_lo)
    (hlg_lo : lg_lo < Real.log G₀) (hlg_hi : Real.log G₀ < lg_hi)
    (hsc_pos : 0 < sc_hi) (hsc : Real.sqrt c_ell < sc_hi)
    (halpha_pos : 0 < alpha_lo)
    (halpha_sq : alpha_lo ^ 2 ≤ c_ell - (τ / lg_lo) ^ 2)
    (hgpow_pos : 0 < g_pow_lo) (hgpow : g_pow_lo ≤ Real.exp (alpha_lo * lg_lo))
    (hconc_rat :
      2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi *
        (1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ) *
        (1 / lg_lo + 2 * sc_hi / τ ^ 2 + 2 / (τ ^ 2 * lg_lo)) / g_pow_lo <
      η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2))
    (hdef_rat :
      8 * (1732050807568878 / 1000000000000000 : ℝ) * c_ell * G₀ * lg_hi ^ 2 /
        (τ ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1)) < τ)
    (hden_pos : 0 < (1 - η) ^ 2 * G₀ ^ 2 - 1)
    (hmarg_rat : target < (10000000000 / 27182818286 : ℝ) - τ) :
    canopyConcentration G₀ τ c_ell < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2) ∧
    canopyDeficit G₀ τ c_ell η < τ ∧
    target < Real.exp (-1) - τ := by
  have he_lt : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hs3_lt : Real.sqrt 3 < (1732050807568878 / 1000000000000000 : ℝ) := by
    have h := sqrt3_rat_bracket.2; unfold sqrt3Hi at h; push_cast at h; exact h
  have hlog_pos : 0 < Real.log G₀ := lt_trans hlg_lo_pos hlg_lo
  have hlg_hi_pos : 0 < lg_hi := lt_trans hlog_pos hlg_hi
  have hc_nn : 0 ≤ c_ell := by
    have : (0 : ℝ) ≤ (τ / lg_lo) ^ 2 := sq_nonneg _
    have : (0 : ℝ) ≤ alpha_lo ^ 2 := sq_nonneg _
    linarith
  -- Step 1: concentration bound
  have hconc : canopyConcentration G₀ τ c_ell < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2) := by
    unfold canopyConcentration
    have hα_ge : alpha_lo ≤ Real.sqrt (c_ell - (τ / Real.log G₀) ^ 2) := by
      have hdiv : τ / Real.log G₀ ≤ τ / lg_lo :=
        div_le_div_of_nonneg_left (le_of_lt hτ) hlg_lo_pos (le_of_lt hlg_lo)
      have hsq : (τ / Real.log G₀) ^ 2 ≤ (τ / lg_lo) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (le_of_lt hτ) (le_of_lt hlog_pos)) hdiv 2
      have hrad : alpha_lo ^ 2 ≤ c_ell - (τ / Real.log G₀) ^ 2 := by linarith
      rw [← Real.sqrt_sq (le_of_lt halpha_pos)]
      exact Real.sqrt_le_sqrt hrad
    have hexp_le : Real.exp (-Real.sqrt (c_ell - (τ / Real.log G₀) ^ 2) * Real.log G₀) ≤
        1 / g_pow_lo := by
      have hprod : alpha_lo * lg_lo ≤ Real.sqrt (c_ell - (τ / Real.log G₀) ^ 2) * Real.log G₀ :=
        mul_le_mul hα_ge (le_of_lt hlg_lo) (le_of_lt hlg_lo_pos) (Real.sqrt_nonneg _)
      have hpow_le : g_pow_lo ≤ Real.exp (Real.sqrt (c_ell - (τ / Real.log G₀) ^ 2) * Real.log G₀) :=
        le_trans hgpow (Real.exp_le_exp.mpr hprod)
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ hgpow_pos hpow_le
    have hA : 2 * Real.exp 1 * G₀ * Real.log G₀ ≤
        2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi := by
      have h1 : 2 * Real.exp 1 * G₀ ≤ 2 * (27182818286 / 10000000000 : ℝ) * G₀ :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      exact mul_le_mul h1 (le_of_lt hlg_hi) (le_of_lt hlog_pos) (by positivity)
    have hB : 1 / G₀ + Real.sqrt 3 / τ ≤
        1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ := by
      gcongr
    have hC : 1 / Real.log G₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * Real.log G₀) ≤
        1 / lg_lo + 2 * sc_hi / τ ^ 2 + 2 / (τ ^ 2 * lg_lo) := by
      have h1 : 1 / Real.log G₀ ≤ 1 / lg_lo := one_div_le_one_div_of_le hlg_lo_pos (le_of_lt hlg_lo)
      have h2 : 2 * Real.sqrt c_ell / τ ^ 2 ≤ 2 * sc_hi / τ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg τ); linarith
      have h3 : 2 / (τ ^ 2 * Real.log G₀) ≤ 2 / (τ ^ 2 * lg_lo) := by
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hτ) hlg_lo_pos)
        exact mul_le_mul_of_nonneg_left (le_of_lt hlg_lo) (sq_nonneg τ)
      linarith
    have hG_nn : 0 ≤ G₀ := by linarith
    have hB_nn : 0 ≤ 1 / G₀ + Real.sqrt 3 / τ :=
      add_nonneg (div_nonneg zero_le_one hG_nn) (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hτ))
    have hA_hi_nn : 0 ≤ 2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) hG_nn) (le_of_lt hlg_hi_pos)
    have hAB : (2 * Real.exp 1 * G₀ * Real.log G₀) * (1 / G₀ + Real.sqrt 3 / τ) ≤
        (2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi) *
          (1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ) :=
      mul_le_mul hA hB hB_nn hA_hi_nn
    have hC_nn : 0 ≤ 1 / Real.log G₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * Real.log G₀) :=
      add_nonneg
        (add_nonneg (div_nonneg zero_le_one (le_of_lt hlog_pos))
          (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (sq_nonneg τ)))
        (div_nonneg zero_le_two (mul_nonneg (sq_nonneg τ) (le_of_lt hlog_pos)))
    have hB_hi_nn : 0 ≤ 1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ :=
      add_nonneg (div_nonneg zero_le_one hG_nn) (div_nonneg (by norm_num) (le_of_lt hτ))
    have hAB_hi_nn : 0 ≤ 2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi *
        (1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ) :=
      mul_nonneg hA_hi_nn hB_hi_nn
    have hABC : (2 * Real.exp 1 * G₀ * Real.log G₀ * (1 / G₀ + Real.sqrt 3 / τ)) *
        (1 / Real.log G₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * Real.log G₀)) ≤
        (2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi *
          (1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ)) *
        (1 / lg_lo + 2 * sc_hi / τ ^ 2 + 2 / (τ ^ 2 * lg_lo)) :=
      mul_le_mul hAB hC hC_nn hAB_hi_nn
    have hC_hi_nn : 0 ≤ 1 / lg_lo + 2 * sc_hi / τ ^ 2 + 2 / (τ ^ 2 * lg_lo) :=
      add_nonneg
        (add_nonneg (div_nonneg zero_le_one (le_of_lt hlg_lo_pos))
          (div_nonneg (mul_nonneg zero_le_two (le_of_lt hsc_pos)) (sq_nonneg τ)))
        (div_nonneg zero_le_two (mul_nonneg (sq_nonneg τ) (le_of_lt hlg_lo_pos)))
    have hfull := mul_le_mul hABC hexp_le (le_of_lt (Real.exp_pos _)) (mul_nonneg hAB_hi_nn hC_hi_nn)
    have hdiv_eq :
        (2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi *
          (1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ) *
          (1 / lg_lo + 2 * sc_hi / τ ^ 2 + 2 / (τ ^ 2 * lg_lo))) * (1 / g_pow_lo) =
        2 * (27182818286 / 10000000000 : ℝ) * G₀ * lg_hi *
          (1 / G₀ + (1732050807568878 / 1000000000000000 : ℝ) / τ) *
          (1 / lg_lo + 2 * sc_hi / τ ^ 2 + 2 / (τ ^ 2 * lg_lo)) / g_pow_lo := by ring
    linarith
  -- Step 2: deficit bound
  have hdef : canopyDeficit G₀ τ c_ell η < τ := by
    unfold canopyDeficit
    have hnum_le : 8 * Real.sqrt 3 * c_ell * G₀ * (Real.log G₀) ^ 2 ≤
        8 * (1732050807568878 / 1000000000000000 : ℝ) * c_ell * G₀ * lg_hi ^ 2 := by
      have h1 : 8 * Real.sqrt 3 * c_ell * G₀ ≤
          8 * (1732050807568878 / 1000000000000000 : ℝ) * c_ell * G₀ := by
        have h0 : 8 * Real.sqrt 3 ≤ 8 * (1732050807568878 / 1000000000000000 : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hc_nn) (by linarith)
      have h2 : (Real.log G₀) ^ 2 ≤ lg_hi ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlog_pos) (le_of_lt hlg_hi) 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hd : 0 < τ ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1) := mul_pos (sq_pos_of_pos hτ) hden_pos
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hnum_le (le_of_lt hd)) hdef_rat
  -- Step 3: margin bound
  have hmarg : target < Real.exp (-1) - τ := by
    have hinv : (10000000000 / 27182818286 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, show (10000000000 / 27182818286 : ℝ) = ((27182818286 / 10000000000 : ℝ))⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.exp_pos 1) he_lt
    linarith
  exact ⟨hconc, hdef, hmarg⟩

/-- **Theorem 7(2) Tightened Canopy Certificates (`tightened_canopy_certificates`)**:
Certifies concentration $\mathbb{P}[E^c] < \frac{\eta^2 \tau^2}{1 + \eta^2 \tau^2}$,
balance deficit $< \tau$, and target margin $< e^{-1} - \tau$ in exact `ℝ` arithmetic
for all three regimes ($1/3$, $C_{\mathrm{BFT}} + 1/700$, $C_{\mathrm{BFT}} + 10^{-5}$). -/
theorem tightened_canopy_certificates :
    (canopyConcentration 982000000 (17273 / 500000) (31 / 5) <
      (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2 / (1 + (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2) ∧
     canopyDeficit 982000000 (17273 / 500000) (31 / 5) (1 / 25) < 17273 / 500000 ∧
     (1 / 3 : ℝ) < Real.exp (-1) - 17273 / 500000) ∧
    (canopyConcentration 40800000 (90057 / 1000000) (59 / 10) <
      (1 / 22 : ℝ) ^ 2 * (90057 / 1000000 : ℝ) ^ 2 / (1 + (1 / 22 : ℝ) ^ 2 * (90057 / 1000000 : ℝ) ^ 2) ∧
     canopyDeficit 40800000 (90057 / 1000000) (59 / 10) (1 / 22) < 90057 / 1000000 ∧
     cBFT + 1 / 700 < Real.exp (-1) - 90057 / 1000000) ∧
    (canopyConcentration 38900000 (22869 / 250000) (59 / 10) <
      (1 / 22 : ℝ) ^ 2 * (22869 / 250000 : ℝ) ^ 2 / (1 + (1 / 22 : ℝ) ^ 2 * (22869 / 250000 : ℝ) ^ 2) ∧
     canopyDeficit 38900000 (22869 / 250000) (59 / 10) (1 / 22) < 22869 / 250000 ∧
     cBFT + 1 / 100000 < Real.exp (-1) - 22869 / 250000) := by
  have hc_hi : cBFT < (cBFTHi : ℝ) := cBFT_rat_bracket.2
  have hc_num : cBFT < (5 - 2236067977499789 / 1000000000000000 : ℝ) / 10 := by
    unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; exact hc_hi
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: 1/3 (G0 = 982,000,000, tau = 17273/500000, c_ell = 31/5, eta = 1/25)
    have hlog_lo : (2588 / 125 : ℝ) < Real.log 982000000 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hle := exp_le_of_sq7 (x := (2588 / 125 : ℝ))
        (r0 := 117557 / 100000) (r1 := 138197 / 100000) (r2 := 38197 / 20000)
        (r3 := 364753 / 100000) (r4 := 83153 / 6250) (r5 := 17700919 / 100000)
        (r6 := 626645067 / 20000) (r7 := 98171009998859 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hlog_hi : Real.log 982000000 < (20707 / 1000 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hge := le_exp_of_sq7 (x := (20707 / 1000 : ℝ))
        (r0 := 117559 / 100000) (r1 := 138201 / 100000) (r2 := 38199 / 20000)
        (r3 := 36479 / 10000) (r4 := 1330717 / 100000) (r5 := 17708077 / 100000)
        (r6 := 313575991 / 10000) (r7 := 6145618883227 / 6250)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hpow : (14986283650251787200718902 / 625 : ℝ) ≤ Real.exp ((24899 / 10000 : ℝ) * (2588 / 125 : ℝ)) :=
      le_exp_of_sq8 (x := (24899 / 10000 : ℝ) * (2588 / 125 : ℝ))
        (r0 := 1223 / 1000) (r1 := 14957 / 10000) (r2 := 22371 / 10000) (r3 := 25023 / 5000)
        (r4 := 12523 / 500) (r5 := 6273021 / 10000) (r6 := 1967539623 / 5000)
        (r7 := 193560608403749 / 1250) (r8 := 14986283650251787200718902 / 625)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hsc : Real.sqrt (31 / 5 : ℝ) < (249 / 100 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 249 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact canopy_cert_of_brackets (lg_lo := 2588 / 125) (lg_hi := 20707 / 1000)
      (sc_hi := 249 / 100) (alpha_lo := 24899 / 10000)
      (g_pow_lo := 14986283650251787200718902 / 625)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlog_lo hlog_hi (by norm_num) hsc (by norm_num) (by norm_num) (by norm_num) hpow
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- Regime 2: BFT + 1/700 (G0 = 40,800,000, tau = 90057/1000000, c_ell = 59/10, eta = 1/22)
    have hlog_lo : (17523 / 1000 : ℝ) < Real.log 40800000 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hle := exp_le_of_sq7 (x := (17523 / 1000 : ℝ))
        (r0 := 7167 / 6250) (r1 := 131497 / 100000) (r2 := 34583 / 20000)
        (r3 := 74749 / 25000) (r4 := 893987 / 100000) (r5 := 249754 / 3125)
        (r6 := 6387411 / 1000) (r7 := 4079901928293 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hlog_hi : Real.log 40800000 < (8763 / 500 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hge := le_exp_of_sq7 (x := (8763 / 500 : ℝ))
        (r0 := 114673 / 100000) (r1 := 65749 / 50000) (r2 := 172917 / 100000)
        (r3 := 149501 / 50000) (r4 := 894021 / 100000) (r5 := 1598547 / 20000)
        (r6 := 638838127 / 100000) (r7 := 127535672659 / 3125)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hpow : (29648304568391518965091 / 10000 : ℝ) ≤ Real.exp ((24289 / 10000 : ℝ) * (17523 / 1000 : ℝ)) :=
      le_exp_of_sq8 (x := (24289 / 10000 : ℝ) * (17523 / 1000 : ℝ))
        (r0 := 738 / 625) (r1 := 6971 / 5000) (r2 := 19437 / 10000) (r3 := 37779 / 10000)
        (r4 := 5709 / 400) (r5 := 1018521 / 5000) (r6 := 41495401 / 1000)
        (r7 := 4304670760377 / 2500) (r8 := 29648304568391518965091 / 10000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hsc : Real.sqrt (59 / 10 : ℝ) < (2429 / 1000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2429 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact canopy_cert_of_brackets (lg_lo := 17523 / 1000) (lg_hi := 8763 / 500)
      (sc_hi := 2429 / 1000) (alpha_lo := 24289 / 10000)
      (g_pow_lo := 29648304568391518965091 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlog_lo hlog_hi (by norm_num) hsc (by norm_num) (by norm_num) (by norm_num) hpow
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
  · -- Regime 3: BFT + 10^-5 (G0 = 38,900,000, tau = 22869/250000, c_ell = 59/10, eta = 1/22)
    have hlog_lo : (699 / 40 : ℝ) < Real.log 38900000 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hle := exp_le_of_sq7 (x := (699 / 40 : ℝ))
        (r0 := 114629 / 100000) (r1 := 131399 / 100000) (r2 := 172657 / 100000)
        (r3 := 59621 / 20000) (r4 := 444333 / 50000) (r5 := 7897273 / 100000)
        (r6 := 623669209 / 100000) (r7 := 3889632822547 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hlog_hi : Real.log 38900000 < (8739 / 500 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hge := le_exp_of_sq7 (x := (8739 / 500 : ℝ))
        (r0 := 11463 / 10000) (r1 := 657 / 500) (r2 := 172659 / 100000)
        (r3 := 298111 / 100000) (r4 := 888701 / 100000) (r5 := 3948947 / 50000)
        (r6 := 19492728 / 3125) (r7 := 3890856395591 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hpow : (2687008293748439967041 / 1000 : ℝ) ≤ Real.exp ((24289 / 10000 : ℝ) * (699 / 40 : ℝ)) :=
      le_exp_of_sq8 (x := (24289 / 10000 : ℝ) * (699 / 40 : ℝ))
        (r0 := 11803 / 10000) (r1 := 13931 / 10000) (r2 := 19407 / 10000) (r3 := 37663 / 10000)
        (r4 := 2837 / 200) (r5 := 1006071 / 5000) (r6 := 202435771 / 5000)
        (r7 := 3278419310429 / 2000) (r8 := 2687008293748439967041 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hsc : Real.sqrt (59 / 10 : ℝ) < (2429 / 1000 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2429 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact canopy_cert_of_brackets (lg_lo := 699 / 40) (lg_hi := 8739 / 500)
      (sc_hi := 2429 / 1000) (alpha_lo := 24289 / 10000)
      (g_pow_lo := 2687008293748439967041 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hlog_lo hlog_hi (by norm_num) hsc (by norm_num) (by norm_num) (by norm_num) hpow
      (by norm_num) (by norm_num) (by norm_num) (by linarith)

end WeightedTelescopingAndCanopy

section TightenedThreeLevelTowers

/-- Symbolic three-level range bracket for `akRangeL (E_BFT_at K2)`. -/
private theorem akRangeL_BFT_bracket_aux (K2 eLo eHi : ℕ)
    (h14 : eLo < 14 * K2) (h16 : 16 * K2 < eHi)
    (hm_raw : 2 * K2 + 11 < 2 ^ 63) (hK2_raw : 600 < K2) :
    2 ^ eLo < 2 ^ (14 * K2) ∧
    2 ^ (14 * K2) < akRangeL (E_BFT_at K2) ∧
    akRangeL (E_BFT_at K2) < 2 ^ (16 * K2) ∧
    2 ^ (16 * K2) < 2 ^ eHi := by
  let E := E_BFT_at K2
  have hpowLo : 2 ^ eLo < 2 ^ (14 * K2) := Nat.pow_lt_pow_right (by decide) h14
  have hpowHi : 2 ^ (16 * K2) < 2 ^ eHi := Nat.pow_lt_pow_right (by decide) h16
  have h4pos : 0 < 4 ^ K2 := pow_pos (by decide) K2
  have h9pos : 1 ≤ 9 ^ K2 := Nat.one_le_pow _ _ (by decide)
  have hE_mul_lo : 9 ^ K2 < 4 ^ K2 * E := by
    dsimp [E, E_BFT_at]
    let N := 1680 * 9 ^ K2 + 4 ^ K2 - 1
    have hmod : 4 ^ K2 * (N / 4 ^ K2) + N % (4 ^ K2) = N := Nat.div_add_mod N (4 ^ K2)
    have hlt_mod : N % (4 ^ K2) < 4 ^ K2 := Nat.mod_lt N h4pos
    have hN : N + 1 = 1680 * 9 ^ K2 + 4 ^ K2 :=
      Nat.sub_add_cancel (by omega : 1 ≤ 1680 * 9 ^ K2 + 4 ^ K2)
    linarith
  have hE_pos : 1 ≤ E := by
    by_contra h0; have hz : E = 0 := by omega
    rw [hz, mul_zero] at hE_mul_lo; omega
  have hL_gt_E12 : E ^ 12 < akRangeL E := pow_twelve_lt_akRangeL E hE_pos
  have hE12_gt : 2 ^ (14 * K2) < E ^ 12 := by
    have h9_12 : 2 ^ 38 ≤ 9 ^ 12 := by norm_num
    have hpow_9 : (2 ^ 38) ^ K2 ≤ (9 ^ 12) ^ K2 := Nat.pow_le_pow_left h9_12 K2
    have hlt12 : (9 ^ K2) ^ 12 < (4 ^ K2 * E) ^ 12 := Nat.pow_lt_pow_left hE_mul_lo (by decide)
    have lhs_eq : (2 ^ 38) ^ K2 = (4 ^ K2) ^ 12 * 2 ^ (14 * K2) := by
      have h4 : (4 ^ K2) ^ 12 = 2 ^ (24 * K2) := by
        calc (4 ^ K2) ^ 12 = ((2 ^ 2) ^ K2) ^ 12 := by rfl
          _ = 2 ^ (24 * K2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [h4, ← pow_add, ← pow_mul]; congr 1; ring
    have rhs_eq : (9 ^ 12) ^ K2 = (9 ^ K2) ^ 12 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [lhs_eq, rhs_eq] at hpow_9; rw [mul_pow] at hlt12
    exact (Nat.mul_lt_mul_left (pow_pos h4pos 12)).mp (lt_of_le_of_lt hpow_9 hlt12)
  have hE_mul_hi : 4 ^ K2 * E ≤ 2 ^ 11 * 9 ^ K2 := by
    dsimp [E, E_BFT_at]
    have h4_le_9 : 4 ^ K2 ≤ 9 ^ K2 := Nat.pow_le_pow_left (by decide) K2
    have h1681 : 1681 ≤ 2 ^ 11 := by norm_num
    calc 4 ^ K2 * ((1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2)
        ≤ 1680 * 9 ^ K2 + 4 ^ K2 - 1 := Nat.mul_div_le _ _
      _ ≤ 1680 * 9 ^ K2 + 4 ^ K2 := Nat.sub_le _ _
      _ ≤ 1680 * 9 ^ K2 + 9 ^ K2 := Nat.add_le_add_left h4_le_9 _
      _ = 1681 * 9 ^ K2 := by ring
      _ ≤ 2 ^ 11 * 9 ^ K2 := Nat.mul_le_mul_right _ h1681
  let m := 2 * K2 + 11
  have hE_le_2m : E ≤ 2 ^ m := by
    have h9_le_16 : 9 ^ K2 ≤ 16 ^ K2 := Nat.pow_le_pow_left (by decide) K2
    have h16_eq : 2 ^ 11 * 16 ^ K2 = 4 ^ K2 * 2 ^ m := by
      have h4 : 4 ^ K2 = 2 ^ (2 * K2) := by rw [show 4 = 2 ^ 2 by rfl, ← pow_mul]
      have h16 : 16 ^ K2 = 2 ^ (4 * K2) := by rw [show 16 = 2 ^ 4 by rfl, ← pow_mul]
      rw [h4, h16, ← pow_add, ← pow_add]; dsimp [m]; congr 1; ring
    exact Nat.le_of_mul_le_mul_left
      (le_trans hE_mul_hi (le_trans (Nat.mul_le_mul_left _ h9_le_16) h16_eq.le)) h4pos
  have hE12_hi : E ^ 12 ≤ 2 ^ (15 * K2 + 132) := by
    have h9_12_hi : 9 ^ 12 ≤ 2 ^ 39 := by norm_num
    have hpow12 : (4 ^ K2 * E) ^ 12 ≤ (2 ^ 11 * 9 ^ K2) ^ 12 := Nat.pow_le_pow_left hE_mul_hi 12
    have hrhs : (2 ^ 11 * 9 ^ K2) ^ 12 ≤ (4 ^ K2) ^ 12 * 2 ^ (15 * K2 + 132) := by
      calc (2 ^ 11 * 9 ^ K2) ^ 12
          = 2 ^ 132 * (9 ^ 12) ^ K2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm K2 12]
        _ ≤ 2 ^ 132 * (2 ^ 39) ^ K2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9_12_hi K2)
        _ = (4 ^ K2) ^ 12 * 2 ^ (15 * K2 + 132) := by
            have h4 : (4 ^ K2) ^ 12 = 2 ^ (24 * K2) := by
              rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
            rw [h4, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [mul_pow] at hpow12
    exact Nat.le_of_mul_le_mul_left (le_trans hpow12 hrhs) (pow_pos h4pos 12)
  have hm4_lt : m ^ 4 < 2 ^ 252 := by
    calc m ^ 4 < (2 ^ 63) ^ 4 := Nat.pow_lt_pow_left hm_raw (by decide)
      _ = 2 ^ 252 := by rw [← pow_mul]
  have hL_lt : akRangeL E < 2 ^ (16 * K2) := by
    have hmain := akRangeL_le_pow_mul E m hE_pos hE_le_2m (by dsimp [m]; omega)
    calc akRangeL E
        ≤ 2 ^ 108 * E ^ 12 * m ^ 4 := hmain
      _ ≤ 2 ^ 108 * 2 ^ (15 * K2 + 132) * m ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE12_hi)
      _ < 2 ^ 108 * 2 ^ (15 * K2 + 132) * 2 ^ 252 :=
          Nat.mul_lt_mul_of_pos_left hm4_lt (by positivity)
      _ = 2 ^ (15 * K2 + 492) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ < 2 ^ (16 * K2) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨hpowLo, lt_trans hE12_gt hL_gt_E12, hL_lt, hpowHi⟩

/-- Symbolic three-level sandwich for `etaDagger L`:
if $2^{e_{\mathrm{lo}}} < L < 2^E$ with $E + p < 2^p$ and $2^p + 3 < 2^{e_{\mathrm{lo}}}$,
then $2^{-2^{2^p}} < \eta_L^\dagger < 2^{-2^p}$. -/
private theorem etaDagger_tower_aux (L eLo E p : ℕ)
    (hL_gt : 2 ^ eLo < L) (hL_lt : L < 2 ^ E)
    (hp_ge : 10 ≤ p) (hE_ge : 10 ≤ E) (heLo_ge : 10 ≤ eLo)
    (hE_add : E + p < 2 ^ p) (hE2_lt : E + 2 < 2 ^ p)
    (hp_lt_eLo : p + 1 < eLo) :
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ p)) < etaDagger L ∧
    etaDagger L < (1 : ℚ) / (2 : ℚ) ^ (2 ^ p) := by
  have hL_ge4 : 4 ≤ L := by
    have h4 : 2 ^ 2 ≤ 2 ^ eLo := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_lt (lt_of_le_of_lt h4 hL_gt)
  have hsD_lt_tot : sDagger L < totalSlotBound L := sDagger_strict_lt_totalSlotBound L (by omega)
  have hden_lt : 2500 * sDagger L < 2 ^ (2 ^ (2 ^ p)) := by
    have hL_add2 : L + 2 ≤ 2 ^ (E + 1) := by
      have h2E : 2 ≤ 2 ^ E := Nat.le_self_pow (by omega : E ≠ 0) 2
      calc L + 2 ≤ 2 ^ E + 2 := Nat.add_le_add_right (le_of_lt hL_lt) 2
        _ ≤ 2 ^ E + 2 ^ E := Nat.add_le_add_left h2E _
        _ = 2 ^ (E + 1) := by rw [pow_succ]; ring
    have htot_le : totalSlotBound L ≤ (2 ^ (E + 1)) ^ L := by
      unfold totalSlotBound
      calc L * (L + 2) * (L + 1) ^ (L - 2)
          ≤ (L + 2) * (L + 2) * (L + 2) ^ (L - 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
        _ = (L + 2) ^ 2 * (L + 2) ^ (L - 2) := by ring
        _ = (L + 2) ^ (2 + (L - 2)) := (pow_add _ _ _).symm
        _ = (L + 2) ^ L := by congr 1; omega
        _ ≤ (2 ^ (E + 1)) ^ L := Nat.pow_le_pow_left hL_add2 L
    have hexp_lt : 12 + (E + 1) * L < 2 ^ (2 ^ p) := by
      have h12 : 12 < 2 ^ E :=
        lt_of_lt_of_le (by decide : 12 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
      calc 12 + (E + 1) * L
          < 2 ^ E + (E + 1) * 2 ^ E :=
            Nat.add_lt_add h12 (Nat.mul_lt_mul_of_pos_left hL_lt (Nat.succ_pos E))
        _ = (E + 2) * 2 ^ E := by ring
        _ < 2 ^ p * 2 ^ E := Nat.mul_lt_mul_of_pos_right hE2_lt (Nat.two_pow_pos E)
        _ = 2 ^ (E + p) := by rw [← pow_add]; congr 1; ring
        _ < 2 ^ (2 ^ p) := Nat.pow_lt_pow_right (by decide) hE_add
    calc 2500 * sDagger L
        ≤ 2500 * totalSlotBound L := Nat.mul_le_mul_left 2500 (le_of_lt hsD_lt_tot)
      _ ≤ 2 ^ 12 * (2 ^ (E + 1)) ^ L := Nat.mul_le_mul (by norm_num) htot_le
      _ = 2 ^ (12 + (E + 1) * L) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (2 ^ (2 ^ p)) := Nat.pow_lt_pow_right (by decide) hexp_lt
  -- Upper bound: etaDagger L < 1 / 2^(2^p) because sDagger L ≥ L*(L+2)*(L+1)^(L-3) > 2^(2^p)!
  have hdm1_le : L * (L + 2) * (L + 1) ^ (L - 3) ≤ sDagger L := by
    unfold sDagger
    have hn2 : ¬ L ≤ 2 := by omega
    have hn3 : ¬ L = 3 := by omega
    simp only [hn2, hn3, ↓reduceIte]
    exact le_max_left _ _
  have h2p_lt : 2 ^ p + 3 < 2 ^ eLo := by
    have h3_lt : 3 < 2 ^ p :=
      lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    calc 2 ^ p + 3 < 2 ^ p + 2 ^ p := Nat.add_lt_add_left h3_lt _
      _ = 2 ^ (p + 1) := by rw [pow_succ]; ring
      _ < 2 ^ eLo := Nat.pow_lt_pow_right (by decide) hp_lt_eLo
  have hslot_gt : 309 * 2 ^ (2 ^ p) < 2500 * sDagger L := by
    have hpow_gt : 2 ^ (2 ^ p) < (L + 1) ^ (L - 3) := by
      have hexp : 2 ^ p < L - 3 := by omega
      calc 2 ^ (2 ^ p) < 2 ^ (L - 3) := Nat.pow_lt_pow_right (by decide) hexp
        _ ≤ (L + 1) ^ (L - 3) := Nat.pow_le_pow_left (by omega) _
    have hbase : 309 ≤ 2500 * (L * (L + 2)) := by nlinarith
    calc 309 * 2 ^ (2 ^ p)
        < 2500 * (L * (L + 2)) * (L + 1) ^ (L - 3) :=
          Nat.mul_lt_mul_of_le_of_lt hbase hpow_gt (by positivity)
      _ = 2500 * (L * (L + 2) * (L + 1) ^ (L - 3)) := by ring
      _ ≤ 2500 * sDagger L := Nat.mul_le_mul_left 2500 hdm1_le
  have hp_lo : (0 : ℚ) < (2 : ℚ) ^ (2 ^ (2 ^ p)) := pow_pos (by norm_num) _
  have hp_hi : (0 : ℚ) < (2 : ℚ) ^ (2 ^ p) := pow_pos (by norm_num) _
  have hp_den : (0 : ℚ) < 2500 * (sDagger L : ℚ) := by
    have := sDagger_pos (by omega : 1 ≤ L); positivity
  constructor
  · unfold etaDagger
    rw [div_lt_div_iff₀ hp_lo hp_den, one_mul]
    have hq : ((2500 * sDagger L : ℕ) : ℚ) < ((2 ^ (2 ^ (2 ^ p)) : ℕ) : ℚ) := Nat.cast_lt.mpr hden_lt
    push_cast at hq; linarith
  · unfold etaDagger
    rw [div_lt_div_iff₀ hp_den hp_hi, one_mul]
    have hq : ((309 * 2 ^ (2 ^ p) : ℕ) : ℚ) < ((2500 * sDagger L : ℕ) : ℚ) := Nat.cast_lt.mpr hslot_gt
    push_cast at hq; linarith

/-- **Theorem 7(2) Tightened Range Bounds (`L_BFT_dagger_tower_bounds`)**:
$2^{2^{64}} < 2^{14 (K_{\mathrm{BFT}}^\dagger)^2} < L_{\mathrm{BFT}}^\dagger <
2^{16 (K_{\mathrm{BFT}}^\dagger)^2} < 2^{2^{66}}$ and
$2^{2^{64}} < 2^{14 (K_{\mathrm{BFT}}^{\dagger, 10^{-5}})^2} < L_{\mathrm{BFT}}^{\dagger, 10^{-5}} <
2^{16 (K_{\mathrm{BFT}}^{\dagger, 10^{-5}})^2} < 2^{2^{65}}$. -/
theorem L_BFT_dagger_tower_bounds :
    (2 ^ (2 ^ 64) < 2 ^ (14 * K_BFT_dagger ^ 2) ∧
     2 ^ (14 * K_BFT_dagger ^ 2) < L_BFT_dagger ∧
     L_BFT_dagger < 2 ^ (16 * K_BFT_dagger ^ 2) ∧
     2 ^ (16 * K_BFT_dagger ^ 2) < 2 ^ (2 ^ 66)) ∧
    (2 ^ (2 ^ 64) < 2 ^ (14 * K_BFT_dagger_1e5 ^ 2) ∧
     2 ^ (14 * K_BFT_dagger_1e5 ^ 2) < L_BFT_dagger_1e5 ∧
     L_BFT_dagger_1e5 < 2 ^ (16 * K_BFT_dagger_1e5 ^ 2) ∧
     2 ^ (16 * K_BFT_dagger_1e5 ^ 2) < 2 ^ (2 ^ 65)) :=
  ⟨akRangeL_BFT_bracket_aux (K_BFT_dagger ^ 2) (2 ^ 64) (2 ^ 66)
      (by unfold K_BFT_dagger; norm_num) (by unfold K_BFT_dagger; norm_num)
      (by unfold K_BFT_dagger; norm_num) (by unfold K_BFT_dagger; norm_num),
   akRangeL_BFT_bracket_aux (K_BFT_dagger_1e5 ^ 2) (2 ^ 64) (2 ^ 65)
      (by unfold K_BFT_dagger_1e5; norm_num) (by unfold K_BFT_dagger_1e5; norm_num)
      (by unfold K_BFT_dagger_1e5; norm_num) (by unfold K_BFT_dagger_1e5; norm_num)⟩

/-- **Theorem 7(2) Certified Tightened Three-Level Tower Cuts (`eps_dagger_three_level_tower`)**:
1. $2^{-2^{2^{66}}} < \eta_{L_{\mathrm{BFT}}^\dagger}^\dagger < 2^{-2^{66}}$;
2. $2^{-2^{2^{65}}} < \eta_{L_{\mathrm{BFT}}^{\dagger, 10^{-5}}}^\dagger < 2^{-2^{65}}$. -/
theorem eps_dagger_three_level_tower :
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 66)) < etaDagger L_BFT_dagger ∧
    etaDagger L_BFT_dagger < (1 : ℚ) / (2 : ℚ) ^ (2 ^ 66) ∧
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 65)) < etaDagger L_BFT_dagger_1e5 ∧
    etaDagger L_BFT_dagger_1e5 < (1 : ℚ) / (2 : ℚ) ^ (2 ^ 65) := by
  rcases L_BFT_dagger_tower_bounds with ⟨⟨h64, h14, h16, _⟩, ⟨h64', h14', h16', _⟩⟩
  have h1 := etaDagger_tower_aux L_BFT_dagger (2 ^ 64) (16 * K_BFT_dagger ^ 2) 66
    (lt_trans h64 h14) h16 (by decide) (by unfold K_BFT_dagger; norm_num) (by norm_num)
    (by unfold K_BFT_dagger; norm_num) (by unfold K_BFT_dagger; norm_num) (by norm_num)
  have h2 := etaDagger_tower_aux L_BFT_dagger_1e5 (2 ^ 64) (16 * K_BFT_dagger_1e5 ^ 2) 65
    (lt_trans h64' h14') h16' (by decide) (by unfold K_BFT_dagger_1e5; norm_num) (by norm_num)
    (by unfold K_BFT_dagger_1e5; norm_num) (by unfold K_BFT_dagger_1e5; norm_num) (by norm_num)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end TightenedThreeLevelTowers

/-! ## Uniform `∀ G ≥ G₀` Canopy Certificates, Floor `j₀` Bound, and Antichain Deficit Bridge -/

section UniformCanopyAndTelescoping

/-- Pre-substitution ACPP Lemma 6.7 canopy concentration bound evaluated at an integer floor
`j₀ : ℕ`: $2e (1 + \frac{\sqrt{3} G}{\tau})(1 + \frac{2\sqrt{j_0}}{\tau} + \frac{2}{\tau^2}) e^{-\tau\sqrt{j_0}}$. -/
noncomputable def canopyConcentrationAt (G τ : ℝ) (j₀ : ℕ) : ℝ :=
  2 * Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
    (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) *
    Real.exp (-τ * Real.sqrt (j₀ : ℝ))

private theorem log_le_sub_one_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ u - 1 := by
  have hpos : 0 < u := by linarith
  have hb := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u - 1) 2
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  have hexp : Real.exp (Real.log u) ≤ Real.exp (u - 1) := by
    rw [Real.exp_log hpos]; linarith
  exact Real.exp_le_exp.mp hexp

private theorem exists_nat_floor_real {x : ℝ} (hx : 0 ≤ x) :
    ∃ j₀ : ℕ, x - 1 < (j₀ : ℝ) ∧ (j₀ : ℝ) ≤ x := by
  classical
  have hex : ∃ n : ℕ, x < (n : ℝ) := exists_nat_gt x
  let M : ℕ := Nat.find hex
  have hM_gt : x < (M : ℝ) := Nat.find_spec hex
  have hM_pos : 1 ≤ M := by
    by_contra h0
    have hz : M = 0 := by omega
    rw [hz, Nat.cast_zero] at hM_gt
    linarith
  let j₀ : ℕ := M - 1
  have hj₀_le : (j₀ : ℝ) ≤ x := le_of_not_gt (Nat.find_min hex (by omega : j₀ < M))
  have hcast : (M : ℝ) = (j₀ : ℝ) + 1 := by
    have : M = j₀ + 1 := by omega
    exact_mod_cast this
  exact ⟨j₀, by linarith, hj₀_le⟩

theorem canopyConcentrationAt_le_canopyConcentration {G τ c_ell : ℝ} {j₀ : ℕ}
    (hG : 1 < G) (hτ : 0 < τ) (hc : 0 < c_ell)
    (hrad : 0 ≤ c_ell - (τ / Real.log G) ^ 2)
    (hj₀_lo : c_ell * (Real.log G) ^ 2 / τ ^ 2 - 1 < (j₀ : ℝ))
    (hj₀_hi : (j₀ : ℝ) ≤ c_ell * (Real.log G) ^ 2 / τ ^ 2) :
    canopyConcentrationAt G τ j₀ ≤ canopyConcentration G τ c_ell := by
  let L := Real.log G
  change 0 ≤ c_ell - (τ / L) ^ 2 at hrad
  change c_ell * L ^ 2 / τ ^ 2 - 1 < (j₀ : ℝ) at hj₀_lo
  change (j₀ : ℝ) ≤ c_ell * L ^ 2 / τ ^ 2 at hj₀_hi
  have hL_pos : 0 < L := Real.log_pos hG
  have hG_pos : 0 < G := by linarith
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have h1 : 1 + Real.sqrt 3 * G / τ = G * (1 / G + Real.sqrt 3 / τ) := by
    field_simp
  have hsqrt_hi : Real.sqrt (j₀ : ℝ) ≤ Real.sqrt c_ell * L / τ := by
    have hnn : 0 ≤ Real.sqrt c_ell * L / τ := by positivity
    have hsq : (Real.sqrt c_ell * L / τ) ^ 2 = c_ell * L ^ 2 / τ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hc)]
    rw [← Real.sqrt_sq hnn, hsq]
    exact Real.sqrt_le_sqrt hj₀_hi
  have h2 : 1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2 ≤
      L * (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) := by
    have hrhs : L * (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) =
        1 + 2 * (Real.sqrt c_ell * L / τ) / τ + 2 / τ ^ 2 := by
      field_simp
    have hdiv : 2 * Real.sqrt (j₀ : ℝ) / τ ≤ 2 * (Real.sqrt c_ell * L / τ) / τ :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hτ)
    linarith
  have hexp : Real.exp (-τ * Real.sqrt (j₀ : ℝ)) ≤
      Real.exp (-Real.sqrt (c_ell - (τ / L) ^ 2) * L) := by
    have hsq1 : (Real.sqrt (c_ell - (τ / L) ^ 2) * L) ^ 2 = c_ell * L ^ 2 - τ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad]
      field_simp
    have hsq2 : (τ * Real.sqrt (j₀ : ℝ)) ^ 2 = τ ^ 2 * (j₀ : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j₀)]
    have hmul := mul_lt_mul_of_pos_left hj₀_lo (sq_pos_of_pos hτ)
    have hsimp : τ ^ 2 * (c_ell * L ^ 2 / τ ^ 2 - 1) = c_ell * L ^ 2 - τ ^ 2 := by
      field_simp
    have hsq_le : (Real.sqrt (c_ell - (τ / L) ^ 2) * L) ^ 2 ≤ (τ * Real.sqrt (j₀ : ℝ)) ^ 2 := by
      linarith
    have hle_prod : Real.sqrt (c_ell - (τ / L) ^ 2) * L ≤ τ * Real.sqrt (j₀ : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (c_ell - (τ / L) ^ 2) * L),
          ← Real.sqrt_sq (by positivity : 0 ≤ τ * Real.sqrt (j₀ : ℝ))]
      exact Real.sqrt_le_sqrt hsq_le
    exact Real.exp_le_exp.mpr (by linarith)
  unfold canopyConcentrationAt canopyConcentration
  change 2 * Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
      (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) ≤
    2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) *
      (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) *
      Real.exp (-Real.sqrt (c_ell - (τ / L) ^ 2) * L)
  have hf1_nn : 0 ≤ 2 * Real.exp 1 * (1 + Real.sqrt 3 * G / τ) := by positivity
  have hf2_nn : 0 ≤ 1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2 := by positivity
  have hpre :
      2 * Real.exp 1 * (1 + Real.sqrt 3 * G / τ) * (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) ≤
      2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) *
        (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) := by
    have h12 := mul_le_mul_of_nonneg_left h2 hf1_nn
    have hre :
        2 * Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
          (L * (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L))) =
        2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) *
          (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) := by
      rw [h1]; ring
    linarith
  have hpre_rhs_nn : 0 ≤ 2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) *
      (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) := by positivity
  exact mul_le_mul hpre hexp (le_of_lt (Real.exp_pos _)) hpre_rhs_nn

theorem canopyDeficit_anti {G₀ G τ c_ell η : ℝ}
    (hG₀ : 1 < G₀) (hG : G₀ ≤ G) (hlog2 : 2 ≤ Real.log G₀)
    (hτ : 0 < τ) (hc : 0 ≤ c_ell)
    (hden₀ : 0 < (1 - η) ^ 2 * G₀ ^ 2 - 1) :
    canopyDeficit G τ c_ell η ≤ canopyDeficit G₀ τ c_ell η := by
  have hG₀_pos : 0 < G₀ := by linarith
  have hG_pos : 0 < G := by linarith
  let t : ℝ := G / G₀
  have ht1 : 1 ≤ t := (one_le_div hG₀_pos).mpr hG
  have ht_pos : 0 < t := by linarith
  have hGt : G = t * G₀ := (div_mul_cancel₀ G (ne_of_gt hG₀_pos)).symm
  let u : ℝ := Real.sqrt t
  have hu1 : 1 ≤ u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
  have hu_pos : 0 < u := by linarith
  have hu_sq : u * u = t := Real.mul_self_sqrt (le_of_lt ht_pos)
  have hlog_t : Real.log t ≤ 2 * (u - 1) := by
    have hlu := log_le_sub_one_of_one_le hu1
    have hlm : Real.log t = Real.log u + Real.log u := by
      rw [← hu_sq, Real.log_mul (ne_of_gt hu_pos) (ne_of_gt hu_pos)]
    linarith
  have hlogG_eq : Real.log G = Real.log t + Real.log G₀ := by
    rw [hGt, Real.log_mul (ne_of_gt ht_pos) (ne_of_gt hG₀_pos)]
  have hlogG_le : Real.log G ≤ u * Real.log G₀ := by
    have hmul : 2 * (u - 1) ≤ Real.log G₀ * (u - 1) :=
      mul_le_mul_of_nonneg_right hlog2 (by linarith)
    linarith
  have hlogG_nn : 0 ≤ Real.log G := le_of_lt (Real.log_pos (by linarith))
  have hlogG_sq : (Real.log G) ^ 2 ≤ t * (Real.log G₀) ^ 2 := by
    have hsq := pow_le_pow_left₀ hlogG_nn hlogG_le 2
    have hrhs : (u * Real.log G₀) ^ 2 = t * (Real.log G₀) ^ 2 := by
      rw [mul_pow, sq u, hu_sq]
    linarith
  have hnum : G * (Real.log G) ^ 2 ≤ t ^ 2 * (G₀ * (Real.log G₀) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlogG_sq (le_of_lt hG_pos)
    have hrhs : G * (t * (Real.log G₀) ^ 2) = t ^ 2 * (G₀ * (Real.log G₀) ^ 2) := by
      rw [hGt]; ring
    linarith
  have hden_ge : t ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1) ≤ (1 - η) ^ 2 * G ^ 2 - 1 := by
    have hdiff : ((1 - η) ^ 2 * G ^ 2 - 1) - t ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1) = t ^ 2 - 1 := by
      rw [hGt]; ring
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    linarith
  have hden_pos : 0 < (1 - η) ^ 2 * G ^ 2 - 1 := lt_of_lt_of_le (mul_pos (sq_pos_of_pos ht_pos) hden₀) hden_ge
  unfold canopyDeficit
  have hstep1 :
      8 * Real.sqrt 3 * c_ell * G * (Real.log G) ^ 2 / (τ ^ 2 * ((1 - η) ^ 2 * G ^ 2 - 1)) ≤
      8 * Real.sqrt 3 * c_ell * (t ^ 2 * (G₀ * (Real.log G₀) ^ 2)) /
        (τ ^ 2 * (t ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1))) := by
    have hnum_all : 8 * Real.sqrt 3 * c_ell * G * (Real.log G) ^ 2 ≤
        8 * Real.sqrt 3 * c_ell * (t ^ 2 * (G₀ * (Real.log G₀) ^ 2)) := by
      have hre : 8 * Real.sqrt 3 * c_ell * G * (Real.log G) ^ 2 =
          (8 * Real.sqrt 3 * c_ell) * (G * (Real.log G) ^ 2) := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left hnum (by positivity)
    have hden_all : τ ^ 2 * (t ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1)) ≤
        τ ^ 2 * ((1 - η) ^ 2 * G ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hden_ge (sq_nonneg τ)
    calc 8 * Real.sqrt 3 * c_ell * G * (Real.log G) ^ 2 / (τ ^ 2 * ((1 - η) ^ 2 * G ^ 2 - 1))
        ≤ 8 * Real.sqrt 3 * c_ell * (t ^ 2 * (G₀ * (Real.log G₀) ^ 2)) /
            (τ ^ 2 * ((1 - η) ^ 2 * G ^ 2 - 1)) :=
          div_le_div_of_nonneg_right hnum_all (by positivity)
      _ ≤ 8 * Real.sqrt 3 * c_ell * (t ^ 2 * (G₀ * (Real.log G₀) ^ 2)) /
            (τ ^ 2 * (t ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_all
  have hcancel :
      8 * Real.sqrt 3 * c_ell * (t ^ 2 * (G₀ * (Real.log G₀) ^ 2)) /
        (τ ^ 2 * (t ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1))) =
      8 * Real.sqrt 3 * c_ell * G₀ * (Real.log G₀) ^ 2 /
        (τ ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1)) := by
    have ht2_ne : t ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ht_pos)
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hd_ne : (1 - η) ^ 2 * G₀ ^ 2 - 1 ≠ 0 := ne_of_gt hden₀
    field_simp
  linarith

theorem canopyConcentration_anti {G₀ G τ c_ell : ℝ}
    (hG₀ : 1 < G₀) (hG : G₀ ≤ G) (hlog1 : 1 ≤ Real.log G₀)
    (hτ : 0 < τ) (hc : 0 ≤ c_ell)
    (hα2 : 4 ≤ c_ell - (τ / Real.log G₀) ^ 2) :
    canopyConcentration G τ c_ell ≤ canopyConcentration G₀ τ c_ell := by
  have hG₀_pos : 0 < G₀ := by linarith
  have hG_pos : 0 < G := by linarith
  let t : ℝ := G / G₀
  have ht1 : 1 ≤ t := (one_le_div hG₀_pos).mpr hG
  have ht_pos : 0 < t := by linarith
  have hGt : G = t * G₀ := (div_mul_cancel₀ G (ne_of_gt hG₀_pos)).symm
  let L₀ : ℝ := Real.log G₀
  let L : ℝ := Real.log G
  change 1 ≤ L₀ at hlog1
  change 4 ≤ c_ell - (τ / L₀) ^ 2 at hα2
  have hL₀_pos : 0 < L₀ := by linarith
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hL_eq : L = Real.log t + L₀ := by
    dsimp [L, L₀]; rw [hGt, Real.log_mul (ne_of_gt ht_pos) (ne_of_gt hG₀_pos)]
  have hL_ge : L₀ ≤ L := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le hL₀_pos hL_ge
  have hlogt_le : Real.log t ≤ t - 1 := log_le_sub_one_of_one_le ht1
  have hL_le : L ≤ t * L₀ := by
    have hmul : (t - 1) * 1 ≤ (t - 1) * L₀ :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith)
    linarith
  have hGL : G * L ≤ t ^ 2 * (G₀ * L₀) := by
    have hmul := mul_le_mul_of_nonneg_left hL_le (le_of_lt hG_pos)
    have hre : G * (t * L₀) = t ^ 2 * (G₀ * L₀) := by rw [hGt]; ring
    linarith
  have hB : 1 / G + Real.sqrt 3 / τ ≤ 1 / G₀ + Real.sqrt 3 / τ := by
    have h1 := one_div_le_one_div_of_le hG₀_pos hG
    linarith
  have hC : 1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L) ≤
      1 / L₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L₀) := by
    have h1 := one_div_le_one_div_of_le hL₀_pos hL_ge
    have h3 : 2 / (τ ^ 2 * L) ≤ 2 / (τ ^ 2 * L₀) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos (sq_pos_of_pos hτ) hL₀_pos)
        (mul_le_mul_of_nonneg_left hL_ge (sq_nonneg τ))
    linarith
  let α₀ : ℝ := Real.sqrt (c_ell - (τ / L₀) ^ 2)
  let α : ℝ := Real.sqrt (c_ell - (τ / L) ^ 2)
  have hα₀_ge2 : 2 ≤ α₀ := by
    dsimp [α₀]
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hα2
  have hα_ge : α₀ ≤ α := by
    dsimp only [α₀, α]
    have hdiv : τ / L ≤ τ / L₀ := div_le_div_of_nonneg_left (le_of_lt hτ) hL₀_pos hL_ge
    have hsq : (τ / L) ^ 2 ≤ (τ / L₀) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (le_of_lt hτ) (le_of_lt hL_pos)) hdiv 2
    exact Real.sqrt_le_sqrt (by linarith)
  have hexp_diff : 2 * Real.log t ≤ α * L - α₀ * L₀ := by
    have h1 : α₀ * L ≤ α * L := mul_le_mul_of_nonneg_right hα_ge (le_of_lt hL_pos)
    have h2 : 2 * Real.log t ≤ α₀ * Real.log t := mul_le_mul_of_nonneg_right hα₀_ge2 hlogt_nn
    have h3 : α₀ * L - α₀ * L₀ = α₀ * Real.log t := by rw [hL_eq]; ring
    linarith
  have hexp_t2 : Real.exp (2 * Real.log t) = t ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log ht_pos, sq]
  have hexp_le : Real.exp (-α * L) ≤ Real.exp (-α₀ * L₀) / t ^ 2 := by
    have hrhs : Real.exp (-α₀ * L₀) / t ^ 2 = Real.exp (-α₀ * L₀ - 2 * Real.log t) := by
      rw [Real.exp_sub, hexp_t2]
    rw [hrhs]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold canopyConcentration
  change 2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) *
      (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) * Real.exp (-α * L) ≤
    2 * Real.exp 1 * G₀ * L₀ * (1 / G₀ + Real.sqrt 3 / τ) *
      (1 / L₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L₀)) * Real.exp (-α₀ * L₀)
  have hA : 2 * Real.exp 1 * G * L ≤ t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) := by
    have hm := mul_le_mul_of_nonneg_left hGL (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
    have h1 : 2 * Real.exp 1 * G * L = (2 * Real.exp 1) * (G * L) := by ring
    have h2 : t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) = (2 * Real.exp 1) * (t ^ 2 * (G₀ * L₀)) := by ring
    rw [h1, h2]
    exact hm
  have hB_nn : 0 ≤ 1 / G + Real.sqrt 3 / τ := by positivity
  have hC_nn : 0 ≤ 1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L) := by positivity
  have hA_hi_nn : 0 ≤ t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) := by positivity
  have hAB : 2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) ≤
      t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) * (1 / G₀ + Real.sqrt 3 / τ) :=
    mul_le_mul hA hB hB_nn hA_hi_nn
  have hAB_hi_nn : 0 ≤ t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) * (1 / G₀ + Real.sqrt 3 / τ) := by positivity
  have hABC : 2 * Real.exp 1 * G * L * (1 / G + Real.sqrt 3 / τ) *
      (1 / L + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L)) ≤
      t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) * (1 / G₀ + Real.sqrt 3 / τ) *
        (1 / L₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L₀)) :=
    mul_le_mul hAB hC hC_nn hAB_hi_nn
  have hABC_hi_nn : 0 ≤ t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) * (1 / G₀ + Real.sqrt 3 / τ) *
      (1 / L₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L₀)) := by positivity
  have hfull := mul_le_mul hABC hexp_le (le_of_lt (Real.exp_pos _)) hABC_hi_nn
  have hcancel :
      t ^ 2 * (2 * Real.exp 1 * G₀ * L₀) * (1 / G₀ + Real.sqrt 3 / τ) *
        (1 / L₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L₀)) *
        (Real.exp (-α₀ * L₀) / t ^ 2) =
      2 * Real.exp 1 * G₀ * L₀ * (1 / G₀ + Real.sqrt 3 / τ) *
        (1 / L₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * L₀)) * Real.exp (-α₀ * L₀) := by
    have ht2_ne : t ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ht_pos)
    field_simp
  linarith

private theorem ten_lt_log_of_ge {G : ℝ} (hG : 38900000 ≤ G) :
    (10 : ℝ) < Real.log G := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have he3 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hpow : Real.exp 10 = (Real.exp 1) ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt : (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ he3 (le_of_lt (Real.exp_pos 1)) (by decide)
  rw [hpow]
  have h310 : (3 : ℝ) ^ 10 < 38900000 := by norm_num
  linarith

private theorem canopy_uniform_step {G₀ G τ c_ell η target : ℝ}
    (hG₀_big : 38900000 ≤ G₀) (hG : G₀ ≤ G)
    (hτ_pos : 0 < τ) (hτ_lt1 : τ < 1) (hc_ge5 : 5 ≤ c_ell)
    (hden₀ : 0 < (1 - η) ^ 2 * G₀ ^ 2 - 1)
    (hbase : canopyConcentration G₀ τ c_ell < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2) ∧
      canopyDeficit G₀ τ c_ell η < τ ∧
      target < Real.exp (-1) - τ) :
    (∃ j₀ : ℕ,
      c_ell * (Real.log G) ^ 2 / τ ^ 2 - 1 < (j₀ : ℝ) ∧
      (j₀ : ℝ) ≤ c_ell * (Real.log G) ^ 2 / τ ^ 2 ∧
      canopyConcentrationAt G τ j₀ ≤ canopyConcentration G τ c_ell) ∧
    canopyConcentration G τ c_ell < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2) ∧
    canopyDeficit G τ c_ell η < τ ∧
    target < Real.exp (-1) - τ := by
  have hlogG₀ : 10 < Real.log G₀ := ten_lt_log_of_ge hG₀_big
  have hlogG : 10 < Real.log G := ten_lt_log_of_ge (le_trans hG₀_big hG)
  have hτ_div₀ : (τ / Real.log G₀) ^ 2 ≤ 1 := by
    have h1 : τ / Real.log G₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h0 : 0 ≤ τ / Real.log G₀ := div_nonneg (le_of_lt hτ_pos) (by linarith)
    nlinarith
  have hτ_div : (τ / Real.log G) ^ 2 ≤ 1 := by
    have h1 : τ / Real.log G ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h0 : 0 ≤ τ / Real.log G := div_nonneg (le_of_lt hτ_pos) (by linarith)
    nlinarith
  have hconc_le : canopyConcentration G τ c_ell ≤ canopyConcentration G₀ τ c_ell :=
    canopyConcentration_anti (by linarith) hG (by linarith) hτ_pos (by linarith) (by linarith)
  have hdef_le : canopyDeficit G τ c_ell η ≤ canopyDeficit G₀ τ c_ell η :=
    canopyDeficit_anti (by linarith) hG (by linarith) hτ_pos (by linarith) hden₀
  have hc_pos : 0 < c_ell := by linarith
  rcases exists_nat_floor_real (by positivity : 0 ≤ c_ell * (Real.log G) ^ 2 / τ ^ 2) with
    ⟨j₀, hj₀_lo, hj₀_hi⟩
  have hfloor := canopyConcentrationAt_le_canopyConcentration (by linarith) hτ_pos (by linarith)
    (by linarith) hj₀_lo hj₀_hi
  exact ⟨⟨j₀, hj₀_lo, hj₀_hi, hfloor⟩, lt_of_le_of_lt hconc_le hbase.1,
    lt_of_le_of_lt hdef_le hbase.2.1, hbase.2.2⟩

/-- **Theorem 7(2) Uniform `∀ G ≥ G₀` Canopy Certificates & Floor-`j₀` Justification (`tightened_canopy_uniform`)**:
Upgrades `tightened_canopy_certificates` from the three endpoint constants $G_0$ to EVERY
$G \ge G_0$ across all three regimes ($1/3$, $C_{\mathrm{BFT}} + 1/700$, $C_{\mathrm{BFT}} + 10^{-5}$),
including explicit integer floor $j_0 = \lfloor c_\ell (\log G)^2 / \tau^2 \rfloor$ justification
`canopyConcentrationAt G τ j₀ ≤ canopyConcentration G τ c_ell`. -/
theorem tightened_canopy_uniform :
    (∀ G : ℝ, 982000000 ≤ G →
      (∃ j₀ : ℕ,
        (31 / 5 : ℝ) * (Real.log G) ^ 2 / (17273 / 500000 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (31 / 5 : ℝ) * (Real.log G) ^ 2 / (17273 / 500000 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (17273 / 500000) j₀ ≤ canopyConcentration G (17273 / 500000) (31 / 5)) ∧
      canopyConcentration G (17273 / 500000) (31 / 5) <
        (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2 / (1 + (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2) ∧
      canopyDeficit G (17273 / 500000) (31 / 5) (1 / 25) < 17273 / 500000 ∧
      (1 / 3 : ℝ) < Real.exp (-1) - 17273 / 500000) ∧
    (∀ G : ℝ, 40800000 ≤ G →
      (∃ j₀ : ℕ,
        (59 / 10 : ℝ) * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (59 / 10 : ℝ) * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (90057 / 1000000) j₀ ≤ canopyConcentration G (90057 / 1000000) (59 / 10)) ∧
      canopyConcentration G (90057 / 1000000) (59 / 10) <
        (1 / 22 : ℝ) ^ 2 * (90057 / 1000000 : ℝ) ^ 2 / (1 + (1 / 22 : ℝ) ^ 2 * (90057 / 1000000 : ℝ) ^ 2) ∧
      canopyDeficit G (90057 / 1000000) (59 / 10) (1 / 22) < 90057 / 1000000 ∧
      cBFT + 1 / 700 < Real.exp (-1) - 90057 / 1000000) ∧
    (∀ G : ℝ, 38900000 ≤ G →
      (∃ j₀ : ℕ,
        (59 / 10 : ℝ) * (Real.log G) ^ 2 / (22869 / 250000 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (59 / 10 : ℝ) * (Real.log G) ^ 2 / (22869 / 250000 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (22869 / 250000) j₀ ≤ canopyConcentration G (22869 / 250000) (59 / 10)) ∧
      canopyConcentration G (22869 / 250000) (59 / 10) <
        (1 / 22 : ℝ) ^ 2 * (22869 / 250000 : ℝ) ^ 2 / (1 + (1 / 22 : ℝ) ^ 2 * (22869 / 250000 : ℝ) ^ 2) ∧
      canopyDeficit G (22869 / 250000) (59 / 10) (1 / 22) < 22869 / 250000 ∧
      cBFT + 1 / 100000 < Real.exp (-1) - 22869 / 250000) := by
  rcases tightened_canopy_certificates with ⟨h1, h2, h3⟩
  refine ⟨fun G hG => ?_, fun G hG => ?_, fun G hG => ?_⟩
  · exact canopy_uniform_step (by norm_num) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1
  · exact canopy_uniform_step (by norm_num) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  · exact canopy_uniform_step (by norm_num) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3

/-- **Free-`η` Antichain Telescoping to `canopyDeficit` Bridge**:
Connects `exists_adjacent_antichain_pair_bound` directly to `canopyDeficit G τ c_ell η`:
whenever an antichain of size $b \ge 2$ satisfies $(1 - \eta) G \le 2b - 1$, height span
$h_{b - 1} - h_0 \le c_\ell G (\log G)^2 / \tau^2$, ACPP weight sum $\sum a_i \ge b^2 / 2$,
and adjacent-pair balance lower bounds $\delta \ge e^{-1} - \sqrt{3}(h_{j+1}-h_j)/\max(a_j, a_{j+1})$,
we obtain $e^{-1} - \texttt{canopyDeficit } G\, \tau\, c_\ell\, \eta \le \delta$. -/
theorem canopy_deficit_from_antichain_telescoping {b : ℕ} (hb : 2 ≤ b)
    (h a : Fin b → ℝ) {G τ c_ell η δ : ℝ}
    (hτ : 0 < τ) (hη_lt : η < 1) (hG : 1 < G)
    (hden_pos : 0 < (1 - η) ^ 2 * G ^ 2 - 1)
    (hspan_nn : h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ ≤
      h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩)
    (hspan_ub : h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩ -
      h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ ≤
      c_ell * G * (Real.log G) ^ 2 / τ ^ 2)
    (ha_pos : ∀ i, 0 < a i)
    (ha_sum : (b : ℝ) ^ 2 / 2 ≤ ∑ i : Fin b, a i)
    (hb_ge : (1 - η) * G ≤ 2 * (b : ℝ) - 1)
    (hbal : ∀ j : Fin (b - 1),
      Real.exp (-1) -
        Real.sqrt 3 *
          ((h ⟨j.val + 1,
             Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
               (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩ -
            h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le b 1)⟩) /
           max (a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le b 1)⟩)
               (a ⟨j.val + 1,
                 Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
                   (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩)) ≤ δ) :
    Real.exp (-1) - canopyDeficit G τ c_ell η ≤ δ := by
  rcases exists_adjacent_antichain_pair_bound hb h a hspan_nn ha_pos ha_sum with ⟨j, hj⟩
  have hbj := hbal j
  have hb_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have hbb_ge : ((1 - η) ^ 2 * G ^ 2 - 1) / 4 ≤ (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ (1 - η) * G := mul_nonneg (by linarith) (by linarith)
    have hsq := pow_le_pow_left₀ hnn hb_ge 2
    have h1 : ((1 - η) * G) ^ 2 = (1 - η) ^ 2 * G ^ 2 := by ring
    have h2 : (2 * (b : ℝ) - 1) ^ 2 = 4 * ((b : ℝ) * ((b : ℝ) - 1)) + 1 := by ring
    rw [hb_cast]
    linarith
  have hden4_pos : 0 < ((1 - η) ^ 2 * G ^ 2 - 1) / 4 := by linarith
  have hbb_pos : 0 < (b : ℝ) * ((b - 1 : ℕ) : ℝ) := lt_of_lt_of_le hden4_pos hbb_ge
  have hspan_nonneg : 0 ≤ h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩ -
      h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ := by linarith
  have hratio_le :
      2 * (h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩ -
        h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) ≤
      2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / (((1 - η) ^ 2 * G ^ 2 - 1) / 4) := by
    calc 2 * (h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩ -
            h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ))
        ≤ 2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / ((b : ℝ) * ((b - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hbb_pos)
      _ ≤ 2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / (((1 - η) ^ 2 * G ^ 2 - 1) / 4) :=
          div_le_div_of_nonneg_left (by linarith [hspan_ub]) hden4_pos hbb_ge
  have hmul_s3 :
      Real.sqrt 3 *
        ((h ⟨j.val + 1,
           Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
             (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩ -
          h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le b 1)⟩) /
         max (a ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le b 1)⟩)
             (a ⟨j.val + 1,
               Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
                 (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩)) ≤
      canopyDeficit G τ c_ell η := by
    have hstep := mul_le_mul_of_nonneg_left (le_trans hj hratio_le) (Real.sqrt_nonneg 3)
    have heq :
        Real.sqrt 3 * (2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / (((1 - η) ^ 2 * G ^ 2 - 1) / 4)) =
        canopyDeficit G τ c_ell η := by
      unfold canopyDeficit
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ
      have hd_ne : (1 - η) ^ 2 * G ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
      field_simp; ring
    linarith
  linarith

end UniformCanopyAndTelescoping

/-! ## Adapted ACPP Claim 2.5 → `caseDQuad`, Rigid-Structure Recovery, Claim 4.3 Displacement, and Small-Range Poset Bridge -/

section AdaptedACPPGlue

/-- Unrelaxed ACPP Claim 2.5 piecewise function
$F(s) = \max\bigl(\frac{7}{2}\sqrt{s^2 + \frac{1}{4}} - \frac{1}{4},\; \frac{7}{2} s\bigr)$. -/
noncomputable def acppClaim25F (s : ℝ) : ℝ :=
  max ((7 / 2 : ℝ) * Real.sqrt (s ^ 2 + 1 / 4) - 1 / 4) ((7 / 2 : ℝ) * s)

/-- **Monotonicity of Unrelaxed ACPP Claim 2.5's `F(s)` and Antitonicity of `R ↦ F(1 - R / S)`**:
1. `acppClaim25F` is strictly increasing on `[0, ∞)`;
2. For `0 < S` and `0 ≤ R₁ ≤ R₂ ≤ S`, `acppClaim25F (1 - R₂ / S) ≤ acppClaim25F (1 - R₁ / S)`,
   justifying substituting any lower bound `p ≤ R` (such as ACPP eq. (2.6)'s triple probability)
   into `S * (9 + acppClaim25F (1 - R / S))`. -/
theorem acppClaim25F_strictMono_and_antitone_R :
    (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ → acppClaim25F s₁ < acppClaim25F s₂) ∧
    (∀ R₁ R₂ S : ℝ, 0 < S → 0 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ S →
      acppClaim25F (1 - R₂ / S) ≤ acppClaim25F (1 - R₁ / S)) := by
  have hstrict : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ → acppClaim25F s₁ < acppClaim25F s₂ := by
    intro s₁ s₂ hs₁ hlt
    unfold acppClaim25F
    have hsq : s₁ ^ 2 + 1 / 4 < s₂ ^ 2 + 1 / 4 := by nlinarith
    have hsqrt : Real.sqrt (s₁ ^ 2 + 1 / 4) < Real.sqrt (s₂ ^ 2 + 1 / 4) :=
      Real.sqrt_lt_sqrt (by positivity) hsq
    have h1 : (7 / 2 : ℝ) * Real.sqrt (s₁ ^ 2 + 1 / 4) - 1 / 4 <
        (7 / 2 : ℝ) * Real.sqrt (s₂ ^ 2 + 1 / 4) - 1 / 4 := by linarith
    have h2 : (7 / 2 : ℝ) * s₁ < (7 / 2 : ℝ) * s₂ := by linarith
    exact max_lt (lt_of_lt_of_le h1 (le_max_left _ _)) (lt_of_lt_of_le h2 (le_max_right _ _))
  refine ⟨hstrict, ?_⟩
  intro R₁ R₂ S hS _ hR₁₂ hR₂S
  have hs₂_nn : 0 ≤ 1 - R₂ / S := by
    have hdiv : R₂ / S ≤ 1 := (div_le_one hS).mpr hR₂S
    linarith
  have hs_le : 1 - R₂ / S ≤ 1 - R₁ / S := by
    have hdiv : R₁ / S ≤ R₂ / S := div_le_div_of_nonneg_right hR₁₂ (le_of_lt hS)
    linarith
  rcases eq_or_lt_of_le hs_le with heq | hlt
  · rw [heq]
  · exact le_of_lt (hstrict _ _ hs₂_nn hlt)

/-- **Adapted ACPP Claim 2.5 → Exact `caseDQuad` Quadratic Branch**:
For $R, S \in \mathbb{Q}$ with $0 < S < \frac{4}{5}$ and $0 \le R \le S$:
1. On $s = 1 - R / S \in [0, 1]$, `acppClaim25F s` selects its square-root branch
   $\frac{7}{2}\sqrt{s^2 + \frac{1}{4}} - \frac{1}{4}$;
2. Unrelaxed ACPP Claim 2.5 ($7 \le S(9 + F(1 - R / S))$) implies `caseDQuad R S ≤ 0`
   (yielding the $\frac{309}{2500} = 0.1236$ linear gain);
3. $\frac{1}{5 + 3\sqrt{5}} < \frac{309}{2500}$ (strictly exceeding ACPP's published linear gain). -/
theorem acpp_claim25_imp_caseDQuad {R S : ℚ}
    (hS_pos : 0 < S) (hS_hi : S < (4 : ℚ) / 5) (hR_nn : 0 ≤ R) (hR_le : R ≤ S)
    (hclaim : (7 : ℝ) ≤ (S : ℝ) * (9 + acppClaim25F (1 - (R : ℝ) / (S : ℝ)))) :
    acppClaim25F (1 - (R : ℝ) / (S : ℝ)) =
      (7 / 2 : ℝ) * Real.sqrt ((1 - (R : ℝ) / (S : ℝ)) ^ 2 + 1 / 4) - 1 / 4 ∧
    caseDQuad R S ≤ 0 ∧
    (1 : ℝ) / (5 + 3 * Real.sqrt 5) < (309 / 2500 : ℝ) := by
  have hS_pos_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hS_hi_r : (S : ℝ) < (4 / 5 : ℝ) := by
    have h : (S : ℝ) < ((4 / 5 : ℚ) : ℝ) := Rat.cast_strictMono hS_hi
    push_cast at h; exact h
  have hR_nn_r : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_nn
  have hR_le_r : (R : ℝ) ≤ (S : ℝ) := Rat.cast_mono hR_le
  let s : ℝ := 1 - (R : ℝ) / (S : ℝ)
  have hs_lo : 0 ≤ s := by
    dsimp [s]
    have hdiv : (R : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS_pos_r).mpr hR_le_r
    linarith
  have hs_hi : s ≤ 1 := by
    dsimp [s]
    have hdiv : 0 ≤ (R : ℝ) / (S : ℝ) := div_nonneg hR_nn_r (le_of_lt hS_pos_r)
    linarith
  have hbranch : (7 / 2 : ℝ) * s ≤ (7 / 2 : ℝ) * Real.sqrt (s ^ 2 + 1 / 4) - 1 / 4 := by
    have hsq_lt : (7 * s + 1 / 2) ^ 2 ≤ (7 * Real.sqrt (s ^ 2 + 1 / 4)) ^ 2 := by
      have hsq_r : (Real.sqrt (s ^ 2 + 1 / 4)) ^ 2 = s ^ 2 + 1 / 4 :=
        Real.sq_sqrt (by positivity)
      have hdiff : (7 * Real.sqrt (s ^ 2 + 1 / 4)) ^ 2 - (7 * s + 1 / 2) ^ 2 =
          49 * (Real.sqrt (s ^ 2 + 1 / 4)) ^ 2 - (49 * s ^ 2 + 7 * s + 1 / 4) := by ring
      rw [hsq_r] at hdiff
      linarith
    have hlin : 7 * s + 1 / 2 ≤ 7 * Real.sqrt (s ^ 2 + 1 / 4) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 7 * s + 1 / 2),
          ← Real.sqrt_sq (by positivity : 0 ≤ 7 * Real.sqrt (s ^ 2 + 1 / 4))]
      exact Real.sqrt_le_sqrt hsq_lt
    linarith
  have hF_eq : acppClaim25F s = (7 / 2 : ℝ) * Real.sqrt (s ^ 2 + 1 / 4) - 1 / 4 :=
    max_eq_left hbranch
  have hquad_r : (caseDQuad R S : ℝ) ≤ 0 := by
    change (7 : ℝ) ≤ (S : ℝ) * (9 + acppClaim25F s) at hclaim
    rw [hF_eq] at hclaim
    have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos_r
    have hexp : (S : ℝ) * (9 + ((7 / 2 : ℝ) * Real.sqrt (s ^ 2 + 1 / 4) - 1 / 4)) =
        (35 / 4 : ℝ) * (S : ℝ) + (7 / 2 : ℝ) * ((S : ℝ) * Real.sqrt (s ^ 2 + 1 / 4)) := by ring
    have hlin : 4 - 5 * (S : ℝ) ≤ 2 * ((S : ℝ) * Real.sqrt (s ^ 2 + 1 / 4)) := by
      linarith
    have h45_pos : 0 ≤ 4 - 5 * (S : ℝ) := by linarith
    have hsq := pow_le_pow_left₀ h45_pos hlin 2
    have hrhs_sq : (2 * ((S : ℝ) * Real.sqrt (s ^ 2 + 1 / 4))) ^ 2 =
        5 * (S : ℝ) ^ 2 - 8 * (S : ℝ) * (R : ℝ) + 4 * (R : ℝ) ^ 2 := by
      have hsr : (Real.sqrt (s ^ 2 + 1 / 4)) ^ 2 = s ^ 2 + 1 / 4 := Real.sq_sqrt (by positivity)
      have h1 : (2 * ((S : ℝ) * Real.sqrt (s ^ 2 + 1 / 4))) ^ 2 =
          4 * (S : ℝ) ^ 2 * (Real.sqrt (s ^ 2 + 1 / 4)) ^ 2 := by ring
      rw [h1, hsr]
      dsimp [s]
      field_simp
      ring
    rw [hrhs_sq] at hsq
    unfold caseDQuad
    push_cast
    have hid : 4 * (5 * (S : ℝ) ^ 2 - 2 * (5 - (R : ℝ)) * (S : ℝ) + (4 - (R : ℝ) ^ 2)) =
        (4 - 5 * (S : ℝ)) ^ 2 - (5 * (S : ℝ) ^ 2 - 8 * (S : ℝ) * (R : ℝ) + 4 * (R : ℝ) ^ 2) := by
      ring
    linarith
  have hquad : caseDQuad R S ≤ 0 := by exact_mod_cast hquad_r
  have hgain : (1 : ℝ) / (5 + 3 * Real.sqrt 5) < (309 / 2500 : ℝ) := by
    have hs5 := sqrt5_rat_bracket.1
    unfold sqrt5Lo at hs5
    push_cast at hs5
    have hden_pos : 0 < 5 + 3 * Real.sqrt 5 := by linarith
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2500)]
    linarith
  exact ⟨hF_eq, hquad, hgain⟩

/-- **Pure-Kernel Adjacent-Inversion Rigid-Structure Recovery (ACPP Case D Bridge)**:
On any finite poset `P` with `P.lt x z`, `P.incomp x y`, `P.incomp y z`, covering condition
`∀ w, ¬ (P.lt x w ∧ P.lt w z)`, and zero adjacent-inversion triple counts
`∀ w, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0`:
1. $U_P(y) \subseteq U_P(x)$, $D_P(x) \subseteq D_P(y)$, $U_P(z) \subseteq U_P(y)$, and
   $D_P(y) \subseteq D_P(z)$;
2. $\Pi_P(y) = \{x, z\}$;
3. $\texttt{avgRank0 } P\, y = |D_P(y)| + 1 - \mathbb{P}[y \prec x] + \mathbb{P}[z \prec y]$. -/
theorem adjacent_inversions_imp_rigid_structure {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y z : V}
    (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z)
    (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
    (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0) :
    (∀ w : V, P.lt y w → P.lt x w) ∧
    (∀ w : V, P.lt w x → P.lt w y) ∧
    (∀ w : V, P.lt z w → P.lt y w) ∧
    (∀ w : V, P.lt w y → P.lt w z) ∧
    incompNbhd P y = {x, z} ∧
    avgRank0 P y = ((lowerSet P y).card : ℚ) + 1 - pairProb P y x + pairProb P z y := by
  have htriple_zero_imp : ∀ (a w b : V), tripleBefore P a w b = 0 →
      ∀ σ ∈ linearExtensions P, ¬ (σ a < σ w ∧ σ w < σ b) := by
    intro a w b h0 σ hσ hlt
    have hpos : 0 < tripleBefore P a w b :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, hlt⟩⟩
    omega
  have hUy : ∀ w : V, P.lt y w → P.lt x w := by
    intro w hyw
    by_contra hnot
    have hnot_le : ¬ P.le x w := by
      rw [P.le_iff_eq_or_lt]
      rintro (rfl | hlt)
      · exact hxy.2.2 hyw
      · exact hnot hlt
    have hpos := extCount_pos (P.addOrder w x hnot_le)
    rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
    have hσ_le := mem_linearExtensions.mp hσ
    have hσP : σ ∈ linearExtensions P :=
      mem_linearExtensions.mpr fun a b hab => hσ_le a b (Or.inl hab)
    have hσ_yw : σ y < σ w := (mem_linearExtensions.mp hσP) y w hyw
    have hσ_wx : σ w < σ x := hσ_le w x (Or.inr ⟨P.le_refl w, P.le_refl x⟩)
    exact htriple_zero_imp y w x (htrip w).1 σ hσP ⟨hσ_yw, hσ_wx⟩
  have hDx : ∀ w : V, P.lt w x → P.lt w y := by
    intro w hwx
    by_contra hnot
    have hnot_le : ¬ P.le w y := by
      rw [P.le_iff_eq_or_lt]
      rintro (rfl | hlt)
      · exact hxy.2.2 hwx
      · exact hnot hlt
    have hpos := extCount_pos (P.addOrder y w hnot_le)
    rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
    have hσ_le := mem_linearExtensions.mp hσ
    have hσP : σ ∈ linearExtensions P :=
      mem_linearExtensions.mpr fun a b hab => hσ_le a b (Or.inl hab)
    have hσ_yw : σ y < σ w := hσ_le y w (Or.inr ⟨P.le_refl y, P.le_refl w⟩)
    have hσ_wx : σ w < σ x := (mem_linearExtensions.mp hσP) w x hwx
    exact htriple_zero_imp y w x (htrip w).1 σ hσP ⟨hσ_yw, hσ_wx⟩
  have hUz : ∀ w : V, P.lt z w → P.lt y w := by
    intro w hzw
    by_contra hnot
    have hnot_le : ¬ P.le y w := by
      rw [P.le_iff_eq_or_lt]
      rintro (rfl | hlt)
      · exact hyz.2.2 hzw
      · exact hnot hlt
    have hpos := extCount_pos (P.addOrder w y hnot_le)
    rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
    have hσ_le := mem_linearExtensions.mp hσ
    have hσP : σ ∈ linearExtensions P :=
      mem_linearExtensions.mpr fun a b hab => hσ_le a b (Or.inl hab)
    have hσ_zw : σ z < σ w := (mem_linearExtensions.mp hσP) z w hzw
    have hσ_wy : σ w < σ y := hσ_le w y (Or.inr ⟨P.le_refl w, P.le_refl y⟩)
    exact htriple_zero_imp z w y (htrip w).2 σ hσP ⟨hσ_zw, hσ_wy⟩
  have hDy : ∀ w : V, P.lt w y → P.lt w z := by
    intro w hwy
    by_contra hnot
    have hnot_le : ¬ P.le w z := by
      rw [P.le_iff_eq_or_lt]
      rintro (rfl | hlt)
      · exact hyz.2.2 hwy
      · exact hnot hlt
    have hpos := extCount_pos (P.addOrder z w hnot_le)
    rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
    have hσ_le := mem_linearExtensions.mp hσ
    have hσP : σ ∈ linearExtensions P :=
      mem_linearExtensions.mpr fun a b hab => hσ_le a b (Or.inl hab)
    have hσ_zw : σ z < σ w := hσ_le z w (Or.inr ⟨P.le_refl z, P.le_refl w⟩)
    have hσ_wy : σ w < σ y := (mem_linearExtensions.mp hσP) w y hwy
    exact htriple_zero_imp z w y (htrip w).2 σ hσP ⟨hσ_zw, hσ_wy⟩
  have hnbhd : incompNbhd P y = {x, z} := by
    ext w
    rw [incompNbhd, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨_, hinc_yw⟩
      by_contra hne_xz
      have hwx : w ≠ x := fun h => hne_xz (Or.inl h)
      have hwz : w ≠ z := fun h => hne_xz (Or.inr h)
      by_cases hxw : P.lt x w
      · have hnot_wz : ¬ P.lt w z := fun hwz_lt => hcov w ⟨hxw, hwz_lt⟩
        have hnot_le_wz : ¬ P.le w z := by
          rw [P.le_iff_eq_or_lt]
          rintro (h | h); exact hwz h; exact hnot_wz h
        let P₁ := P.addOrder z w hnot_le_wz
        have hnot_le_yw : ¬ P₁.le y w := by
          rw [P₁.le_iff_eq_or_lt]
          rintro (hyw_eq | hlt1)
          · exact hinc_yw.1 hyw_eq
          · rcases (P.addOrder_lt z w hnot_le_wz y w).mp hlt1 with hltP | ⟨hyz_le, _⟩
            · exact hinc_yw.2.1 hltP
            · rcases P.le_iff_eq_or_lt.mp hyz_le with heq | hlt
              · exact hyz.1 heq
              · exact hyz.2.1 hlt
        let P₂ := P₁.addOrder w y hnot_le_yw
        rcases Finset.card_pos.mp (extCount_pos P₂) with ⟨σ, hσ⟩
        have hσ₂ := mem_linearExtensions.mp hσ
        have hσ₁ : IsLinearExtension P₁ σ := fun a b hab => hσ₂ a b (Or.inl hab)
        have hσP : σ ∈ linearExtensions P :=
          mem_linearExtensions.mpr fun a b hab => hσ₁ a b (Or.inl hab)
        have hσ_zw : σ z < σ w := hσ₁ z w (Or.inr ⟨P.le_refl z, P.le_refl w⟩)
        have hσ_wy : σ w < σ y := hσ₂ w y (Or.inr ⟨P₁.le_refl w, P₁.le_refl y⟩)
        exact htriple_zero_imp z w y (htrip w).2 σ hσP ⟨hσ_zw, hσ_wy⟩
      · have hnot_le_wy : ¬ P.le w y := by
          rw [P.le_iff_eq_or_lt]
          rintro (h | h); exact hinc_yw.1 h.symm; exact hinc_yw.2.2 h
        let P₁ := P.addOrder y w hnot_le_wy
        have hnot_le_xw : ¬ P₁.le x w := by
          rw [P₁.le_iff_eq_or_lt]
          rintro (hxw_eq | hlt1)
          · exact hwx hxw_eq.symm
          · rcases (P.addOrder_lt y w hnot_le_wy x w).mp hlt1 with hltP | ⟨hxy_le, _⟩
            · exact hxw hltP
            · rcases P.le_iff_eq_or_lt.mp hxy_le with heq | hlt
              · exact hxy.1 heq
              · exact hxy.2.1 hlt
        let P₂ := P₁.addOrder w x hnot_le_xw
        rcases Finset.card_pos.mp (extCount_pos P₂) with ⟨σ, hσ⟩
        have hσ₂ := mem_linearExtensions.mp hσ
        have hσ₁ : IsLinearExtension P₁ σ := fun a b hab => hσ₂ a b (Or.inl hab)
        have hσP : σ ∈ linearExtensions P :=
          mem_linearExtensions.mpr fun a b hab => hσ₁ a b (Or.inl hab)
        have hσ_yw : σ y < σ w := hσ₁ y w (Or.inr ⟨P.le_refl y, P.le_refl w⟩)
        have hσ_wx : σ w < σ x := hσ₂ w x (Or.inr ⟨P₁.le_refl w, P₁.le_refl x⟩)
        exact htriple_zero_imp y w x (htrip w).1 σ hσP ⟨hσ_yw, hσ_wx⟩
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_univ _, P.incomp_symm hxy⟩
      · exact ⟨Finset.mem_univ _, hyz⟩
  have hrank : avgRank0 P y = ((lowerSet P y).card : ℚ) + 1 - pairProb P y x + pairProb P z y := by
    have hxz_ne : x ≠ z := P.ne_of_lt hxz
    have hper : ∀ σ ∈ linearExtensions P,
        ((σ y).val : ℚ) = ((lowerSet P y).card : ℚ) +
          (if σ x < σ y then (1 : ℚ) else 0) + (if σ z < σ y then (1 : ℚ) else 0) := by
      intro σ hσ_mem
      have hσ := mem_linearExtensions.mp hσ_mem
      let B : Finset V := Finset.univ.filter (fun u : V => σ u < σ y)
      let Ix : Finset V := if σ x < σ y then {x} else ∅
      let Iz : Finset V := if σ z < σ y then {z} else ∅
      have hB_eq : B = lowerSet P y ∪ Ix ∪ Iz := by
        ext u
        simp only [B, lowerSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt_σ
          have huy_ne : y ≠ u := fun h => ne_of_lt hlt_σ (congrArg σ h.symm)
          have hnot_yu : ¬ P.lt y u := fun hyu => lt_asymm hlt_σ (hσ y u hyu)
          by_cases huy : P.lt u y
          · exact Or.inl (Or.inl huy)
          · have hu_inc : u ∈ incompNbhd P y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, huy_ne, hnot_yu, huy⟩
            rw [hnbhd, Finset.mem_insert, Finset.mem_singleton] at hu_inc
            rcases hu_inc with rfl | rfl
            · left; right; dsimp [Ix]; rw [if_pos hlt_σ]; exact Finset.mem_singleton_self _
            · right; dsimp [Iz]; rw [if_pos hlt_σ]; exact Finset.mem_singleton_self _
        · rintro ((huy | hux) | huz)
          · exact hσ u y huy
          · dsimp [Ix] at hux
            split_ifs at hux with h
            · rw [Finset.mem_singleton.mp hux]; exact h
            · exact False.elim (Finset.notMem_empty u hux)
          · dsimp [Iz] at huz
            split_ifs at huz with h
            · rw [Finset.mem_singleton.mp huz]; exact h
            · exact False.elim (Finset.notMem_empty u huz)
      have hdisj1 : Disjoint (lowerSet P y) Ix := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        dsimp [Ix] at hu2
        split_ifs at hu2 with h
        · rw [Finset.mem_singleton.mp hu2] at hu1
          rw [lowerSet, Finset.mem_filter] at hu1
          exact hxy.2.1 hu1.2
        · exact Finset.notMem_empty u hu2
      have hdisj2 : Disjoint (lowerSet P y ∪ Ix) Iz := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        dsimp [Iz] at hu2
        split_ifs at hu2 with h
        · rw [Finset.mem_singleton.mp hu2] at hu1
          rcases Finset.mem_union.mp hu1 with hD | hI
          · rw [lowerSet, Finset.mem_filter] at hD
            exact hyz.2.2 hD.2
          · dsimp [Ix] at hI
            split_ifs at hI with h'
            · exact hxz_ne (Finset.mem_singleton.mp hI).symm
            · exact Finset.notMem_empty z hI
        · exact Finset.notMem_empty u hu2
      have hcard_nat : (σ y).val = (lowerSet P y).card + Ix.card + Iz.card := by
        rw [← card_before_eq_val σ y]
        change B.card = _
        rw [hB_eq, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
      have hIx_c : (Ix.card : ℚ) = if σ x < σ y then 1 else 0 := by
        dsimp [Ix]; split_ifs <;> simp
      have hIz_c : (Iz.card : ℚ) = if σ z < σ y then 1 else 0 := by
        dsimp [Iz]; split_ifs <;> simp
      have hcast : ((σ y).val : ℚ) = ((lowerSet P y).card : ℚ) + (Ix.card : ℚ) + (Iz.card : ℚ) := by
        exact_mod_cast hcard_nat
      rw [hcast, hIx_c, hIz_c]
    have hsum_all :
        ∑ σ ∈ linearExtensions P, ((σ y).val : ℚ) =
        (extCount P : ℚ) * ((lowerSet P y).card : ℚ) +
          (pairBefore P x y : ℚ) + (pairBefore P z y : ℚ) := by
      rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ _ ∈ linearExtensions P, ((lowerSet P y).card : ℚ) =
          (extCount P : ℚ) * ((lowerSet P y).card : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; rfl
      have h2 : ∑ σ ∈ linearExtensions P, (if σ x < σ y then (1 : ℚ) else 0) =
          (pairBefore P x y : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      have h3 : ∑ σ ∈ linearExtensions P, (if σ z < σ y then (1 : ℚ) else 0) =
          (pairBefore P z y : ℚ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [h1, h2, h3]
    have he_ne : (extCount P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (extCount_ne_zero P)
    have hprob_sum : pairProb P x y + pairProb P y x = 1 := by
      unfold pairProb
      rw [← add_div]
      have hadd := pairBefore_add_pairBefore_of_ne P hxy.1
      have hq : (pairBefore P x y : ℚ) + (pairBefore P y x : ℚ) = (extCount P : ℚ) := by
        exact_mod_cast hadd
      rw [hq, div_self he_ne]
    unfold avgRank0 pairProb at *
    rw [hsum_all]
    have hsplit : ((extCount P : ℚ) * ((lowerSet P y).card : ℚ) +
        (pairBefore P x y : ℚ) + (pairBefore P z y : ℚ)) / (extCount P : ℚ) =
        ((lowerSet P y).card : ℚ) + (pairBefore P x y : ℚ) / (extCount P : ℚ) +
          (pairBefore P z y : ℚ) / (extCount P : ℚ) := by
      field_simp
    linarith
  exact ⟨hUy, hDx, hUz, hDy, hnbhd, hrank⟩

/-- **ACPP Lemma 4.2 `M / 6` Recovery Across the Full Interval $a < \frac{1}{3}$**:
For any $a, M \in \mathbb{Q}$ with $a < \frac{1}{3}$, $0 < M$, and
$M \le a - \frac{(1 - a)(1 - 3a)}{1 - 2a}$ (extending ACPP Lemmas 3.2/4.2 from
$\eta_D^{\mathrm{ACPP}}$ to all $\eta_D^\star, \eta_D^\dagger$):
$C_{\mathrm{BFT}} + \frac{M}{6} < a$. -/
theorem acpp_rigid_displacement_imp_M_div_six {a M : ℚ}
    (ha : a < (1 : ℚ) / 3) (hM_pos : 0 < M)
    (hM_le : M ≤ a - (1 - a) * (1 - 3 * a) / (1 - 2 * a)) :
    cBFT + (M : ℝ) / 6 < (a : ℝ) := by
  have ha_r : (a : ℝ) < (1 / 3 : ℝ) := by
    have h : (a : ℝ) < ((1 / 3 : ℚ) : ℝ) := Rat.cast_strictMono ha
    push_cast at h; exact h
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h12a_pos : (0 : ℝ) < 1 - 2 * (a : ℝ) := by linarith
  have h12a_ne : (1 - 2 * (a : ℝ)) ≠ 0 := ne_of_gt h12a_pos
  have hM_le_r : (M : ℝ) ≤ (-5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1) / (1 - 2 * (a : ℝ)) := by
    have hq : (M : ℝ) ≤ ((a - (1 - a) * (1 - 3 * a) / (1 - 2 * a) : ℚ) : ℝ) := Rat.cast_mono hM_le
    push_cast at hq
    have hid : (a : ℝ) - (1 - (a : ℝ)) * (1 - 3 * (a : ℝ)) / (1 - 2 * (a : ℝ)) =
        (-5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1) / (1 - 2 * (a : ℝ)) := by
      rw [eq_div_iff h12a_ne, sub_mul, div_mul_cancel₀ _ h12a_ne]
      ring
    linarith
  have hquad_pos : 0 < -5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1 := by
    have hlt := lt_of_lt_of_le hM_pos_r hM_le_r
    exact (div_pos_iff_of_pos_right h12a_pos).mp hlt
  have h5c : 5 * cBFT ^ 2 - 5 * cBFT + 1 = 0 := by
    unfold cBFT
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hid : 5 * ((5 - Real.sqrt 5) / 10) ^ 2 - 5 * ((5 - Real.sqrt 5) / 10) + 1 =
        ((Real.sqrt 5) ^ 2 - 5) / 20 := by ring
    rw [hid, hsq5]; norm_num
  have hfact : -5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1 = 5 * ((a : ℝ) - cBFT) * (1 - cBFT - (a : ℝ)) := by
    have hid : (-5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1) -
        5 * ((a : ℝ) - cBFT) * (1 - cBFT - (a : ℝ)) =
        -(5 * cBFT ^ 2 - 5 * cBFT + 1) := by ring
    linarith
  have hc_hi : cBFT < (cBFTHi : ℝ) := cBFT_rat_bracket.2
  have hc_lo : (cBFTLo : ℝ) < cBFT := cBFT_rat_bracket.1
  have hc_hi_num : cBFT < 3 / 10 := by
    unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; linarith
  have h1ca_pos : 0 < 1 - cBFT - (a : ℝ) := by linarith
  have ha_gt_c : 0 < (a : ℝ) - cBFT := by
    rw [hfact] at hquad_pos
    by_contra hle
    have hnonpos : 5 * ((a : ℝ) - cBFT) * (1 - cBFT - (a : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h1ca_pos)
    linarith
  have h157 : 0 < 1 + 5 * cBFT - 7 * (a : ℝ) := by
    unfold cBFTLo sqrt5Hi at hc_lo; push_cast at hc_lo; linarith
  have hdiff : 6 * ((a : ℝ) - cBFT) * (1 - 2 * (a : ℝ)) - (-5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1) =
      ((a : ℝ) - cBFT) * (1 + 5 * cBFT - 7 * (a : ℝ)) := by
    rw [hfact]; ring
  have hstrict : -5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1 < 6 * ((a : ℝ) - cBFT) * (1 - 2 * (a : ℝ)) := by
    have hprod := mul_pos ha_gt_c h157
    linarith
  have hdiv_lt : (-5 * (a : ℝ) ^ 2 + 5 * (a : ℝ) - 1) / (1 - 2 * (a : ℝ)) < 6 * ((a : ℝ) - cBFT) :=
    (div_lt_iff₀ h12a_pos).mpr hstrict
  linarith

private def spliceCutEquiv {V : Type u} [DecidableEq V] {n : ℕ}
    (S : Finset V) (c : ℕ) (σ₁ σ₂ : V ≃ Fin n)
    (h₁ : ∀ u : V, u ∈ S ↔ (σ₁ u).val < c)
    (h₂ : ∀ u : V, u ∈ S ↔ (σ₂ u).val < c) : V ≃ Fin n where
  toFun u := if u ∈ S then σ₁ u else σ₂ u
  invFun j := if j.val < c then σ₁.symm j else σ₂.symm j
  left_inv u := by
    dsimp only
    by_cases hu : u ∈ S
    · have hlt : (σ₁ u).val < c := (h₁ u).mp hu
      rw [if_pos hu, if_pos hlt, Equiv.symm_apply_apply]
    · have hge : ¬ (σ₂ u).val < c := fun h => hu ((h₂ u).mpr h)
      rw [if_neg hu, if_neg hge, Equiv.symm_apply_apply]
  right_inv j := by
    dsimp only
    by_cases hj : j.val < c
    · have hmem : σ₁.symm j ∈ S := (h₁ (σ₁.symm j)).mpr (by rw [Equiv.apply_symm_apply]; exact hj)
      rw [if_pos hj, if_pos hmem, Equiv.apply_symm_apply]
    · have hnot : σ₂.symm j ∉ S := fun h => hj (by
        have h' := (h₂ (σ₂.symm j)).mp h
        rw [Equiv.apply_symm_apply] at h'
        exact h')
      rw [if_neg hj, if_neg hnot, Equiv.apply_symm_apply]

private theorem spliceCutEquiv_isLinearExtension {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (S : Finset V) (c : ℕ) (σ₁ σ₂ : V ≃ Fin (Fintype.card V))
    (hdown : ∀ a b : V, b ∈ S → P.lt a b → a ∈ S)
    (hσ₁ : IsLinearExtension P σ₁) (hσ₂ : IsLinearExtension P σ₂)
    (h₁ : ∀ u : V, u ∈ S ↔ (σ₁ u).val < c)
    (h₂ : ∀ u : V, u ∈ S ↔ (σ₂ u).val < c) :
    IsLinearExtension P (spliceCutEquiv S c σ₁ σ₂ h₁ h₂) := by
  intro a b hab
  change (if a ∈ S then σ₁ a else σ₂ a) < (if b ∈ S then σ₁ b else σ₂ b)
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · rw [if_pos ha, if_pos hb]; exact hσ₁ a b hab
  · rw [if_pos ha, if_neg hb]
    have hlt1 : (σ₁ a).val < c := (h₁ a).mp ha
    have hge2 : ¬ (σ₂ b).val < c := fun h => hb ((h₂ b).mpr h)
    exact Fin.lt_def.mpr (by omega)
  · exact False.elim (ha (hdown a b hb hab))
  · rw [if_neg ha, if_neg hb]; exact hσ₂ a b hab

private theorem cut_iff_val_lt {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (S : Finset V) (σ : V ≃ Fin n)
    (hcut : ∀ u ∈ S, ∀ w ∉ S, σ u < σ w) :
    ∀ u : V, u ∈ S ↔ (σ u).val < S.card := by
  intro u
  constructor
  · intro hu
    have hsub : insert u (Finset.univ.filter (fun v : V => σ v < σ u)) ⊆ S := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hlt
      · exact hu
      · by_contra hnot
        exact lt_asymm (Finset.mem_filter.mp hlt).2 (hcut u hu v hnot)
    have hnot_mem : u ∉ Finset.univ.filter (fun v : V => σ v < σ u) := by
      intro h; exact lt_irrefl _ (Finset.mem_filter.mp h).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_mem, card_before_eq_val] at hle
    omega
  · intro hlt
    by_contra hu
    have hsub : S ⊆ Finset.univ.filter (fun v : V => σ v < σ u) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcut v hv u hu⟩
    have hle := Finset.card_le_card hsub
    rw [card_before_eq_val] at hle
    omega

private theorem rigid_cut_facts {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y z : V}
    (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z)
    (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
    (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0)
    {σ : V ≃ Fin (Fintype.card V)} (hσ_mem : σ ∈ linearExtensions P) :
    let L := lowerSet P y
    let U := upperSet P y
    let Lp := insert x L
    let Up := insert z U
    (σ y < σ x →
      (σ y).val = L.card ∧ (σ x).val = L.card + 1 ∧
      (∀ w ∈ L, σ w < σ x) ∧
      (∀ u : V, u ∈ insert y Lp ↔ (σ u).val < L.card + 2) ∧
      (σ z).val = L.card + 2 + (U.filter (fun w => σ w < σ z)).card) ∧
    (σ x < σ y ∧ σ y < σ z →
      (σ y).val = L.card + 1 ∧
      (σ x).val + (L.filter (fun w => σ x < σ w)).card = L.card ∧
      (∀ u : V, u ∈ Lp ↔ (σ u).val < L.card + 1) ∧
      (∀ u : V, u ∈ insert y Lp ↔ (σ u).val < L.card + 2) ∧
      (σ z).val = L.card + 2 + (U.filter (fun w => σ w < σ z)).card) ∧
    (σ z < σ y →
      (σ y).val = L.card + 2 ∧ (σ z).val = L.card + 1 ∧
      (∀ w ∈ U, σ z < σ w) ∧
      (σ x).val + (L.filter (fun w => σ x < σ w)).card = L.card ∧
      (∀ u : V, u ∈ Lp ↔ (σ u).val < L.card + 1)) := by
  intro L U Lp Up
  rcases adjacent_inversions_imp_rigid_structure P hxz hxy hyz hcov htrip with
    ⟨hUy, hDx, hUz, hDy, hnbhd, _⟩
  have hσ := mem_linearExtensions.mp hσ_mem
  have hxz_ne : x ≠ z := P.ne_of_lt hxz
  have htriple_zero : ∀ (a w b : V), tripleBefore P a w b = 0 →
      ¬ (σ a < σ w ∧ σ w < σ b) := by
    intro a w b h0 hlt
    have hpos : 0 < tripleBefore P a w b :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ_mem, hlt⟩⟩
    omega
  have hv_part : ∀ u : V, u ∈ L ∨ u = x ∨ u = y ∨ u = z ∨ u ∈ U := by
    intro u
    by_cases huy : P.lt u y
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huy⟩)
    · by_cases hyu : P.lt y u
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hyu⟩))))
      · by_cases heq : u = y
        · exact Or.inr (Or.inr (Or.inl heq))
        · have hu_inc : u ∈ incompNbhd P y :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, Ne.symm heq, hyu, huy⟩
          rw [hnbhd, Finset.mem_insert, Finset.mem_singleton] at hu_inc
          rcases hu_inc with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hLp_lt_Up : ∀ a ∈ Lp, ∀ b ∈ Up, P.lt a b := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haL
    · rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hxz
      · exact hUy b (Finset.mem_filter.mp hbU).2
    · have ha_lt : P.lt a y := (Finset.mem_filter.mp haL).2
      rcases Finset.mem_insert.mp hb with rfl | hbU
      · exact hDy a ha_lt
      · exact P.lt_trans ha_lt (Finset.mem_filter.mp hbU).2
  have hx_not_L : x ∉ L := fun h => hxy.2.1 (Finset.mem_filter.mp h).2
  have hy_not_Lp : y ∉ Lp := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hxy.1 h1.symm
    · exact P.lt_irrefl y (Finset.mem_filter.mp h2).2
  have hLp_card : Lp.card = L.card + 1 := Finset.card_insert_of_notMem hx_not_L
  have hyLp_card : (insert y Lp).card = L.card + 2 := by
    rw [Finset.card_insert_of_notMem hy_not_Lp, hLp_card]
  have hnot_mem_yLp_imp_Up : ∀ w : V, w ∉ insert y Lp → w ∈ Up := by
    intro w hw
    rcases hv_part w with hL | hwx | hwy | hwz | hU
    · exact False.elim (hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hL)))
    · rw [hwx] at hw
      exact False.elim (hw (Finset.mem_insert_of_mem (Finset.mem_insert_self x L)))
    · rw [hwy] at hw
      exact False.elim (hw (Finset.mem_insert_self y Lp))
    · rw [hwz]
      exact Finset.mem_insert_self z U
    · exact Finset.mem_insert_of_mem hU
  have hcut_yLp : σ y < σ z → ∀ u : V, u ∈ insert y Lp ↔ (σ u).val < L.card + 2 := by
    intro hyz_σ
    have hcut := cut_iff_val_lt (insert y Lp) σ (fun u hu w hw => by
      have hwUp := hnot_mem_yLp_imp_Up w hw
      rcases Finset.mem_insert.mp hu with huy | huLp
      · rw [huy]
        rcases Finset.mem_insert.mp hwUp with hwz | hwU
        · rw [hwz]; exact hyz_σ
        · exact hσ y w (Finset.mem_filter.mp hwU).2
      · exact hσ u w (hLp_lt_Up u huLp w hwUp))
    simpa only [hyLp_card] using hcut
  have hcut_Lp : σ x < σ y → ∀ u : V, u ∈ Lp ↔ (σ u).val < L.card + 1 := by
    intro hxy_σ
    have hcut := cut_iff_val_lt Lp σ (fun u hu w hw => by
      have hw_or : w = y ∨ w ∈ Up := by
        by_cases hwy : w = y
        · exact Or.inl hwy
        · exact Or.inr (hnot_mem_yLp_imp_Up w (by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact hwy h1
            · exact hw h2))
      rcases hw_or with hwy | hwUp
      · rw [hwy]
        rcases Finset.mem_insert.mp hu with hux | huL
        · rw [hux]; exact hxy_σ
        · exact hσ u y (Finset.mem_filter.mp huL).2
      · exact hσ u w (hLp_lt_Up u hu w hwUp))
    simpa only [hLp_card] using hcut
  have hz_formula : σ y < σ z →
      (σ z).val = L.card + 2 + (U.filter (fun w => σ w < σ z)).card := by
    intro hyz_σ
    rw [← card_before_eq_val σ z]
    have hEq : Finset.univ.filter (fun u : V => σ u < σ z) =
        insert y Lp ∪ U.filter (fun w => σ w < σ z) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro huz
        by_cases hu : u ∈ insert y Lp
        · exact Or.inl hu
        · have huUp := hnot_mem_yLp_imp_Up u hu
          rcases Finset.mem_insert.mp huUp with huz' | huU
          · rw [huz'] at huz; exact False.elim (lt_irrefl _ huz)
          · exact Or.inr ⟨huU, huz⟩
      · rintro (hu | ⟨_, huz⟩)
        · rcases Finset.mem_insert.mp hu with huy | huLp
          · rw [huy]; exact hyz_σ
          · exact hσ u z (hLp_lt_Up u huLp z (Finset.mem_insert_self z U))
        · exact huz
    have hdisj : Disjoint (insert y Lp) (U.filter (fun w => σ w < σ z)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have huU : P.lt y u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
      rcases Finset.mem_insert.mp hu1 with huy | huLp
      · rw [huy] at huU; exact P.lt_irrefl y huU
      · rcases Finset.mem_insert.mp huLp with hux | huL
        · rw [hux] at huU; exact hxy.2.2 huU
        · exact P.lt_irrefl y (P.lt_trans huU (Finset.mem_filter.mp huL).2)
    rw [hEq, Finset.card_union_of_disjoint hdisj, hyLp_card]
  have hx_formula : σ x < σ y →
      (σ x).val + (L.filter (fun w => σ x < σ w)).card = L.card := by
    intro hxy_σ
    rw [← card_before_eq_val σ x]
    have hEq : Finset.univ.filter (fun u : V => σ u < σ x) =
        L.filter (fun w => σ w < σ x) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hux
        rcases hv_part u with hL | hux' | huy' | huz' | hU
        · exact ⟨hL, hux⟩
        · rw [hux'] at hux; exact False.elim (lt_irrefl _ hux)
        · rw [huy'] at hux; exact False.elim (lt_asymm hxy_σ hux)
        · rw [huz'] at hux; exact False.elim (lt_asymm (hσ x z hxz) hux)
        · exact False.elim (lt_asymm (hσ x u (hUy u (Finset.mem_filter.mp hU).2)) hux)
      · exact fun h => h.2
    have hdisj : Disjoint (L.filter (fun w => σ w < σ x)) (L.filter (fun w => σ x < σ w)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : L.filter (fun w => σ w < σ x) ∪ L.filter (fun w => σ x < σ w) = L := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hwL
        have hwx : w ≠ x := fun heq => hx_not_L (heq ▸ hwL)
        have hne : σ w ≠ σ x := fun heq => hwx (σ.injective heq)
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨hwL, h1⟩
        · exact Or.inr ⟨hwL, h2⟩
    rw [hEq, ← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨?_, ?_, ?_⟩
  · intro hσ_yx
    have hσ_yz : σ y < σ z := lt_trans hσ_yx (hσ x z hxz)
    have hy_val : (σ y).val = L.card := by
      rw [← card_before_eq_val σ y]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huy
        rcases hv_part u with hL | hux' | huy' | huz' | hU
        · exact hL
        · rw [hux'] at huy; exact False.elim (lt_asymm hσ_yx huy)
        · rw [huy'] at huy; exact False.elim (lt_irrefl _ huy)
        · rw [huz'] at huy; exact False.elim (lt_asymm hσ_yz huy)
        · exact False.elim (lt_asymm (hσ y u (Finset.mem_filter.mp hU).2) huy)
      · intro huL
        exact hσ u y (Finset.mem_filter.mp huL).2
    have hx_val : (σ x).val = L.card + 1 := by
      have hlt : (σ y).val < (σ x).val := hσ_yx
      by_contra hne
      have hgap : (σ y).val + 1 < (σ x).val := by omega
      let j : Fin (Fintype.card V) := ⟨(σ y).val + 1, lt_trans hgap (σ x).isLt⟩
      let w : V := σ.symm j
      have hw_val : (σ w).val = (σ y).val + 1 := by
        dsimp only [w, j]; rw [Equiv.apply_symm_apply]
      exact htriple_zero y w x (htrip w).1
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    refine ⟨hy_val, hx_val, fun w hwL => lt_trans (hσ w y (Finset.mem_filter.mp hwL).2) hσ_yx,
      hcut_yLp hσ_yz, hz_formula hσ_yz⟩
  · rintro ⟨hσ_xy, hσ_yz⟩
    have hy_val : (σ y).val = L.card + 1 := by
      rw [← card_before_eq_val σ y, ← hLp_card]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huy
        rcases hv_part u with hL | hux' | huy' | huz' | hU
        · exact Finset.mem_insert_of_mem hL
        · rw [hux']; exact Finset.mem_insert_self x L
        · rw [huy'] at huy; exact False.elim (lt_irrefl _ huy)
        · rw [huz'] at huy; exact False.elim (lt_asymm hσ_yz huy)
        · exact False.elim (lt_asymm (hσ y u (Finset.mem_filter.mp hU).2) huy)
      · intro huLp
        rcases Finset.mem_insert.mp huLp with hux' | huL
        · rw [hux']; exact hσ_xy
        · exact hσ u y (Finset.mem_filter.mp huL).2
    exact ⟨hy_val, hx_formula hσ_xy, hcut_Lp hσ_xy, hcut_yLp hσ_yz, hz_formula hσ_yz⟩
  · intro hσ_zy
    have hσ_xy : σ x < σ y := lt_trans (hσ x z hxz) hσ_zy
    have hz_val : (σ z).val = L.card + 1 := by
      rw [← card_before_eq_val σ z, ← hLp_card]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huz
        rcases hv_part u with hL | hux' | huy' | huz' | hU
        · exact Finset.mem_insert_of_mem hL
        · rw [hux']; exact Finset.mem_insert_self x L
        · rw [huy'] at huz; exact False.elim (lt_asymm hσ_zy huz)
        · rw [huz'] at huz; exact False.elim (lt_irrefl _ huz)
        · exact False.elim (lt_asymm (lt_trans hσ_zy (hσ y u (Finset.mem_filter.mp hU).2)) huz)
      · intro huLp
        exact hσ u z (hLp_lt_Up u huLp z (Finset.mem_insert_self z U))
    have hy_val : (σ y).val = L.card + 2 := by
      have hlt : (σ z).val < (σ y).val := hσ_zy
      by_contra hne
      have hgap : (σ z).val + 1 < (σ y).val := by omega
      let j : Fin (Fintype.card V) := ⟨(σ z).val + 1, lt_trans hgap (σ y).isLt⟩
      let w : V := σ.symm j
      have hw_val : (σ w).val = (σ z).val + 1 := by
        dsimp only [w, j]; rw [Equiv.apply_symm_apply]
      exact htriple_zero z w y (htrip w).2
        ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    refine ⟨hy_val, hz_val, fun w hwU => lt_trans hσ_zy (hσ y w (Finset.mem_filter.mp hwU).2),
      hx_formula hσ_xy, hcut_Lp hσ_xy⟩

private theorem rigid_bijection_counts {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y z : V}
    (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z)
    (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
    (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0) :
    let L := lowerSet P y
    let U := upperSet P y
    let E_mid := (linearExtensions P).filter (fun σ => σ x < σ y ∧ σ y < σ z)
    let E_right := (linearExtensions P).filter (fun σ => σ z < σ y)
    let E_left := (linearExtensions P).filter (fun σ => σ y < σ x)
    let E_mid_X0 := E_mid.filter (fun σ => ∀ w ∈ L, σ w < σ x)
    let E_right_X0 := E_right.filter (fun σ => ∀ w ∈ L, σ w < σ x)
    let E_mid_Y0 := E_mid.filter (fun σ => ∀ w ∈ U, σ z < σ w)
    let E_left_Y0 := E_left.filter (fun σ => ∀ w ∈ U, σ z < σ w)
    extCount P = E_mid.card + pairBefore P y x + pairBefore P z y ∧
    E_mid_X0.card = pairBefore P y x ∧
    E_mid_Y0.card = pairBefore P z y ∧
    E_right_X0.card * E_mid.card = pairBefore P y x * pairBefore P z y ∧
    E_left_Y0.card * E_mid.card = pairBefore P z y * pairBefore P y x ∧
    0 < E_mid.card ∧
    pairProb P y x ≤ posetBalance P ∧
    pairProb P z y ≤ posetBalance P := by
  intro L U E_mid E_right E_left E_mid_X0 E_right_X0 E_mid_Y0 E_left_Y0
  rcases adjacent_inversions_imp_rigid_structure P hxz hxy hyz hcov htrip with
    ⟨hUy, hDx, hUz, hDy, hnbhd, _⟩
  let Lp := insert x L
  let Up := insert z U
  let S_yLp := insert y Lp
  have hxz_ne : x ≠ z := P.ne_of_lt hxz
  have hLp_down : ∀ a b : V, b ∈ Lp → P.lt a b → a ∈ Lp := by
    intro a b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hbL
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hDx a hab⟩)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, P.lt_trans hab (Finset.mem_filter.mp hbL).2⟩)
  have hyLp_down : ∀ a b : V, b ∈ S_yLp → P.lt a b → a ∈ S_yLp := by
    intro a b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hbLp
    · exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩))
    · exact Finset.mem_insert_of_mem (hLp_down a b hbLp hab)
  have hpart_ext : extCount P = E_mid.card + pairBefore P y x + pairBefore P z y := by
    have hd1 : Disjoint E_mid E_left := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (E_mid ∪ E_left) E_right := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      have hzy := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hm | hl
      · exact lt_asymm (Finset.mem_filter.mp hm).2.2 hzy
      · have hσ := mem_linearExtensions.mp (Finset.mem_filter.mp hl).1
        exact lt_asymm (lt_trans (Finset.mem_filter.mp hl).2 (hσ x z hxz)) hzy
    have hu : E_mid ∪ E_left ∪ E_right = linearExtensions P := by
      ext σ
      simp only [E_mid, E_left, E_right, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hσ_mem
        have hσ := mem_linearExtensions.mp hσ_mem
        have hne_xy : σ x ≠ σ y := fun h => hxy.1 (σ.injective h)
        have hne_yz : σ y ≠ σ z := fun h => hyz.1 (σ.injective h)
        rcases lt_or_gt_of_ne hne_xy with h1 | h2
        · rcases lt_or_gt_of_ne hne_yz with h3 | h4
          · exact Or.inl (Or.inl ⟨hσ_mem, h1, h3⟩)
          · exact Or.inr ⟨hσ_mem, h4⟩
        · exact Or.inl (Or.inr ⟨hσ_mem, h2⟩)
    unfold extCount pairBefore
    calc (linearExtensions P).card
        = (E_mid ∪ E_left ∪ E_right).card := by rw [hu]
      _ = E_mid.card + E_left.card + E_right.card := by
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hswapXY_invol : ∀ u : V, Equiv.swap x y (Equiv.swap x y u) = u := by
    intro u
    by_cases hux : u = x
    · subst hux; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases huy : u = y
      · subst huy; rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_of_ne_of_ne hux huy]
  have hswapYZ_invol : ∀ u : V, Equiv.swap y z (Equiv.swap y z u) = u := by
    intro u
    by_cases huy : u = y
    · subst huy; rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases huz : u = z
      · subst huz; rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne huy huz, Equiv.swap_apply_of_ne_of_ne huy huz]
  have hswapXY_ext : ∀ σ ∈ linearExtensions P,
      (σ y).val + 1 = (σ x).val ∨ (σ x).val + 1 = (σ y).val →
      (Equiv.swap x y).trans σ ∈ linearExtensions P := by
    intro σ hσ_mem hadj
    have hσ := mem_linearExtensions.mp hσ_mem
    refine mem_linearExtensions.mpr fun a b hab => ?_
    change σ (Equiv.swap x y a) < σ (Equiv.swap x y b)
    have hlt_orig : (σ a).val < (σ b).val := hσ a b hab
    have hne_ab : a ≠ b := P.ne_of_lt hab
    by_cases hax : a = x
    · subst hax
      have hby : b ≠ y := fun h => hxy.2.1 (h ▸ hab)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_ab.symm hby]
      have hne_yb : σ y ≠ σ b := fun h => hby (σ.injective h).symm
      have hval_ne : (σ y).val ≠ (σ b).val := fun h => hne_yb (Fin.ext h)
      exact Fin.lt_def.mpr (by omega)
    · by_cases hay : a = y
      · subst hay
        have hbx : b ≠ x := fun h => hxy.2.2 (h ▸ hab)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hne_ab.symm]
        have hne_xb : σ x ≠ σ b := fun h => hbx (σ.injective h).symm
        have hval_ne : (σ x).val ≠ (σ b).val := fun h => hne_xb (Fin.ext h)
        exact Fin.lt_def.mpr (by omega)
      · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
        by_cases hbx : b = x
        · subst hbx
          rw [Equiv.swap_apply_left]
          have hne_ay : σ a ≠ σ y := fun h => hay (σ.injective h)
          have hval_ne : (σ a).val ≠ (σ y).val := fun h => hne_ay (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        · by_cases hby : b = y
          · subst hby
            rw [Equiv.swap_apply_right]
            have hne_ax : σ a ≠ σ x := fun h => hax (σ.injective h)
            have hval_ne : (σ a).val ≠ (σ x).val := fun h => hne_ax (Fin.ext h)
            exact Fin.lt_def.mpr (by omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]; exact hσ a b hab
  have hswapYZ_ext : ∀ σ ∈ linearExtensions P,
      (σ z).val + 1 = (σ y).val ∨ (σ y).val + 1 = (σ z).val →
      (Equiv.swap y z).trans σ ∈ linearExtensions P := by
    intro σ hσ_mem hadj
    have hσ := mem_linearExtensions.mp hσ_mem
    refine mem_linearExtensions.mpr fun a b hab => ?_
    change σ (Equiv.swap y z a) < σ (Equiv.swap y z b)
    have hlt_orig : (σ a).val < (σ b).val := hσ a b hab
    have hne_ab : a ≠ b := P.ne_of_lt hab
    by_cases hay : a = y
    · subst hay
      have hbz : b ≠ z := fun h => hyz.2.1 (h ▸ hab)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_ab.symm hbz]
      have hne_zb : σ z ≠ σ b := fun h => hbz (σ.injective h).symm
      have hval_ne : (σ z).val ≠ (σ b).val := fun h => hne_zb (Fin.ext h)
      exact Fin.lt_def.mpr (by omega)
    · by_cases haz : a = z
      · subst haz
        have hby : b ≠ y := fun h => hyz.2.2 (h ▸ hab)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hby hne_ab.symm]
        have hne_yb : σ y ≠ σ b := fun h => hby (σ.injective h).symm
        have hval_ne : (σ y).val ≠ (σ b).val := fun h => hne_yb (Fin.ext h)
        exact Fin.lt_def.mpr (by omega)
      · rw [Equiv.swap_apply_of_ne_of_ne hay haz]
        by_cases hby : b = y
        · subst hby
          rw [Equiv.swap_apply_left]
          have hne_az : σ a ≠ σ z := fun h => haz (σ.injective h)
          have hval_ne : (σ a).val ≠ (σ z).val := fun h => hne_az (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        · by_cases hbz : b = z
          · subst hbz
            rw [Equiv.swap_apply_right]
            have hne_ay : σ a ≠ σ y := fun h => hay (σ.injective h)
            have hval_ne : (σ a).val ≠ (σ y).val := fun h => hne_ay (Fin.ext h)
            exact Fin.lt_def.mpr (by omega)
          · rw [Equiv.swap_apply_of_ne_of_ne hby hbz]; exact hσ a b hab
  have hmidX0_eq : E_mid_X0.card = pairBefore P y x := by
    change E_mid_X0.card = E_left.card
    refine Finset.card_bij (fun σ _ => (Equiv.swap x y).trans σ) ?_ ?_ ?_
    · intro σ hσ
      have hσ_mid := (Finset.mem_filter.mp hσ).1
      have hσ_X0 := (Finset.mem_filter.mp hσ).2
      have hσ_mem := (Finset.mem_filter.mp hσ_mid).1
      have hσ_ord := (Finset.mem_filter.mp hσ_mid).2
      rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).2.1 hσ_ord with
        ⟨hy_val, hx_sum, _, _, _⟩
      have hemp : L.filter (fun w => σ x < σ w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwL hxw
        exact lt_asymm (hσ_X0 w hwL) hxw
      rw [hemp, Finset.card_empty, add_zero] at hx_sum
      refine Finset.mem_filter.mpr ⟨hswapXY_ext σ hσ_mem (Or.inr (by omega)), ?_⟩
      change σ (Equiv.swap x y y) < σ (Equiv.swap x y x)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hσ_ord.1
    · intro σ₁ _ σ₂ _ h
      refine Equiv.ext fun u => ?_
      have hu := congrArg (fun τ => τ (Equiv.swap x y u)) h
      simp only [Equiv.trans_apply, hswapXY_invol] at hu
      exact hu
    · intro τ hτ
      have hτ_mem := (Finset.mem_filter.mp hτ).1
      have hτ_yx := (Finset.mem_filter.mp hτ).2
      rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hτ_mem).1 hτ_yx with
        ⟨hy_val, hx_val, hL_lt, _, _⟩
      have hτ_ext := hswapXY_ext τ hτ_mem (Or.inl (by omega))
      refine ⟨(Equiv.swap x y).trans τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hτ_ext, ?_, ?_⟩, ?_⟩, ?_⟩
      · change τ (Equiv.swap x y x) < τ (Equiv.swap x y y)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hτ_yx
      · change τ (Equiv.swap x y y) < τ (Equiv.swap x y z)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxz_ne.symm hyz.1.symm]
        exact (mem_linearExtensions.mp hτ_mem) x z hxz
      · intro w hwL
        have hwx : w ≠ x := fun h => hxy.2.1 (h ▸ (Finset.mem_filter.mp hwL).2)
        have hwy : w ≠ y := fun h => P.lt_irrefl y (h ▸ (Finset.mem_filter.mp hwL).2)
        change τ (Equiv.swap x y w) < τ (Equiv.swap x y x)
        rw [Equiv.swap_apply_of_ne_of_ne hwx hwy, Equiv.swap_apply_left]
        exact (mem_linearExtensions.mp hτ_mem) w y (Finset.mem_filter.mp hwL).2
      · refine Equiv.ext fun u => ?_
        simp only [Equiv.trans_apply, hswapXY_invol]
  have hmidY0_eq : E_mid_Y0.card = pairBefore P z y := by
    change E_mid_Y0.card = E_right.card
    refine Finset.card_bij (fun σ _ => (Equiv.swap y z).trans σ) ?_ ?_ ?_
    · intro σ hσ
      have hσ_mid := (Finset.mem_filter.mp hσ).1
      have hσ_Y0 := (Finset.mem_filter.mp hσ).2
      have hσ_mem := (Finset.mem_filter.mp hσ_mid).1
      have hσ_ord := (Finset.mem_filter.mp hσ_mid).2
      rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).2.1 hσ_ord with
        ⟨hy_val, _, _, _, hz_sum⟩
      have hemp : U.filter (fun w => σ w < σ z) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwU hwz
        exact lt_asymm (hσ_Y0 w hwU) hwz
      rw [hemp, Finset.card_empty, add_zero] at hz_sum
      refine Finset.mem_filter.mpr ⟨hswapYZ_ext σ hσ_mem (Or.inr (by omega)), ?_⟩
      change σ (Equiv.swap y z z) < σ (Equiv.swap y z y)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hσ_ord.2
    · intro σ₁ _ σ₂ _ h
      refine Equiv.ext fun u => ?_
      have hu := congrArg (fun τ => τ (Equiv.swap y z u)) h
      simp only [Equiv.trans_apply, hswapYZ_invol] at hu
      exact hu
    · intro τ hτ
      have hτ_mem := (Finset.mem_filter.mp hτ).1
      have hτ_zy := (Finset.mem_filter.mp hτ).2
      rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hτ_mem).2.2 hτ_zy with
        ⟨hy_val, hz_val, _, _, _⟩
      have hτ_ext := hswapYZ_ext τ hτ_mem (Or.inl (by omega))
      refine ⟨(Equiv.swap y z).trans τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hτ_ext, ?_, ?_⟩, ?_⟩, ?_⟩
      · change τ (Equiv.swap y z x) < τ (Equiv.swap y z y)
        rw [Equiv.swap_apply_of_ne_of_ne hxy.1 hxz_ne, Equiv.swap_apply_left]
        exact (mem_linearExtensions.mp hτ_mem) x z hxz
      · change τ (Equiv.swap y z y) < τ (Equiv.swap y z z)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hτ_zy
      · intro w hwU
        have hwy : w ≠ y := fun h => P.lt_irrefl y (h ▸ (Finset.mem_filter.mp hwU).2)
        have hwz : w ≠ z := fun h => hyz.2.1 (h ▸ (Finset.mem_filter.mp hwU).2)
        change τ (Equiv.swap y z z) < τ (Equiv.swap y z w)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwy hwz]
        exact (mem_linearExtensions.mp hτ_mem) y w (Finset.mem_filter.mp hwU).2
      · refine Equiv.ext fun u => ?_
        simp only [Equiv.trans_apply, hswapYZ_invol]
  have hy_not_Lp : y ∉ Lp := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hxy.1 h1.symm
    · exact P.lt_irrefl y (Finset.mem_filter.mp h2).2
  have hz_not_Lp : z ∉ Lp := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hxz_ne h1.symm
    · exact hyz.2.2 (Finset.mem_filter.mp h2).2
  have hright_X0_prod : E_right_X0.card * E_mid.card = pairBefore P y x * pairBefore P z y := by
    rw [← hmidX0_eq]
    change E_right_X0.card * E_mid.card = E_mid_X0.card * E_right.card
    rw [← Finset.card_product, ← Finset.card_product]
    have hcutR : ∀ σ ∈ E_right, ∀ u : V, u ∈ Lp ↔ (σ u).val < L.card + 1 := fun σ hσ =>
      ((rigid_cut_facts P hxz hxy hyz hcov htrip (Finset.mem_filter.mp hσ).1).2.2
        (Finset.mem_filter.mp hσ).2).2.2.2.2
    have hcutM : ∀ σ ∈ E_mid, ∀ u : V, u ∈ Lp ↔ (σ u).val < L.card + 1 := fun σ hσ =>
      ((rigid_cut_facts P hxz hxy hyz hcov htrip (Finset.mem_filter.mp hσ).1).2.1
        (Finset.mem_filter.mp hσ).2).2.2.1
    refine Finset.card_bij
      (fun p hp =>
        let h1 := (Finset.mem_product.mp hp).1
        let h2 := (Finset.mem_product.mp hp).2
        let hc1 := hcutR p.1 (Finset.mem_filter.mp h1).1
        let hc2 := hcutM p.2 h2
        (spliceCutEquiv Lp (L.card + 1) p.1 p.2 hc1 hc2,
         spliceCutEquiv Lp (L.card + 1) p.2 p.1 hc2 hc1))
      ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1R := (Finset.mem_filter.mp h1).1
      have h1X0 := (Finset.mem_filter.mp h1).2
      have h1ext := (Finset.mem_filter.mp h1R).1
      have h1zy := (Finset.mem_filter.mp h1R).2
      have h2ext := (Finset.mem_filter.mp h2).1
      have h2ord := (Finset.mem_filter.mp h2).2
      have hc1 := hcutR p.1 h1R
      have hc2 := hcutM p.2 h2
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · exact mem_linearExtensions.mpr
            (spliceCutEquiv_isLinearExtension P Lp (L.card + 1) p.1 p.2 hLp_down
              (mem_linearExtensions.mp h1ext) (mem_linearExtensions.mp h2ext) hc1 hc2)
        · change (if x ∈ Lp then p.1 x else p.2 x) < (if y ∈ Lp then p.1 y else p.2 y)
          rw [if_pos (Finset.mem_insert_self x L), if_neg hy_not_Lp]
          have h1x := (hc1 x).mp (Finset.mem_insert_self x L)
          have h2y : ¬ (p.2 y).val < L.card + 1 := fun h => hy_not_Lp ((hc2 y).mpr h)
          exact Fin.lt_def.mpr (by omega)
        · change (if y ∈ Lp then p.1 y else p.2 y) < (if z ∈ Lp then p.1 z else p.2 z)
          rw [if_neg hy_not_Lp, if_neg hz_not_Lp]; exact h2ord.2
        · intro w hwL
          change (if w ∈ Lp then p.1 w else p.2 w) < (if x ∈ Lp then p.1 x else p.2 x)
          rw [if_pos (Finset.mem_insert_of_mem hwL), if_pos (Finset.mem_insert_self x L)]
          exact h1X0 w hwL
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact mem_linearExtensions.mpr
            (spliceCutEquiv_isLinearExtension P Lp (L.card + 1) p.2 p.1 hLp_down
              (mem_linearExtensions.mp h2ext) (mem_linearExtensions.mp h1ext) hc2 hc1)
        · change (if z ∈ Lp then p.2 z else p.1 z) < (if y ∈ Lp then p.2 y else p.1 y)
          rw [if_neg hz_not_Lp, if_neg hy_not_Lp]; exact h1zy
    · intro p₁ hp₁ p₂ hp₂ heq
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      refine Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_)
      · by_cases hu : u ∈ Lp
        · have h := congrArg (fun τ => τ u) hf
          change (if u ∈ Lp then p₁.1 u else p₁.2 u) = (if u ∈ Lp then p₂.1 u else p₂.2 u) at h
          rw [if_pos hu, if_pos hu] at h; exact h
        · have h := congrArg (fun τ => τ u) hs
          change (if u ∈ Lp then p₁.2 u else p₁.1 u) = (if u ∈ Lp then p₂.2 u else p₂.1 u) at h
          rw [if_neg hu, if_neg hu] at h; exact h
      · by_cases hu : u ∈ Lp
        · have h := congrArg (fun τ => τ u) hs
          change (if u ∈ Lp then p₁.2 u else p₁.1 u) = (if u ∈ Lp then p₂.2 u else p₂.1 u) at h
          rw [if_pos hu, if_pos hu] at h; exact h
        · have h := congrArg (fun τ => τ u) hf
          change (if u ∈ Lp then p₁.1 u else p₁.2 u) = (if u ∈ Lp then p₂.1 u else p₂.2 u) at h
          rw [if_neg hu, if_neg hu] at h; exact h
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
      have h1M := (Finset.mem_filter.mp h1).1
      have h1X0 := (Finset.mem_filter.mp h1).2
      have h1ext := (Finset.mem_filter.mp h1M).1
      have h1ord := (Finset.mem_filter.mp h1M).2
      have h2ext := (Finset.mem_filter.mp h2).1
      have h2zy := (Finset.mem_filter.mp h2).2
      have hc1 := hcutM q.1 h1M
      have hc2 := hcutR q.2 h2
      let σ₁ := spliceCutEquiv Lp (L.card + 1) q.1 q.2 hc1 hc2
      let σ₂ := spliceCutEquiv Lp (L.card + 1) q.2 q.1 hc2 hc1
      have hmem : (σ₁, σ₂) ∈ E_right_X0 ×ˢ E_mid := by
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · exact mem_linearExtensions.mpr
              (spliceCutEquiv_isLinearExtension P Lp (L.card + 1) q.1 q.2 hLp_down
                (mem_linearExtensions.mp h1ext) (mem_linearExtensions.mp h2ext) hc1 hc2)
          · change (if z ∈ Lp then q.1 z else q.2 z) < (if y ∈ Lp then q.1 y else q.2 y)
            rw [if_neg hz_not_Lp, if_neg hy_not_Lp]; exact h2zy
          · intro w hwL
            change (if w ∈ Lp then q.1 w else q.2 w) < (if x ∈ Lp then q.1 x else q.2 x)
            rw [if_pos (Finset.mem_insert_of_mem hwL), if_pos (Finset.mem_insert_self x L)]
            exact h1X0 w hwL
        · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
          · exact mem_linearExtensions.mpr
              (spliceCutEquiv_isLinearExtension P Lp (L.card + 1) q.2 q.1 hLp_down
                (mem_linearExtensions.mp h2ext) (mem_linearExtensions.mp h1ext) hc2 hc1)
          · change (if x ∈ Lp then q.2 x else q.1 x) < (if y ∈ Lp then q.2 y else q.1 y)
            rw [if_pos (Finset.mem_insert_self x L), if_neg hy_not_Lp]
            have h2x := (hc2 x).mp (Finset.mem_insert_self x L)
            have h1y : ¬ (q.1 y).val < L.card + 1 := fun h => hy_not_Lp ((hc1 y).mpr h)
            exact Fin.lt_def.mpr (by omega)
          · change (if y ∈ Lp then q.2 y else q.1 y) < (if z ∈ Lp then q.2 z else q.1 z)
            rw [if_neg hy_not_Lp, if_neg hz_not_Lp]; exact h1ord.2
      refine ⟨(σ₁, σ₂), hmem, Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_)⟩
      · change (if u ∈ Lp then (if u ∈ Lp then q.1 u else q.2 u)
          else (if u ∈ Lp then q.2 u else q.1 u)) = q.1 u
        by_cases hu : u ∈ Lp
        · rw [if_pos hu, if_pos hu]
        · rw [if_neg hu, if_neg hu]
      · change (if u ∈ Lp then (if u ∈ Lp then q.2 u else q.1 u)
          else (if u ∈ Lp then q.1 u else q.2 u)) = q.2 u
        by_cases hu : u ∈ Lp
        · rw [if_pos hu, if_pos hu]
        · rw [if_neg hu, if_neg hu]
  have hz_not_yLp : z ∉ S_yLp := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hyz.1 h1.symm
    · exact hz_not_Lp h2
  have hU_not_yLp : ∀ w ∈ U, w ∉ S_yLp := by
    intro w hwU hw
    have hw_lt : P.lt y w := (Finset.mem_filter.mp hwU).2
    rcases Finset.mem_insert.mp hw with hwy | hwLp
    · rw [hwy] at hw_lt; exact P.lt_irrefl y hw_lt
    · rcases Finset.mem_insert.mp hwLp with hwx | hwL
      · rw [hwx] at hw_lt; exact hxy.2.2 hw_lt
      · exact P.lt_irrefl y (P.lt_trans hw_lt (Finset.mem_filter.mp hwL).2)
  have hleft_Y0_prod : E_left_Y0.card * E_mid.card = pairBefore P z y * pairBefore P y x := by
    rw [← hmidY0_eq]
    change E_left_Y0.card * E_mid.card = E_mid_Y0.card * E_left.card
    rw [← Finset.card_product, ← Finset.card_product]
    have hcutL : ∀ σ ∈ E_left, ∀ u : V, u ∈ S_yLp ↔ (σ u).val < L.card + 2 := fun σ hσ =>
      ((rigid_cut_facts P hxz hxy hyz hcov htrip (Finset.mem_filter.mp hσ).1).1
        (Finset.mem_filter.mp hσ).2).2.2.2.1
    have hcutM : ∀ σ ∈ E_mid, ∀ u : V, u ∈ S_yLp ↔ (σ u).val < L.card + 2 := fun σ hσ =>
      ((rigid_cut_facts P hxz hxy hyz hcov htrip (Finset.mem_filter.mp hσ).1).2.1
        (Finset.mem_filter.mp hσ).2).2.2.2.1
    refine Finset.card_bij
      (fun p hp =>
        let h1 := (Finset.mem_product.mp hp).1
        let h2 := (Finset.mem_product.mp hp).2
        let hc1 := hcutL p.1 (Finset.mem_filter.mp h1).1
        let hc2 := hcutM p.2 h2
        (spliceCutEquiv S_yLp (L.card + 2) p.2 p.1 hc2 hc1,
         spliceCutEquiv S_yLp (L.card + 2) p.1 p.2 hc1 hc2))
      ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1L := (Finset.mem_filter.mp h1).1
      have h1Y0 := (Finset.mem_filter.mp h1).2
      have h1ext := (Finset.mem_filter.mp h1L).1
      have h1yx := (Finset.mem_filter.mp h1L).2
      have h2ext := (Finset.mem_filter.mp h2).1
      have h2ord := (Finset.mem_filter.mp h2).2
      have hc1 := hcutL p.1 h1L
      have hc2 := hcutM p.2 h2
      have hx_in : x ∈ S_yLp := Finset.mem_insert_of_mem (Finset.mem_insert_self x L)
      have hy_in : y ∈ S_yLp := Finset.mem_insert_self y Lp
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · exact mem_linearExtensions.mpr
            (spliceCutEquiv_isLinearExtension P S_yLp (L.card + 2) p.2 p.1 hyLp_down
              (mem_linearExtensions.mp h2ext) (mem_linearExtensions.mp h1ext) hc2 hc1)
        · change (if x ∈ S_yLp then p.2 x else p.1 x) < (if y ∈ S_yLp then p.2 y else p.1 y)
          rw [if_pos hx_in, if_pos hy_in]; exact h2ord.1
        · change (if y ∈ S_yLp then p.2 y else p.1 y) < (if z ∈ S_yLp then p.2 z else p.1 z)
          rw [if_pos hy_in, if_neg hz_not_yLp]
          have h2y := (hc2 y).mp hy_in
          have h1z : ¬ (p.1 z).val < L.card + 2 := fun h => hz_not_yLp ((hc1 z).mpr h)
          exact Fin.lt_def.mpr (by omega)
        · intro w hwU
          change (if z ∈ S_yLp then p.2 z else p.1 z) < (if w ∈ S_yLp then p.2 w else p.1 w)
          rw [if_neg hz_not_yLp, if_neg (hU_not_yLp w hwU)]
          exact h1Y0 w hwU
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact mem_linearExtensions.mpr
            (spliceCutEquiv_isLinearExtension P S_yLp (L.card + 2) p.1 p.2 hyLp_down
              (mem_linearExtensions.mp h1ext) (mem_linearExtensions.mp h2ext) hc1 hc2)
        · change (if y ∈ S_yLp then p.1 y else p.2 y) < (if x ∈ S_yLp then p.1 x else p.2 x)
          rw [if_pos hy_in, if_pos hx_in]; exact h1yx
    · intro p₁ hp₁ p₂ hp₂ heq
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      refine Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_)
      · by_cases hu : u ∈ S_yLp
        · have h := congrArg (fun τ => τ u) hs
          change (if u ∈ S_yLp then p₁.1 u else p₁.2 u) = (if u ∈ S_yLp then p₂.1 u else p₂.2 u) at h
          rw [if_pos hu, if_pos hu] at h; exact h
        · have h := congrArg (fun τ => τ u) hf
          change (if u ∈ S_yLp then p₁.2 u else p₁.1 u) = (if u ∈ S_yLp then p₂.2 u else p₂.1 u) at h
          rw [if_neg hu, if_neg hu] at h; exact h
      · by_cases hu : u ∈ S_yLp
        · have h := congrArg (fun τ => τ u) hf
          change (if u ∈ S_yLp then p₁.2 u else p₁.1 u) = (if u ∈ S_yLp then p₂.2 u else p₂.1 u) at h
          rw [if_pos hu, if_pos hu] at h; exact h
        · have h := congrArg (fun τ => τ u) hs
          change (if u ∈ S_yLp then p₁.1 u else p₁.2 u) = (if u ∈ S_yLp then p₂.1 u else p₂.2 u) at h
          rw [if_neg hu, if_neg hu] at h; exact h
    · intro q hq
      rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
      have h1M := (Finset.mem_filter.mp h1).1
      have h1Y0 := (Finset.mem_filter.mp h1).2
      have h1ext := (Finset.mem_filter.mp h1M).1
      have h1ord := (Finset.mem_filter.mp h1M).2
      have h2ext := (Finset.mem_filter.mp h2).1
      have h2yx := (Finset.mem_filter.mp h2).2
      have hc1 := hcutM q.1 h1M
      have hc2 := hcutL q.2 h2
      have hx_in : x ∈ S_yLp := Finset.mem_insert_of_mem (Finset.mem_insert_self x L)
      have hy_in : y ∈ S_yLp := Finset.mem_insert_self y Lp
      let σ₁ := spliceCutEquiv S_yLp (L.card + 2) q.2 q.1 hc2 hc1
      let σ₂ := spliceCutEquiv S_yLp (L.card + 2) q.1 q.2 hc1 hc2
      have hmem : (σ₁, σ₂) ∈ E_left_Y0 ×ˢ E_mid := by
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · exact mem_linearExtensions.mpr
              (spliceCutEquiv_isLinearExtension P S_yLp (L.card + 2) q.2 q.1 hyLp_down
                (mem_linearExtensions.mp h2ext) (mem_linearExtensions.mp h1ext) hc2 hc1)
          · change (if y ∈ S_yLp then q.2 y else q.1 y) < (if x ∈ S_yLp then q.2 x else q.1 x)
            rw [if_pos hy_in, if_pos hx_in]; exact h2yx
          · intro w hwU
            change (if z ∈ S_yLp then q.2 z else q.1 z) < (if w ∈ S_yLp then q.2 w else q.1 w)
            rw [if_neg hz_not_yLp, if_neg (hU_not_yLp w hwU)]
            exact h1Y0 w hwU
        · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
          · exact mem_linearExtensions.mpr
              (spliceCutEquiv_isLinearExtension P S_yLp (L.card + 2) q.1 q.2 hyLp_down
                (mem_linearExtensions.mp h1ext) (mem_linearExtensions.mp h2ext) hc1 hc2)
          · change (if x ∈ S_yLp then q.1 x else q.2 x) < (if y ∈ S_yLp then q.1 y else q.2 y)
            rw [if_pos hx_in, if_pos hy_in]; exact h1ord.1
          · change (if y ∈ S_yLp then q.1 y else q.2 y) < (if z ∈ S_yLp then q.1 z else q.2 z)
            rw [if_pos hy_in, if_neg hz_not_yLp]
            have h1y := (hc1 y).mp hy_in
            have h2z : ¬ (q.2 z).val < L.card + 2 := fun h => hz_not_yLp ((hc2 z).mpr h)
            exact Fin.lt_def.mpr (by omega)
      refine ⟨(σ₁, σ₂), hmem, Prod.ext (Equiv.ext fun u => ?_) (Equiv.ext fun u => ?_)⟩
      · change (if u ∈ S_yLp then (if u ∈ S_yLp then q.1 u else q.2 u)
          else (if u ∈ S_yLp then q.2 u else q.1 u)) = q.1 u
        by_cases hu : u ∈ S_yLp
        · rw [if_pos hu, if_pos hu]
        · rw [if_neg hu, if_neg hu]
      · change (if u ∈ S_yLp then (if u ∈ S_yLp then q.2 u else q.1 u)
          else (if u ∈ S_yLp then q.1 u else q.2 u)) = q.2 u
        by_cases hu : u ∈ S_yLp
        · rw [if_pos hu, if_pos hu]
        · rw [if_neg hu, if_neg hu]
  have hle_left : pairBefore P y x ≤ E_mid.card := by
    rw [← hmidX0_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hle_right : pairBefore P z y ≤ E_mid.card := by
    rw [← hmidY0_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hmid_pos : 0 < E_mid.card := by
    have he_pos := extCount_pos P
    omega
  have he_pos_q : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hp_le_bal : pairProb P y x ≤ posetBalance P := by
    have hadd := pairBefore_add_pairBefore_of_ne P hxy.1
    have hle_yx : pairBefore P y x ≤ pairBefore P x y := by omega
    have hprob_le : pairProb P y x ≤ pairProb P x y := by
      unfold pairProb
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_yx) (le_of_lt he_pos_q)
    have hmin_eq : pairBalance P x y = pairProb P y x := min_eq_right hprob_le
    rw [← hmin_eq]
    exact le_posetBalance_of_incomp P hxy
  have hp'_le_bal : pairProb P z y ≤ posetBalance P := by
    have hadd := pairBefore_add_pairBefore_of_ne P hyz.1
    have hle_zy : pairBefore P z y ≤ pairBefore P y z := by omega
    have hprob_le : pairProb P z y ≤ pairProb P y z := by
      unfold pairProb
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_zy) (le_of_lt he_pos_q)
    have hmin_eq : pairBalance P y z = pairProb P z y := min_eq_right hprob_le
    rw [← hmin_eq]
    exact le_posetBalance_of_incomp P hyz
  exact ⟨hpart_ext, hmidX0_eq, hmidY0_eq, hright_X0_prod, hleft_Y0_prod,
    hmid_pos, hp_le_bal, hp'_le_bal⟩

private theorem sum_le_sum_of_subset_nonneg_tt {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  rw [← hunion, Finset.sum_union hdisj]
  have hnn : 0 ≤ ∑ x ∈ t \ s, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  linarith

private theorem rigid_ratio_algebra {p m e : ℚ} (he : e ≠ 0) (hm : m ≠ 0) :
    (1 - p / e) * (1 - (p / e) / (m / e)) = ((m - p) * (e - p)) / (e * m) := by
  have hme : m / e ≠ 0 := div_ne_zero hm he
  have h1 : 1 - p / e = (e - p) / e := by
    rw [eq_div_iff he, sub_mul, one_mul, div_mul_cancel₀ _ he]
  have h2 : (p / e) / (m / e) = p / m := by
    symm
    rw [eq_div_iff hme, eq_div_iff he]
    calc p / m * (m / e) * e = (p / m) * ((m / e) * e) := by ring
      _ = (p / m) * m := by rw [div_mul_cancel₀ _ he]
      _ = p := div_mul_cancel₀ _ hm
  have h3 : 1 - p / m = (m - p) / m := by
    rw [eq_div_iff hm, sub_mul, one_mul, div_mul_cancel₀ _ hm]
  rw [h1, h2, h3, eq_div_iff (mul_ne_zero he hm)]
  calc (e - p) / e * ((m - p) / m) * (e * m)
      = ((e - p) / e * e) * ((m - p) / m * m) := by ring
    _ = (e - p) * (m - p) := by rw [div_mul_cancel₀ _ he, div_mul_cancel₀ _ hm]
    _ = (m - p) * (e - p) := mul_comm _ _

private theorem rigid_avgRank_diff_eqs {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y z : V}
    (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z)
    (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
    (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0) :
    avgRank0 P y - avgRank0 P x =
      1 - 2 * pairProb P y x + pairProb P z y +
        (∑ σ ∈ linearExtensions P,
          (((lowerSet P y).filter (fun w => σ x < σ w)).card : ℚ)) / (extCount P : ℚ) ∧
    avgRank0 P z - avgRank0 P y =
      1 + pairProb P y x - 2 * pairProb P z y +
        (∑ σ ∈ linearExtensions P,
          (((upperSet P y).filter (fun w => σ w < σ z)).card : ℚ)) / (extCount P : ℚ) := by
  let L := lowerSet P y
  let U := upperSet P y
  let Xcnt : (V ≃ Fin (Fintype.card V)) → ℕ := fun σ => (L.filter (fun w => σ x < σ w)).card
  let Ycnt : (V ≃ Fin (Fintype.card V)) → ℕ := fun σ => (U.filter (fun w => σ w < σ z)).card
  have he_ne : (extCount P : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos P))
  have hper_yx : ∀ σ ∈ linearExtensions P,
      ((σ y).val : ℚ) - ((σ x).val : ℚ) =
        1 - 2 * (if σ y < σ x then (1 : ℚ) else 0) + (if σ z < σ y then (1 : ℚ) else 0) + (Xcnt σ : ℚ) := by
    intro σ hσ_mem
    have hσ := mem_linearExtensions.mp hσ_mem
    have hne_xy : σ x ≠ σ y := fun h => hxy.1 (σ.injective h)
    have hne_yz : σ y ≠ σ z := fun h => hyz.1 (σ.injective h)
    rcases lt_or_gt_of_ne hne_xy with h1 | h2
    · rcases lt_or_gt_of_ne hne_yz with h3 | h4
      · rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).2.1 ⟨h1, h3⟩ with
          ⟨hy_val, hx_sum, _, _, _⟩
        rw [if_neg (lt_asymm h1), if_neg (lt_asymm h3)]
        have hq1 : ((σ y).val : ℚ) = (L.card : ℚ) + 1 := by exact_mod_cast hy_val
        have hq2 : ((σ x).val : ℚ) + (Xcnt σ : ℚ) = (L.card : ℚ) := by exact_mod_cast hx_sum
        linarith
      · rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).2.2 h4 with
          ⟨hy_val, _, _, hx_sum, _⟩
        rw [if_neg (lt_asymm h1), if_pos h4]
        have hq1 : ((σ y).val : ℚ) = (L.card : ℚ) + 2 := by exact_mod_cast hy_val
        have hq2 : ((σ x).val : ℚ) + (Xcnt σ : ℚ) = (L.card : ℚ) := by exact_mod_cast hx_sum
        linarith
    · rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).1 h2 with
        ⟨hy_val, hx_val, hL_lt, _, _⟩
      have hX0 : Xcnt σ = 0 := by
        dsimp only [Xcnt]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hwL hxw; exact lt_asymm (hL_lt w hwL) hxw
      rw [if_pos h2, if_neg (lt_asymm (lt_trans h2 (hσ x z hxz))), hX0, Nat.cast_zero]
      have hq1 : ((σ y).val : ℚ) = (L.card : ℚ) := by exact_mod_cast hy_val
      have hq2 : ((σ x).val : ℚ) = (L.card : ℚ) + 1 := by exact_mod_cast hx_val
      linarith
  have hper_zy : ∀ σ ∈ linearExtensions P,
      ((σ z).val : ℚ) - ((σ y).val : ℚ) =
        1 + (if σ y < σ x then (1 : ℚ) else 0) - 2 * (if σ z < σ y then (1 : ℚ) else 0) + (Ycnt σ : ℚ) := by
    intro σ hσ_mem
    have hσ := mem_linearExtensions.mp hσ_mem
    have hne_xy : σ x ≠ σ y := fun h => hxy.1 (σ.injective h)
    have hne_yz : σ y ≠ σ z := fun h => hyz.1 (σ.injective h)
    rcases lt_or_gt_of_ne hne_xy with h1 | h2
    · rcases lt_or_gt_of_ne hne_yz with h3 | h4
      · rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).2.1 ⟨h1, h3⟩ with
          ⟨hy_val, _, _, _, hz_val⟩
        rw [if_neg (lt_asymm h1), if_neg (lt_asymm h3)]
        have hq1 : ((σ y).val : ℚ) = (L.card : ℚ) + 1 := by exact_mod_cast hy_val
        have hq2 : ((σ z).val : ℚ) = (L.card : ℚ) + 2 + (Ycnt σ : ℚ) := by exact_mod_cast hz_val
        linarith
      · rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).2.2 h4 with
          ⟨hy_val, hz_val, hU_gt, _, _⟩
        have hY0 : Ycnt σ = 0 := by
          dsimp only [Ycnt]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hwU hwz; exact lt_asymm (hU_gt w hwU) hwz
        rw [if_neg (lt_asymm h1), if_pos h4, hY0, Nat.cast_zero]
        have hq1 : ((σ y).val : ℚ) = (L.card : ℚ) + 2 := by exact_mod_cast hy_val
        have hq2 : ((σ z).val : ℚ) = (L.card : ℚ) + 1 := by exact_mod_cast hz_val
        linarith
    · rcases (rigid_cut_facts P hxz hxy hyz hcov htrip hσ_mem).1 h2 with
        ⟨hy_val, _, _, _, hz_val⟩
      rw [if_pos h2, if_neg (lt_asymm (lt_trans h2 (hσ x z hxz)))]
      have hq1 : ((σ y).val : ℚ) = (L.card : ℚ) := by exact_mod_cast hy_val
      have hq2 : ((σ z).val : ℚ) = (L.card : ℚ) + 2 + (Ycnt σ : ℚ) := by exact_mod_cast hz_val
      linarith
  have hs1 : ∑ _ ∈ linearExtensions P, (1 : ℚ) = (extCount P : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hs2 : ∑ σ ∈ linearExtensions P, (if σ y < σ x then (1 : ℚ) else 0) = (pairBefore P y x : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  have hs3 : ∑ σ ∈ linearExtensions P, (if σ z < σ y then (1 : ℚ) else 0) = (pairBefore P z y : ℚ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
  constructor
  · have h1 : ∑ σ ∈ linearExtensions P, (((σ y).val : ℚ) - ((σ x).val : ℚ)) =
        (extCount P : ℚ) - 2 * (pairBefore P y x : ℚ) + (pairBefore P z y : ℚ) +
          ∑ σ ∈ linearExtensions P, (Xcnt σ : ℚ) := by
      rw [Finset.sum_congr rfl hper_yx, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2, hs3]
    rw [Finset.sum_sub_distrib] at h1
    change avgRank0 P y - avgRank0 P x =
      1 - 2 * pairProb P y x + pairProb P z y +
        (∑ σ ∈ linearExtensions P, (Xcnt σ : ℚ)) / (extCount P : ℚ)
    unfold avgRank0 pairProb
    rw [← sub_div, h1]
    symm
    rw [eq_div_iff he_ne]
    calc (1 - 2 * ((pairBefore P y x : ℚ) / (extCount P : ℚ)) +
            (pairBefore P z y : ℚ) / (extCount P : ℚ) +
            (∑ σ ∈ linearExtensions P, (Xcnt σ : ℚ)) / (extCount P : ℚ)) * (extCount P : ℚ)
        = (extCount P : ℚ) -
            2 * (((pairBefore P y x : ℚ) / (extCount P : ℚ)) * (extCount P : ℚ)) +
            ((pairBefore P z y : ℚ) / (extCount P : ℚ)) * (extCount P : ℚ) +
            ((∑ σ ∈ linearExtensions P, (Xcnt σ : ℚ)) / (extCount P : ℚ)) * (extCount P : ℚ) := by ring
      _ = (extCount P : ℚ) - 2 * (pairBefore P y x : ℚ) + (pairBefore P z y : ℚ) +
            ∑ σ ∈ linearExtensions P, (Xcnt σ : ℚ) := by
          rw [div_mul_cancel₀ _ he_ne, div_mul_cancel₀ _ he_ne, div_mul_cancel₀ _ he_ne]
  · have h1 : ∑ σ ∈ linearExtensions P, (((σ z).val : ℚ) - ((σ y).val : ℚ)) =
        (extCount P : ℚ) + (pairBefore P y x : ℚ) - 2 * (pairBefore P z y : ℚ) +
          ∑ σ ∈ linearExtensions P, (Ycnt σ : ℚ) := by
      rw [Finset.sum_congr rfl hper_zy, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, hs3]
    rw [Finset.sum_sub_distrib] at h1
    change avgRank0 P z - avgRank0 P y =
      1 + pairProb P y x - 2 * pairProb P z y +
        (∑ σ ∈ linearExtensions P, (Ycnt σ : ℚ)) / (extCount P : ℚ)
    unfold avgRank0 pairProb
    rw [← sub_div, h1]
    symm
    rw [eq_div_iff he_ne]
    calc (1 + (pairBefore P y x : ℚ) / (extCount P : ℚ) -
            2 * ((pairBefore P z y : ℚ) / (extCount P : ℚ)) +
            (∑ σ ∈ linearExtensions P, (Ycnt σ : ℚ)) / (extCount P : ℚ)) * (extCount P : ℚ)
        = (extCount P : ℚ) +
            ((pairBefore P y x : ℚ) / (extCount P : ℚ)) * (extCount P : ℚ) -
            2 * (((pairBefore P z y : ℚ) / (extCount P : ℚ)) * (extCount P : ℚ)) +
            ((∑ σ ∈ linearExtensions P, (Ycnt σ : ℚ)) / (extCount P : ℚ)) * (extCount P : ℚ) := by ring
      _ = (extCount P : ℚ) + (pairBefore P y x : ℚ) - 2 * (pairBefore P z y : ℚ) +
            ∑ σ ∈ linearExtensions P, (Ycnt σ : ℚ) := by
          rw [div_mul_cancel₀ _ he_ne, div_mul_cancel₀ _ he_ne, div_mul_cancel₀ _ he_ne]

private theorem rigid_alpha_lower_bound {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y z : V}
    (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z)
    (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
    (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0) :
    (1 - pairProb P y x) * (1 - pairProb P y x / (1 - pairProb P y x - pairProb P z y)) ≤
      (∑ σ ∈ linearExtensions P,
        (((lowerSet P y).filter (fun w => σ x < σ w)).card : ℚ)) / (extCount P : ℚ) := by
  let L := lowerSet P y
  let E_mid := (linearExtensions P).filter (fun σ => σ x < σ y ∧ σ y < σ z)
  let E_right := (linearExtensions P).filter (fun σ => σ z < σ y)
  let E_mid_X0 := E_mid.filter (fun σ => ∀ w ∈ L, σ w < σ x)
  let E_mid_Xpos := E_mid.filter (fun σ => ¬ ∀ w ∈ L, σ w < σ x)
  let E_right_X0 := E_right.filter (fun σ => ∀ w ∈ L, σ w < σ x)
  let E_right_Xpos := E_right.filter (fun σ => ¬ ∀ w ∈ L, σ w < σ x)
  let Xcnt : (V ≃ Fin (Fintype.card V)) → ℕ := fun σ => (L.filter (fun w => σ x < σ w)).card
  rcases rigid_bijection_counts P hxz hxy hyz hcov htrip with
    ⟨hpart_ext, hmidX0_eq, _, hright_X0_prod, _, hmid_pos, _, _⟩
  have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have he_ne : (extCount P : ℚ) ≠ 0 := ne_of_gt he_pos
  have hm_pos : (0 : ℚ) < (E_mid.card : ℚ) := Nat.cast_pos.mpr hmid_pos
  have hm_ne : (E_mid.card : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hdisj_MR : Disjoint E_mid_Xpos E_right_Xpos := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  have hsub_MR : E_mid_Xpos ∪ E_right_Xpos ⊆ linearExtensions P := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h1 | h2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have hX_ge1 : ∀ σ ∈ E_mid_Xpos ∪ E_right_Xpos, (1 : ℚ) ≤ (Xcnt σ : ℚ) := by
    intro σ hσ
    have hnot : ¬ ∀ w ∈ L, σ w < σ x := by
      rcases Finset.mem_union.mp hσ with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp h2).2
    have hex : ∃ w ∈ L, σ x ≤ σ w := by
      by_contra hall
      apply hnot
      intro w hwL
      by_contra hge
      exact hall ⟨w, hwL, le_of_not_gt hge⟩
    rcases hex with ⟨w, hwL, hxw_le⟩
    have hwx : w ≠ x := fun h => hxy.2.1 (h ▸ (Finset.mem_filter.mp hwL).2)
    have hxw_lt : σ x < σ w := lt_of_le_of_ne hxw_le (fun h => hwx (σ.injective h.symm))
    have hpos : 0 < Xcnt σ := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwL, hxw_lt⟩⟩
    exact_mod_cast hpos
  have hsum_ge : ((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) ≤
      ∑ σ ∈ linearExtensions P, (Xcnt σ : ℚ) := by
    have h1 : ((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) =
        ∑ _ ∈ E_mid_Xpos ∪ E_right_Xpos, (1 : ℚ) := by
      rw [Finset.sum_const, Finset.card_union_of_disjoint hdisj_MR, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [h1]
    exact le_trans (Finset.sum_le_sum hX_ge1)
      (sum_le_sum_of_subset_nonneg_tt hsub_MR (fun _ _ => Nat.cast_nonneg _))
  have hmid_part : E_mid_X0.card + E_mid_Xpos.card = E_mid.card := by
    have hd : Disjoint E_mid_X0 E_mid_Xpos := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : E_mid_X0 ∪ E_mid_Xpos = E_mid := by
      ext σ; simp only [E_mid_X0, E_mid_Xpos, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hright_part : E_right_X0.card + E_right_Xpos.card = pairBefore P z y := by
    have hd : Disjoint E_right_X0 E_right_Xpos := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : E_right_X0 ∪ E_right_Xpos = E_right := by
      ext σ; simp only [E_right_X0, E_right_Xpos, Finset.mem_union, Finset.mem_filter]; tauto
    change E_right_X0.card + E_right_Xpos.card = E_right.card
    rw [← Finset.card_union_of_disjoint hd, hu]
  have he_q : (extCount P : ℚ) = (E_mid.card : ℚ) + (pairBefore P y x : ℚ) + (pairBefore P z y : ℚ) := by
    exact_mod_cast hpart_ext
  have hmid_q : (E_mid_Xpos.card : ℚ) = (E_mid.card : ℚ) - (pairBefore P y x : ℚ) := by
    have hmidX0_eq' : E_mid_X0.card = pairBefore P y x := hmidX0_eq
    have hnat : pairBefore P y x + E_mid_Xpos.card = E_mid.card := by
      rw [← hmidX0_eq']; exact hmid_part
    have h : (pairBefore P y x : ℚ) + (E_mid_Xpos.card : ℚ) = (E_mid.card : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hright_q : (E_right_Xpos.card : ℚ) = (pairBefore P z y : ℚ) - (E_right_X0.card : ℚ) := by
    have h : (E_right_X0.card : ℚ) + (E_right_Xpos.card : ℚ) = (pairBefore P z y : ℚ) := by
      exact_mod_cast hright_part
    linarith
  have hprod_q : (E_right_X0.card : ℚ) * (E_mid.card : ℚ) =
      (pairBefore P y x : ℚ) * (pairBefore P z y : ℚ) := by
    exact_mod_cast hright_X0_prod
  have hnum_eq : ((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) * (E_mid.card : ℚ) =
      ((E_mid.card : ℚ) - (pairBefore P y x : ℚ)) * ((extCount P : ℚ) - (pairBefore P y x : ℚ)) := by
    have h3 : (E_right_Xpos.card : ℚ) * (E_mid.card : ℚ) =
        (pairBefore P z y : ℚ) * (E_mid.card : ℚ) - (pairBefore P y x : ℚ) * (pairBefore P z y : ℚ) := by
      rw [hright_q, sub_mul, hprod_q]
    have h4 : ((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) * (E_mid.card : ℚ) =
        ((E_mid.card : ℚ) - (pairBefore P y x : ℚ)) * ((E_mid.card : ℚ) + (pairBefore P z y : ℚ)) := by
      rw [add_mul, hmid_q, h3]; ring
    have h5 : (E_mid.card : ℚ) + (pairBefore P z y : ℚ) = (extCount P : ℚ) - (pairBefore P y x : ℚ) := by
      linarith
    rw [h4, h5]
  have h1pp_eq : 1 - pairProb P y x - pairProb P z y = (E_mid.card : ℚ) / (extCount P : ℚ) := by
    unfold pairProb
    rw [← div_self he_ne, ← sub_div, ← sub_div]
    congr 1; linarith
  have hid : (1 - pairProb P y x) * (1 - pairProb P y x / (1 - pairProb P y x - pairProb P z y)) =
      ((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) / (extCount P : ℚ) := by
    rw [h1pp_eq]
    have hL : ((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) / (extCount P : ℚ) =
        (((E_mid_Xpos.card : ℚ) + (E_right_Xpos.card : ℚ)) * (E_mid.card : ℚ)) /
          ((extCount P : ℚ) * (E_mid.card : ℚ)) := (mul_div_mul_right _ _ hm_ne).symm
    rw [hL, hnum_eq]
    unfold pairProb
    exact rigid_ratio_algebra he_ne hm_ne
  rw [hid]
  exact div_le_div_of_nonneg_right hsum_ge (le_of_lt he_pos)

private theorem rigid_beta_lower_bound {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y z : V}
    (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z)
    (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z))
    (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0) :
    (1 - pairProb P z y) * (1 - pairProb P z y / (1 - pairProb P y x - pairProb P z y)) ≤
      (∑ σ ∈ linearExtensions P,
        (((upperSet P y).filter (fun w => σ w < σ z)).card : ℚ)) / (extCount P : ℚ) := by
  let U := upperSet P y
  let E_mid := (linearExtensions P).filter (fun σ => σ x < σ y ∧ σ y < σ z)
  let E_left := (linearExtensions P).filter (fun σ => σ y < σ x)
  let E_mid_Y0 := E_mid.filter (fun σ => ∀ w ∈ U, σ z < σ w)
  let E_mid_Ypos := E_mid.filter (fun σ => ¬ ∀ w ∈ U, σ z < σ w)
  let E_left_Y0 := E_left.filter (fun σ => ∀ w ∈ U, σ z < σ w)
  let E_left_Ypos := E_left.filter (fun σ => ¬ ∀ w ∈ U, σ z < σ w)
  let Ycnt : (V ≃ Fin (Fintype.card V)) → ℕ := fun σ => (U.filter (fun w => σ w < σ z)).card
  rcases rigid_bijection_counts P hxz hxy hyz hcov htrip with
    ⟨hpart_ext, _, hmidY0_eq, _, hleft_Y0_prod, hmid_pos, _, _⟩
  have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have he_ne : (extCount P : ℚ) ≠ 0 := ne_of_gt he_pos
  have hm_pos : (0 : ℚ) < (E_mid.card : ℚ) := Nat.cast_pos.mpr hmid_pos
  have hm_ne : (E_mid.card : ℚ) ≠ 0 := ne_of_gt hm_pos
  have hdisj_ML : Disjoint E_mid_Ypos E_left_Ypos := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    exact lt_asymm (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
  have hsub_ML : E_mid_Ypos ∪ E_left_Ypos ⊆ linearExtensions P := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h1 | h2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
  have hY_ge1 : ∀ σ ∈ E_mid_Ypos ∪ E_left_Ypos, (1 : ℚ) ≤ (Ycnt σ : ℚ) := by
    intro σ hσ
    have hnot : ¬ ∀ w ∈ U, σ z < σ w := by
      rcases Finset.mem_union.mp hσ with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp h2).2
    have hex : ∃ w ∈ U, σ w ≤ σ z := by
      by_contra hall
      apply hnot
      intro w hwU
      by_contra hge
      exact hall ⟨w, hwU, le_of_not_gt hge⟩
    rcases hex with ⟨w, hwU, hwz_le⟩
    have hwz : w ≠ z := fun h => hyz.2.1 (h ▸ (Finset.mem_filter.mp hwU).2)
    have hwz_lt : σ w < σ z := lt_of_le_of_ne hwz_le (fun h => hwz (σ.injective h))
    have hpos : 0 < Ycnt σ := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwU, hwz_lt⟩⟩
    exact_mod_cast hpos
  have hsum_ge : ((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) ≤
      ∑ σ ∈ linearExtensions P, (Ycnt σ : ℚ) := by
    have h1 : ((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) =
        ∑ _ ∈ E_mid_Ypos ∪ E_left_Ypos, (1 : ℚ) := by
      rw [Finset.sum_const, Finset.card_union_of_disjoint hdisj_ML, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [h1]
    exact le_trans (Finset.sum_le_sum hY_ge1)
      (sum_le_sum_of_subset_nonneg_tt hsub_ML (fun _ _ => Nat.cast_nonneg _))
  have hmid_part : E_mid_Y0.card + E_mid_Ypos.card = E_mid.card := by
    have hd : Disjoint E_mid_Y0 E_mid_Ypos := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : E_mid_Y0 ∪ E_mid_Ypos = E_mid := by
      ext σ; simp only [E_mid_Y0, E_mid_Ypos, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hleft_part : E_left_Y0.card + E_left_Ypos.card = pairBefore P y x := by
    have hd : Disjoint E_left_Y0 E_left_Ypos := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : E_left_Y0 ∪ E_left_Ypos = E_left := by
      ext σ; simp only [E_left_Y0, E_left_Ypos, Finset.mem_union, Finset.mem_filter]; tauto
    change E_left_Y0.card + E_left_Ypos.card = E_left.card
    rw [← Finset.card_union_of_disjoint hd, hu]
  have he_q : (extCount P : ℚ) = (E_mid.card : ℚ) + (pairBefore P y x : ℚ) + (pairBefore P z y : ℚ) := by
    exact_mod_cast hpart_ext
  have hmid_q : (E_mid_Ypos.card : ℚ) = (E_mid.card : ℚ) - (pairBefore P z y : ℚ) := by
    have hmidY0_eq' : E_mid_Y0.card = pairBefore P z y := hmidY0_eq
    have hnat : pairBefore P z y + E_mid_Ypos.card = E_mid.card := by
      rw [← hmidY0_eq']; exact hmid_part
    have h : (pairBefore P z y : ℚ) + (E_mid_Ypos.card : ℚ) = (E_mid.card : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hleft_q : (E_left_Ypos.card : ℚ) = (pairBefore P y x : ℚ) - (E_left_Y0.card : ℚ) := by
    have h : (E_left_Y0.card : ℚ) + (E_left_Ypos.card : ℚ) = (pairBefore P y x : ℚ) := by
      exact_mod_cast hleft_part
    linarith
  have hprod_q : (E_left_Y0.card : ℚ) * (E_mid.card : ℚ) =
      (pairBefore P z y : ℚ) * (pairBefore P y x : ℚ) := by
    exact_mod_cast hleft_Y0_prod
  have hnum_eq : ((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) * (E_mid.card : ℚ) =
      ((E_mid.card : ℚ) - (pairBefore P z y : ℚ)) * ((extCount P : ℚ) - (pairBefore P z y : ℚ)) := by
    have h3 : (E_left_Ypos.card : ℚ) * (E_mid.card : ℚ) =
        (pairBefore P y x : ℚ) * (E_mid.card : ℚ) - (pairBefore P z y : ℚ) * (pairBefore P y x : ℚ) := by
      rw [hleft_q, sub_mul, hprod_q]
    have h4 : ((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) * (E_mid.card : ℚ) =
        ((E_mid.card : ℚ) - (pairBefore P z y : ℚ)) * ((E_mid.card : ℚ) + (pairBefore P y x : ℚ)) := by
      rw [add_mul, hmid_q, h3]; ring
    have h5 : (E_mid.card : ℚ) + (pairBefore P y x : ℚ) = (extCount P : ℚ) - (pairBefore P z y : ℚ) := by
      linarith
    rw [h4, h5]
  have h1pp_eq : 1 - pairProb P y x - pairProb P z y = (E_mid.card : ℚ) / (extCount P : ℚ) := by
    unfold pairProb
    rw [← div_self he_ne, ← sub_div, ← sub_div]
    congr 1; linarith
  have hid : (1 - pairProb P z y) * (1 - pairProb P z y / (1 - pairProb P y x - pairProb P z y)) =
      ((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) / (extCount P : ℚ) := by
    rw [h1pp_eq]
    have hL : ((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) / (extCount P : ℚ) =
        (((E_mid_Ypos.card : ℚ) + (E_left_Ypos.card : ℚ)) * (E_mid.card : ℚ)) /
          ((extCount P : ℚ) * (E_mid.card : ℚ)) := (mul_div_mul_right _ _ hm_ne).symm
    rw [hL, hnum_eq]
    unfold pairProb
    exact rigid_ratio_algebra he_ne hm_ne
  rw [hid]
  exact div_le_div_of_nonneg_right hsum_ge (le_of_lt he_pos)

/-- **ACPP Claim 4.3 & Lemma 4.2 Pure-Kernel Rigid-Triple Displacement Recovery**:
For any finite poset `P` with `posetBalance P ≤ 1 / 3`, height ordering `v : Fin (Fintype.card V) ≃ V`
(`∀ i j, i ≤ j → avgRank0 P (v i) ≤ avgRank0 P (v j)`), minimum-height index `i₀` (`i₀.val = 0`),
and consecutive rigid BFT triple `(v k₀, v k₁, v k₂)` (`k₁ = k₀ + 1`, `k₂ = k₀ + 2`,
`v k₀ < v k₂`, `v k₀ ∥ v k₁`, `v k₁ ∥ v k₂`, cover `v k₀ ⋖ v k₂`, zero adjacent-inversion
triple counts, `avgRank0 P (v k₂) ≤ avgRank0 P (v k₀) + 2`, and extremal endpoint displacement
`∀ i, |avgRank0 P (v i) - i| ≤ max |avgRank0 P (v k₀) - k₀| |avgRank0 P (v k₂) - k₂|`):
1. `k₀.val = (lowerSet P (v k₁)).card` (identifying `x = v_m`, `y = v_{m+1}`, `z = v_{m+2}`);
2. `pairProb P (v k₁) (v k₀) ≤ posetBalance P` and `pairProb P (v k₂) (v k₁) ≤ posetBalance P`;
3. Claim 4.3 two displacement inequalities with `a := posetBalance P` and
   `V(a) := (1 - a)(1 - 3a)/(1 - 2a)`:
   `V(a) - a ≤ avgRank0 P (v k₂) - k₂.val` and `avgRank0 P (v k₀) - k₀.val ≤ a - V(a)`;
4. Connecting the maximum endpoint displacement to the minimum-height vertex `v i₀`:
   `avgRank0 P (v i₀) ≤ max |avgRank0 P (v k₀) - k₀.val| |avgRank0 P (v k₂) - k₂.val|` and
   `avgRank0 P (v i₀) ≤ a - V(a)`. -/
theorem acpp_rigid_claim43_displacement_bound {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (v : Fin (Fintype.card V) ≃ V)
    (i₀ k₀ k₁ k₂ : Fin (Fintype.card V))
    (hi₀ : i₀.val = 0) (hk₁ : k₁.val = k₀.val + 1) (hk₂ : k₂.val = k₀.val + 2)
    (hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v i) ≤ avgRank0 P (v j))
    (hxz : P.lt (v k₀) (v k₂))
    (hxy : P.incomp (v k₀) (v k₁))
    (hyz : P.incomp (v k₁) (v k₂))
    (hcov : ∀ w : V, ¬ (P.lt (v k₀) w ∧ P.lt w (v k₂)))
    (htrip : ∀ w : V,
      tripleBefore P (v k₁) w (v k₀) = 0 ∧ tripleBefore P (v k₂) w (v k₁) = 0)
    (hspan : avgRank0 P (v k₂) ≤ avgRank0 P (v k₀) + 2)
    (hext : ∀ i : Fin (Fintype.card V),
      |avgRank0 P (v i) - (i.val : ℚ)| ≤
        max |avgRank0 P (v k₀) - (k₀.val : ℚ)|
            |avgRank0 P (v k₂) - (k₂.val : ℚ)|)
    (hbal_le : posetBalance P ≤ (1 : ℚ) / 3) :
    k₀.val = (lowerSet P (v k₁)).card ∧
    pairProb P (v k₁) (v k₀) ≤ posetBalance P ∧
    pairProb P (v k₂) (v k₁) ≤ posetBalance P ∧
    ((1 - posetBalance P) * (1 - 3 * posetBalance P) / (1 - 2 * posetBalance P) - posetBalance P ≤
        avgRank0 P (v k₂) - (k₂.val : ℚ) ∧
      avgRank0 P (v k₀) - (k₀.val : ℚ) ≤
        posetBalance P -
          (1 - posetBalance P) * (1 - 3 * posetBalance P) / (1 - 2 * posetBalance P)) ∧
    avgRank0 P (v i₀) ≤
      max |avgRank0 P (v k₀) - (k₀.val : ℚ)| |avgRank0 P (v k₂) - (k₂.val : ℚ)| ∧
    avgRank0 P (v i₀) ≤
      posetBalance P -
        (1 - posetBalance P) * (1 - 3 * posetBalance P) / (1 - 2 * posetBalance P) := by
  let x := v k₀
  let y := v k₁
  let z := v k₂
  let L := lowerSet P y
  change P.lt x z at hxz
  change P.incomp x y at hxy
  change P.incomp y z at hyz
  change ∀ w : V, ¬ (P.lt x w ∧ P.lt w z) at hcov
  change ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0 at htrip
  change avgRank0 P z ≤ avgRank0 P x + 2 at hspan
  rcases adjacent_inversions_imp_rigid_structure P hxz hxy hyz hcov htrip with
    ⟨_, _, _, _, hnbhd, hrank_y⟩
  have hrank_y' : avgRank0 P y = (L.card : ℚ) + 1 - pairProb P y x + pairProb P z y := hrank_y
  have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have he_ne : (extCount P : ℚ) ≠ 0 := ne_of_gt he_pos
  have havg_lt : ∀ a b : V, P.lt a b → avgRank0 P a < avgRank0 P b := by
    intro a b hab
    have hsum_le : (∑ σ ∈ linearExtensions P, ((σ a).val : ℚ)) + (extCount P : ℚ) ≤
        ∑ σ ∈ linearExtensions P, ((σ b).val : ℚ) := by
      have h1 : (∑ σ ∈ linearExtensions P, ((σ a).val : ℚ)) + (extCount P : ℚ) =
          ∑ σ ∈ linearExtensions P, (((σ a).val : ℚ) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
      rw [h1]
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hlt : (σ a).val + 1 ≤ (σ b).val :=
        Nat.succ_le_of_lt (Fin.lt_def.mp ((mem_linearExtensions.mp hσ) a b hab))
      exact_mod_cast hlt
    have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt he_pos)
    have hsplit : ((∑ σ ∈ linearExtensions P, ((σ a).val : ℚ)) + (extCount P : ℚ)) / (extCount P : ℚ) =
        avgRank0 P a + 1 := by
      unfold avgRank0; rw [add_div, div_self he_ne]
    change _ ≤ avgRank0 P b at hdiv
    linarith
  have hk₀_eq : k₀.val = L.card := by
    have hmem_iff : ∀ i : Fin (Fintype.card V), v i ∈ L ↔ i.val < k₀.val := by
      intro i
      constructor
      · intro hiL
        have hlt_y : avgRank0 P (v i) < avgRank0 P (v k₁) :=
          havg_lt (v i) y (Finset.mem_filter.mp hiL).2
        have hnot_ge : ¬ k₁ ≤ i := fun hle => not_le_of_gt hlt_y (hmono k₁ i hle)
        have hne_k₀ : i ≠ k₀ := fun heq => hxy.2.1 (by
          have := (Finset.mem_filter.mp hiL).2; rwa [heq] at this)
        have hi_lt1 : i.val < k₁.val := lt_of_not_ge (fun h : k₁.val ≤ i.val => hnot_ge h)
        have hi_ne0 : i.val ≠ k₀.val := fun h => hne_k₀ (Fin.ext h)
        omega
      · intro hilt
        by_contra hnotL
        have hnot_lt : ¬ P.lt (v i) y := fun h => hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        by_cases hyi : P.lt y (v i)
        · have hlt_i : avgRank0 P (v k₁) < avgRank0 P (v i) := havg_lt y (v i) hyi
          have hle_i := hmono i k₁ (show i.val ≤ k₁.val by omega)
          linarith
        · by_cases heq : v i = y
          · have hi1 : i = k₁ := v.injective heq
            have : i.val = k₁.val := congrArg Fin.val hi1
            omega
          · have hinc : v i ∈ incompNbhd P y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm heq, hyi, hnot_lt⟩
            rw [hnbhd, Finset.mem_insert, Finset.mem_singleton] at hinc
            rcases hinc with h0 | h2
            · have : i.val = k₀.val := congrArg Fin.val (v.injective h0); omega
            · have : i.val = k₂.val := congrArg Fin.val (v.injective h2); omega
    rw [← Finset.card_range k₀.val]
    symm
    refine Finset.card_bij (fun u _ => (v.symm u).val)
      (fun u hu => Finset.mem_range.mpr ((hmem_iff (v.symm u)).mp (by simpa using hu)))
      (fun u₁ _ u₂ _ h => v.symm.injective (Fin.ext h))
      (fun j hj => by
        have hjlt : j < k₀.val := Finset.mem_range.mp hj
        let fj : Fin (Fintype.card V) := ⟨j, lt_trans hjlt k₀.isLt⟩
        exact ⟨v fj, (hmem_iff fj).mpr hjlt, by simp [fj]⟩)
  rcases rigid_bijection_counts P hxz hxy hyz hcov htrip with
    ⟨_, _, _, _, _, _, hp_le_bal, hp'_le_bal⟩
  rcases rigid_avgRank_diff_eqs P hxz hxy hyz hcov htrip with ⟨hsum_yx, hsum_zy⟩
  have hα_ge := rigid_alpha_lower_bound P hxz hxy hyz hcov htrip
  have hβ_ge := rigid_beta_lower_bound P hxz hxy hyz hcov htrip
  let α : ℚ := (∑ σ ∈ linearExtensions P,
    (((lowerSet P y).filter (fun w => σ x < σ w)).card : ℚ)) / (extCount P : ℚ)
  let β : ℚ := (∑ σ ∈ linearExtensions P,
    (((upperSet P y).filter (fun w => σ w < σ z)).card : ℚ)) / (extCount P : ℚ)
  change avgRank0 P y - avgRank0 P x = 1 - 2 * pairProb P y x + pairProb P z y + α at hsum_yx
  change avgRank0 P z - avgRank0 P y = 1 + pairProb P y x - 2 * pairProb P z y + β at hsum_zy
  change (1 - pairProb P y x) * (1 - pairProb P y x / (1 - pairProb P y x - pairProb P z y)) ≤ α at hα_ge
  change (1 - pairProb P z y) * (1 - pairProb P z y / (1 - pairProb P y x - pairProb P z y)) ≤ β at hβ_ge
  have hdx_eq : avgRank0 P x - (L.card : ℚ) = pairProb P y x - α := by linarith [hrank_y', hsum_yx]
  have hdz_eq : avgRank0 P z - ((L.card : ℚ) + 2) = β - pairProb P z y := by linarith [hrank_y', hsum_zy]
  let a : ℚ := posetBalance P
  let Va : ℚ := (1 - a) * (1 - 3 * a) / (1 - 2 * a)
  have ha_nn : 0 ≤ a := posetBalance_nonneg P
  have ha_le : a ≤ (1 : ℚ) / 3 := hbal_le
  have hp_le_a : pairProb P y x ≤ a := hp_le_bal
  have hp'_le_a : pairProb P z y ≤ a := hp'_le_bal
  have h12a : (0 : ℚ) < 1 - 2 * a := by linarith
  have h1pp_pos : (0 : ℚ) < 1 - pairProb P y x - pairProb P z y := by linarith
  have h3a_id : (1 - 3 * a) / (1 - 2 * a) = 1 - a / (1 - 2 * a) := by
    symm
    rw [eq_div_iff (ne_of_gt h12a), sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt h12a)]
    ring
  have hVa_eq : Va = (1 - a) * ((1 - 3 * a) / (1 - 2 * a)) := by dsimp [Va]; ring
  have hVa_le_α : Va ≤ α := by
    have hfrac : pairProb P y x / (1 - pairProb P y x - pairProb P z y) ≤ a / (1 - 2 * a) := by
      rw [div_le_div_iff₀ h1pp_pos h12a]
      have hnn1 : 0 ≤ (a - pairProb P y x) * (1 - a) :=
        mul_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ a * (a - pairProb P z y) :=
        mul_nonneg ha_nn (by linarith)
      nlinarith
    have hfac1 : (1 - 3 * a) / (1 - 2 * a) ≤
        1 - pairProb P y x / (1 - pairProb P y x - pairProb P z y) := by linarith
    have hfac2 : (1 - a) * ((1 - 3 * a) / (1 - 2 * a)) ≤
        (1 - pairProb P y x) * (1 - pairProb P y x / (1 - pairProb P y x - pairProb P z y)) :=
      mul_le_mul (by linarith) hfac1 (div_nonneg (by linarith) (le_of_lt h12a)) (by linarith)
    linarith
  have hVa_le_β : Va ≤ β := by
    have hfrac : pairProb P z y / (1 - pairProb P y x - pairProb P z y) ≤ a / (1 - 2 * a) := by
      rw [div_le_div_iff₀ h1pp_pos h12a]
      have hnn1 : 0 ≤ (a - pairProb P z y) * (1 - a) :=
        mul_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ a * (a - pairProb P y x) :=
        mul_nonneg ha_nn (by linarith)
      nlinarith
    have hfac1 : (1 - 3 * a) / (1 - 2 * a) ≤
        1 - pairProb P z y / (1 - pairProb P y x - pairProb P z y) := by linarith
    have hfac2 : (1 - a) * ((1 - 3 * a) / (1 - 2 * a)) ≤
        (1 - pairProb P z y) * (1 - pairProb P z y / (1 - pairProb P y x - pairProb P z y)) :=
      mul_le_mul (by linarith) hfac1 (div_nonneg (by linarith) (le_of_lt h12a)) (by linarith)
    linarith
  have hk₀_q : (k₀.val : ℚ) = (L.card : ℚ) := by exact_mod_cast hk₀_eq
  have hk₂_q : (k₂.val : ℚ) = (L.card : ℚ) + 2 := by
    have : k₂.val = L.card + 2 := by omega
    exact_mod_cast this
  have hdx_le : avgRank0 P x - (k₀.val : ℚ) ≤ a - Va := by linarith [hdx_eq, hVa_le_α, hk₀_q, hp_le_a]
  have hdz_ge : Va - a ≤ avgRank0 P z - (k₂.val : ℚ) := by linarith [hdz_eq, hVa_le_β, hk₂_q, hp'_le_a]
  have hdz_le_dx : avgRank0 P z - (k₂.val : ℚ) ≤ avgRank0 P x - (k₀.val : ℚ) := by linarith [hspan, hk₀_q, hk₂_q]
  have hdx_abs : |avgRank0 P x - (k₀.val : ℚ)| ≤ a - Va := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdz_abs : |avgRank0 P z - (k₂.val : ℚ)| ≤ a - Va := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmax_le : max |avgRank0 P x - (k₀.val : ℚ)| |avgRank0 P z - (k₂.val : ℚ)| ≤ a - Va :=
    max_le hdx_abs hdz_abs
  have h0_le_max : avgRank0 P (v i₀) ≤
      max |avgRank0 P x - (k₀.val : ℚ)| |avgRank0 P z - (k₂.val : ℚ)| := by
    have h := (abs_le.mp (hext i₀)).2
    change avgRank0 P (v i₀) - (i₀.val : ℚ) ≤
      max |avgRank0 P x - (k₀.val : ℚ)| |avgRank0 P z - (k₂.val : ℚ)| at h
    rw [hi₀, Nat.cast_zero, sub_zero] at h
    exact h
  exact ⟨hk₀_eq, hp_le_bal, hp'_le_bal, ⟨hdz_ge, hdx_le⟩, h0_le_max, le_trans h0_le_max hmax_le⟩

/-- Explicit conditional hypothesis based on the ACPP (`arXiv:2609.30888v2`) extremal-configuration classification for a
finite poset `P` with `posetBalance P < 1 / 3` (non-circular: the Claim 4.3 displacement
inequality is NOT assumed, and is instead derived in pure-kernel Lean 4 via
`acpp_rigid_claim43_displacement_bound`):
- `casesABC`: Cases A–C hold (`67 / 242 ≤ posetBalance P`);
- `caseD_nonrigid`: supplies `x ∥ y`, `w` with `0 < tripleBefore P y w x`, and ACPP parameters
  `R, S` with `0 < S < 4 / 5`, `tripleBefore P y w x / extCount P ≤ R ≤ S` (eq. (2.6)),
  `S / 2 ≤ posetBalance P`, and unrelaxed Claim 2.5 `7 ≤ S * (9 + F(1 - R / S))`;
- `caseD_rigid`: supplies a height ordering `v : Fin (Fintype.card V) ≃ V`, a consecutive
  extremal-displacement rigid BFT triple `(v k₀, v k₁, v k₂)` (covering, zero adjacent-inversion
  triple counts, span `≤ 2`, extremal endpoint displacement), and `2 ≤ (minElems P).card`. -/
inductive ACPPExtremalTripleHyp {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) : Prop where
  | casesABC (h : (67 : ℚ) / 242 ≤ posetBalance P)
  | caseD_nonrigid (x y w : V) (R S : ℚ)
      (hxy : P.incomp x y)
      (htrip : 0 < tripleBefore P y w x)
      (hS_pos : 0 < S) (hS_hi : S < (4 : ℚ) / 5)
      (hR_ge_trip : (tripleBefore P y w x : ℚ) / (extCount P : ℚ) ≤ R)
      (hR_le : R ≤ S)
      (hS_bal : S / 2 ≤ posetBalance P)
      (hclaim25 : (7 : ℝ) ≤ (S : ℝ) * (9 + acppClaim25F (1 - (R : ℝ) / (S : ℝ))))
  | caseD_rigid (v : Fin (Fintype.card V) ≃ V) (k₀ k₁ k₂ : Fin (Fintype.card V))
      (hk₁ : k₁.val = k₀.val + 1) (hk₂ : k₂.val = k₀.val + 2)
      (hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v i) ≤ avgRank0 P (v j))
      (hxz : P.lt (v k₀) (v k₂))
      (hxy : P.incomp (v k₀) (v k₁))
      (hyz : P.incomp (v k₁) (v k₂))
      (hcov : ∀ w : V, ¬ (P.lt (v k₀) w ∧ P.lt w (v k₂)))
      (htrip : ∀ w : V,
        tripleBefore P (v k₁) w (v k₀) = 0 ∧ tripleBefore P (v k₂) w (v k₁) = 0)
      (hspan : avgRank0 P (v k₂) ≤ avgRank0 P (v k₀) + 2)
      (hext : ∀ i : Fin (Fintype.card V),
        |avgRank0 P (v i) - (i.val : ℚ)| ≤
          max |avgRank0 P (v k₀) - (k₀.val : ℚ)|
              |avgRank0 P (v k₂) - (k₂.val : ℚ)|)
      (hmin2 : 2 ≤ (minElems P).card)

/-- **Theorem 1.1 & Theorem 7(1) End-to-End Finite-Poset Small-Range Bridge**:
For any finite poset `P` of range $\pi(P) \le D$ ($D \ge 7$), if either $\delta(P) \ge \frac{1}{3}$
or the explicit conditional ACPP extremal-configuration hypothesis `ACPPExtremalTripleHyp P` holds, then
$\delta(P) > C_{\mathrm{BFT}} + \eta_D^\dagger$ and $\delta(P) > C_{\mathrm{BFT}} + \eta_D^\star$.
The nonrigid branch applies `acppClaim25F_strictMono_and_antitone_R` to substitute ACPP eq. (2.6)'s
triple probability into `F(1 - R / S)`, and the rigid branch derives the Claim 4.3 displacement
bound directly from `acpp_rigid_claim43_displacement_bound` (driven by all six outputs of
`adjacent_inversions_imp_rigid_structure`). -/
theorem acpp_small_range_poset_bridge {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hD : 7 ≤ D)
    (hdeg : ∀ v : V, incompDeg P v ≤ D)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P) :
    cBFT + (etaDagger D : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (etaStar D : ℝ) < (posetBalance P : ℝ) := by
  have heta_lt : (etaStar D : ℝ) < (etaDagger D : ℝ) := by
    have hq : etaStar D < etaDagger D := by
      unfold etaStar etaDagger
      have hs := sDagger_strict_lt_totalSlotBound D (by omega)
      have hsp : (0 : ℚ) < 2500 * (sDagger D : ℚ) := by
        have h1 : (0 : ℚ) < (sDagger D : ℚ) := Nat.cast_pos.mpr (sDagger_pos (by omega))
        positivity
      have htp : (0 : ℚ) < 2500 * (totalSlotBound D : ℚ) := by
        have h1 : (0 : ℚ) < (totalSlotBound D : ℚ) := Nat.cast_pos.mpr (totalSlotBound_pos (by omega))
        positivity
      rw [div_lt_div_iff₀ htp hsp]
      have hsq : (sDagger D : ℚ) < (totalSlotBound D : ℚ) := Nat.cast_lt.mpr hs
      nlinarith
    exact Rat.cast_strictMono hq
  suffices hdag : cBFT + (etaDagger D : ℝ) < (posetBalance P : ℝ) by
    exact ⟨hdag, by linarith⟩
  by_cases h13 : (1 : ℚ) / 3 ≤ posetBalance P
  · have h13_r : (1 : ℝ) / 3 ≤ (posetBalance P : ℝ) := by
      have h : ((1 / 3 : ℚ) : ℝ) ≤ (posetBalance P : ℝ) := Rat.cast_mono h13
      push_cast at h; exact h
    exact acpp_sharpened_eta_dagger_bound D hD (posetBalance P : ℝ) (.caseA h13_r)
  · have hbal_lt : posetBalance P < (1 : ℚ) / 3 := lt_of_not_ge h13
    rcases hACPP with h13' | hhyp
    · exact False.elim (h13 h13')
    · cases hhyp with
      | casesABC h67 =>
        have h67_r : (67 : ℝ) / 242 ≤ (posetBalance P : ℝ) := by
          have h : ((67 / 242 : ℚ) : ℝ) ≤ (posetBalance P : ℝ) := Rat.cast_mono h67
          push_cast at h; exact h
        exact acpp_sharpened_eta_dagger_bound D hD (posetBalance P : ℝ) (.caseC h67_r)
      | caseD_nonrigid x y w R S hxy htrip hS_pos hS_hi hR_ge_trip hR_le hS_bal hclaim25 =>
        let p_trip : ℚ := (tripleBefore P y w x : ℚ) / (extCount P : ℚ)
        have hp_lo : rDagger D ≤ p_trip :=
          (turan_karamata_chain_slot_bound P D (by omega) hdeg hxy htrip).2
        have hp_nn : 0 ≤ p_trip := by dsimp [p_trip]; positivity
        have hp_le_S : p_trip ≤ S := le_trans hR_ge_trip hR_le
        have hp_hi : p_trip ≤ 1 := le_trans hp_le_S (by linarith)
        have hS_pos_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
        have hp_nn_r : (0 : ℝ) ≤ (p_trip : ℝ) := by exact_mod_cast hp_nn
        have hp_le_R_r : (p_trip : ℝ) ≤ (R : ℝ) := Rat.cast_mono hR_ge_trip
        have hR_le_S_r : (R : ℝ) ≤ (S : ℝ) := Rat.cast_mono hR_le
        have hF_mono : acppClaim25F (1 - (R : ℝ) / (S : ℝ)) ≤
            acppClaim25F (1 - (p_trip : ℝ) / (S : ℝ)) :=
          acppClaim25F_strictMono_and_antitone_R.2 (p_trip : ℝ) (R : ℝ) (S : ℝ)
            hS_pos_r hp_nn_r hp_le_R_r hR_le_S_r
        have hclaim25_p : (7 : ℝ) ≤ (S : ℝ) * (9 + acppClaim25F (1 - (p_trip : ℝ) / (S : ℝ))) :=
          le_trans hclaim25 (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hS_pos_r))
        have hquad : caseDQuad p_trip S ≤ 0 :=
          (acpp_claim25_imp_caseDQuad hS_pos hS_hi hp_nn hp_le_S hclaim25_p).2.1
        have hS_bal_r : (S : ℝ) / 2 ≤ (posetBalance P : ℝ) := by
          have h : ((S / 2 : ℚ) : ℝ) ≤ (posetBalance P : ℝ) := Rat.cast_mono hS_bal
          push_cast at h; exact h
        exact acpp_sharpened_eta_dagger_bound D hD (posetBalance P : ℝ)
          (.caseD_nonrigid p_trip S hp_lo hp_hi hS_hi hquad hS_bal_r)
      | caseD_rigid v k₀ k₁ k₂ hk₁ hk₂ hmono hxz hxy hyz hcov htrip hspan hext hmin2 =>
        let i₀ : Fin (Fintype.card V) := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k₀.isLt⟩
        have hdisp :=
          (acpp_rigid_claim43_displacement_bound P v i₀ k₀ k₁ k₂ rfl hk₁ hk₂
            hmono hxz hxy hyz hcov htrip hspan hext (le_of_lt hbal_lt)).2.2.2.2.2
        have hM_ge : (1 : ℚ) / (D + 1 : ℚ) ≤ avgRank0 P (v i₀) :=
          (min_incomparability_average P D hmin2 (fun w _ => hdeg w) (v i₀)).2
        have hM_pos : 0 < avgRank0 P (v i₀) := lt_of_lt_of_le (by positivity) hM_ge
        have hrec := acpp_rigid_displacement_imp_M_div_six hbal_lt hM_pos hdisp
        exact acpp_sharpened_eta_dagger_bound D hD (posetBalance P : ℝ)
          (.caseD_rigid (avgRank0 P (v i₀)) hM_ge (le_of_lt hrec))

end AdaptedACPPGlue

/-! ## Corollary 6(3) & Theorem 7(2) Specializations & Conditional Global Tower Assembly -/

section AK25bSpecializations

/-- **Corollary 6(3) & Theorem 7(2) Specializations of the Quantitative AK25b Range Bridge**:
Instantiates `ak25b_quantitative_range_bridge` across all four explicit width thresholds
(`K_one_third`, `K_BFT`, `K_BFT_dagger`, `K_BFT_dagger_1e5`), linking `posetWidthLe P K` and
`posetBalance P` directly to `incompDeg P v ≤ L` and the certified exponential/tower bounds. -/
theorem ak25b_range_bridge_specializations {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) :
    (posetWidthLe P K_one_third → posetBalance P ≤ (1 : ℚ) / 3 →
      AK25bQuantitativeHyp P K_one_third (1 / 6) E_one_third →
      ∀ v : V, incompDeg P v ≤ L_one_third ∧ incompDeg P v < 3 ^ (13 * K_one_third ^ 2)) ∧
    (posetWidthLe P K_BFT → posetBalance P ≤ (5 : ℚ) / 18 →
      AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT →
      ∀ v : V, incompDeg P v ≤ L_BFT ∧ incompDeg P v < 2 ^ (2 ^ 78)) ∧
    (posetWidthLe P K_BFT_dagger → posetBalance P ≤ (5 : ℚ) / 18 →
      AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2)) →
      ∀ v : V, incompDeg P v ≤ L_BFT_dagger ∧ incompDeg P v < 2 ^ (2 ^ 66)) ∧
    (posetWidthLe P K_BFT_dagger_1e5 → posetBalance P ≤ (5 : ℚ) / 18 →
      AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2)) →
      ∀ v : V, incompDeg P v ≤ L_BFT_dagger_1e5 ∧ incompDeg P v < 2 ^ (2 ^ 65)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hw hbal hAK v
    have hE : (1680 : ℚ) / (2 * (1 / 6 : ℚ)) ^ (K_one_third ^ 2) ≤ (E_one_third : ℚ) :=
      le_of_eq (E_BFT_at_exact_ceil (K_one_third ^ 2)).1.symm
    have hle : incompDeg P v ≤ L_one_third :=
      ak25b_quantitative_range_bridge P K_one_third E_one_third (by norm_num) (by norm_num) hE
        hw (by linarith) hAK v
    exact ⟨hle, lt_of_le_of_lt hle L_one_third_lt_pow.1⟩
  · intro hw hbal hAK v
    have hE : (1680 : ℚ) / (2 * (2 / 9 : ℚ)) ^ (K_BFT ^ 2) ≤ (E_BFT : ℚ) :=
      (E_BFT_at_exact_ceil (K_BFT ^ 2)).2.2
    have hle : incompDeg P v ≤ L_BFT :=
      ak25b_quantitative_range_bridge P K_BFT E_BFT (by norm_num) (by norm_num) hE
        hw (by linarith) hAK v
    rcases L_BFT_tower_bounds with ⟨_, _, h16, h78⟩
    exact ⟨hle, lt_of_le_of_lt hle (lt_trans h16 h78)⟩
  · intro hw hbal hAK v
    have hE : (1680 : ℚ) / (2 * (2 / 9 : ℚ)) ^ (K_BFT_dagger ^ 2) ≤ (E_BFT_at (K_BFT_dagger ^ 2) : ℚ) :=
      (E_BFT_at_exact_ceil (K_BFT_dagger ^ 2)).2.2
    have hle : incompDeg P v ≤ L_BFT_dagger :=
      ak25b_quantitative_range_bridge P K_BFT_dagger (E_BFT_at (K_BFT_dagger ^ 2))
        (by norm_num) (by norm_num) hE hw (by linarith) hAK v
    rcases L_BFT_dagger_tower_bounds.1 with ⟨_, _, h16, h66⟩
    exact ⟨hle, lt_of_le_of_lt hle (lt_trans h16 h66)⟩
  · intro hw hbal hAK v
    have hE : (1680 : ℚ) / (2 * (2 / 9 : ℚ)) ^ (K_BFT_dagger_1e5 ^ 2) ≤
        (E_BFT_at (K_BFT_dagger_1e5 ^ 2) : ℚ) :=
      (E_BFT_at_exact_ceil (K_BFT_dagger_1e5 ^ 2)).2.2
    have hle : incompDeg P v ≤ L_BFT_dagger_1e5 :=
      ak25b_quantitative_range_bridge P K_BFT_dagger_1e5 (E_BFT_at (K_BFT_dagger_1e5 ^ 2))
        (by norm_num) (by norm_num) hE hw (by linarith) hAK v
    rcases L_BFT_dagger_tower_bounds.2 with ⟨_, _, h16, h65⟩
    exact ⟨hle, lt_of_le_of_lt hle (lt_trans h16 h65)⟩

/-- Atomic external order-polytope inequalities of ACPP (`arXiv:2609.30888v2`, §§5.1–5.2 & eq. (6.11):
Lovász–Vempala 2007 Lems. 5.4, 5.5(a), 5.7, Aires–Kahn 2025a Cor. 5.1(a) / Eq. (24) / Thm. 2.9,
Shepp 1982 continuous XYZ correlation inequality, and Haqi–Kahn 2026 Thm. 4.1 ideal inequality)
stated purely on genuine poset objects `(P, Q, I, B, x, y)` for a finite poset `P : FinPoset V`
with abstract continuous-order-polytope pairwise deviation map `dev : V → V → ℝ` and window map
`win : V → ℝ` directly representing ACPP Lemma 5.3's window parameter `a_x = win(x)` (`1 ≤ a_x`,
`∑_{x ∈ B} a_x ≥ |B|² / 2` on every antichain `B`, and `dev(x, y) ≥ a_x / √3` for all `x ≠ y`,
yielding `dev(x, y) ≥ max(a_x, a_y) / √3` via `dev_symm`). Contains ZERO custom canopy thresholds
or cut constants (`K, G₀, τ, c_ell, η, 288, 22, 25, 31/5, 59/10`): every canopy deduction —
Proposition 6.1, Lemmas 6.5–6.7, free-`η` conditional height loss, `2b - 1 ≥ (1 - η) G`, and
adjacent-pair transfer back to `P` — is proved in pure-kernel Lean 4 from these atomic premises. -/
structure ACPPOrderPolytopeHyp {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ) : Prop where
  dev_pos : ∀ x y : V, x ≠ y → 0 < dev x y
  dev_symm : ∀ x y : V, dev x y = dev y x
  log_concave_balance :
    ∀ x y : V, x ≠ y →
      Real.exp (-1) - |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| / dev x y ≤
        (pairBalance P x y : ℝ)
  log_concave_tail :
    ∀ x y : V, avgRank0 P x < avgRank0 P y →
      (pairProb P y x : ℝ) ≤
        Real.exp (1 - ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / dev x y)
  win_ge_one : ∀ x : V, 1 ≤ win x
  dev_ge_win_div_sqrt3 : ∀ x y : V, x ≠ y → win x / Real.sqrt 3 ≤ dev x y
  window_antichain_sum :
    ∀ B : Finset V, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y) →
      (B.card : ℝ) ^ 2 / 2 ≤ ∑ x ∈ B, win x
  shepp_correlation :
    ∀ x y z : V, dev x z ^ 2 ≤ dev x y ^ 2 + dev y z ^ 2
  cond_height_cauchy_schwarz :
    ∀ (Q : FinPoset V), (∀ x y : V, P.lt x y → Q.lt x y) → 0 < extCount Q →
      ∀ s t : V,
        |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
          ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))| ≤
          dev s t *
            Real.sqrt ((1 - (extCount Q : ℝ) / (extCount P : ℝ)) /
              ((extCount Q : ℝ) / (extCount P : ℝ)))
  haqi_kahn_ideal :
    ∀ (Q : FinPoset V), (∀ x y : V, P.lt x y → Q.lt x y) →
      ∀ I : Finset V, I.Nonempty → (Finset.univ \ I).Nonempty →
        (∀ x y : V, y ∈ I → Q.lt x y → x ∈ I) →
        ∃ s ∈ I, ∃ t ∈ Finset.univ \ I,
          (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ) ≤
            ((I.filter (fun x => ∀ y ∈ I, ¬ Q.lt x y)).card : ℝ) +
            (((Finset.univ \ I).filter (fun y => ∀ x ∈ Finset.univ \ I, ¬ Q.lt x y)).card : ℝ) - 1

private theorem avgRank0_lt_of_lt {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y : V} (hxy : P.lt x y) :
    avgRank0 P x < avgRank0 P y := by
  unfold avgRank0
  have hext_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hne : (linearExtensions P).Nonempty := Finset.card_pos.mp (extCount_pos P)
  have hsum : ∑ σ ∈ linearExtensions P, ((σ x).val : ℚ) <
      ∑ σ ∈ linearExtensions P, ((σ y).val : ℚ) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro σ hσ
    exact Nat.cast_lt.mpr (Fin.lt_def.mp ((mem_linearExtensions.mp hσ) x y hxy))
  exact div_lt_div_of_pos_right hsum hext_pos

private theorem avgRank0_le_of_le {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y : V} (hxy : P.le x y) :
    avgRank0 P x ≤ avgRank0 P y := by
  rcases P.le_iff_eq_or_lt.mp hxy with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (avgRank0_lt_of_lt P hlt)

private theorem pairBalance_le_posetBalance_of_ne {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    pairBalance P x y ≤ posetBalance P := by
  rcases P.lt_or_gt_or_incomp_of_ne hne with hlt | hgt | hinc
  · have hzero : pairBefore P y x = 0 := pairBefore_eq_zero_of_gt P hlt
    have hprob0 : pairProb P y x = 0 := by unfold pairProb; rw [hzero]; simp
    have hprob_nn : 0 ≤ pairProb P x y := by unfold pairProb; positivity
    have hbal0 : pairBalance P x y = 0 := by
      unfold pairBalance; rw [hprob0, min_eq_right hprob_nn]
    rw [hbal0]
    exact posetBalance_nonneg P
  · have hzero : pairBefore P x y = 0 := pairBefore_eq_zero_of_gt P hgt
    have hprob0 : pairProb P x y = 0 := by unfold pairProb; rw [hzero]; simp
    have hprob_nn : 0 ≤ pairProb P y x := by unfold pairProb; positivity
    have hbal0 : pairBalance P x y = 0 := by
      unfold pairBalance; rw [hprob0, min_eq_left hprob_nn]
    rw [hbal0]
    exact posetBalance_nonneg P
  · exact le_posetBalance_of_incomp P hinc

private theorem exists_sorted_finset_by_rat {V : Type u} [DecidableEq V]
    (f : V → ℚ) : ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∃ x : Fin k → V,
        Function.Injective x ∧
        (∀ i : Fin k, x i ∈ S) ∧
        (∀ v ∈ S, ∃ i : Fin k, x i = v) ∧
        (∀ i j : Fin k, i ≤ j → f (x i) ≤ f (x j)) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro v hv
    rw [hemp] at hv
    exact False.elim (Finset.notMem_empty v hv)
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀S, ha₀_min⟩ := Finset.exists_min_image S f hne
    have hcard' : (S.erase a₀).card = m := by rw [Finset.card_erase_of_mem ha₀S]; omega
    obtain ⟨x', hx'_inj, hx'_mem, hx'_surj, hx'_mono⟩ := ih (S.erase a₀) hcard'
    refine ⟨Fin.cons a₀ x', ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro _; rfl
        · intro j' heq
          have hmem : x' j' ∈ S.erase a₀ := hx'_mem j'
          exact False.elim ((Finset.mem_erase.mp hmem).1 heq.symm)
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro heq
          have hmem : x' i' ∈ S.erase a₀ := hx'_mem i'
          exact False.elim ((Finset.mem_erase.mp hmem).1 heq)
        · intro j' heq
          exact congrArg Fin.succ (hx'_inj heq)
    · intro i
      refine Fin.cases ha₀S (fun j => Finset.mem_of_mem_erase (hx'_mem j)) i
    · intro v hvS
      by_cases hveq : v = a₀
      · exact ⟨0, hveq.symm⟩
      · obtain ⟨j, hj⟩ := hx'_surj v (Finset.mem_erase.mpr ⟨hveq, hvS⟩)
        exact ⟨j.succ, hj⟩
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro _; exact le_rfl
        · intro j' _; exact ha₀_min (x' j') (Finset.mem_of_mem_erase (hx'_mem j'))
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro hij; exact False.elim (Nat.not_succ_le_zero i'.val (Fin.le_def.mp hij))
        · intro j' hij
          exact hx'_mono i' j' (Fin.le_def.mpr
            (by have := Fin.le_def.mp hij; simp only [Fin.val_succ] at this; omega))

private theorem card_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∪ t).card ≤ s.card + t.card := by
  have hu : s ∪ (t \ s) = s ∪ t := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hd : Disjoint s (t \ s) := Finset.disjoint_sdiff
  rw [← hu, Finset.card_union_of_disjoint hd]
  exact Nat.add_le_add_left (Finset.card_le_card fun x hx => (Finset.mem_sdiff.mp hx).1) _

private theorem card_biUnion_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := by
  suffices ∀ (k : ℕ) (t : Finset α), t.card = k → (t.biUnion f).card ≤ ∑ a ∈ t, (f a).card from
    this s.card s rfl
  intro k
  induction k with
  | zero =>
    intro t ht
    rw [Finset.card_eq_zero.mp ht]
    simp
  | succ m ih =>
    intro t ht
    have hne : t.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨a, ha⟩
    have hcard : (t.erase a).card = m := by rw [Finset.card_erase_of_mem ha]; omega
    have hins : insert a (t.erase a) = t := Finset.insert_erase ha
    have hbu : t.biUnion f = f a ∪ (t.erase a).biUnion f := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨b, hb, hx⟩
        by_cases hba : b = a
        · left; exact hba ▸ hx
        · right; exact ⟨b, ⟨hba, hb⟩, hx⟩
      · rintro (hx | ⟨b, ⟨_, hb⟩, hx⟩)
        · exact ⟨a, ha, hx⟩
        · exact ⟨b, hb, hx⟩
    have hsum : ∑ b ∈ t, (f b).card = (f a).card + ∑ b ∈ t.erase a, (f b).card := by
      conv_lhs => rw [← hins]
      rw [Finset.sum_insert (Finset.notMem_erase a t)]
    rw [hbu, hsum]
    exact le_trans (card_union_le_add (f a) ((t.erase a).biUnion f))
      (Nat.add_le_add_left (ih _ hcard) _)

private theorem card_le_of_sep_in_interval {V : Type u} [DecidableEq V]
    (f : V → ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ (k : ℕ) (T : Finset V) (a G : ℝ),
      T.card = k → 0 < G →
      (∀ z ∈ T, a ≤ f z ∧ f z < a + G) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → d ≤ |f x - f y|) →
      ((k - 1 : ℕ) : ℝ) * d < G := by
  intro k
  induction k with
  | zero =>
    intro T a G _ hG _ _
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul]
    exact hG
  | succ m ih =>
    intro T a G hcard hG hrange hsep
    by_cases hm : m = 0
    · subst hm
      rw [show (0 + 1 - 1 : ℕ) = 0 by rfl]
      simp only [Nat.cast_zero, zero_mul]
      exact hG
    · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀T, hx₀_min⟩ := Finset.exists_min_image T f hTne
      let T' := T.erase x₀
      have hcard' : T'.card = m := by
        dsimp only [T']; rw [Finset.card_erase_of_mem hx₀T]; omega
      have hT'ne : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hfx₀_ge : a ≤ f x₀ := (hrange x₀ hx₀T).1
      have hT'_ge : ∀ y ∈ T', f x₀ + d ≤ f y := by
        intro y hy
        have hne : y ≠ x₀ := (Finset.mem_erase.mp hy).1
        have hyT : y ∈ T := Finset.mem_of_mem_erase hy
        have hmin : f x₀ ≤ f y := hx₀_min y hyT
        have hsep' := hsep y hyT x₀ hx₀T hne
        rw [abs_of_nonneg (by linarith)] at hsep'
        linarith
      rcases hT'ne with ⟨y₀, hy₀⟩
      have hG'_pos : 0 < (a + G) - (f x₀ + d) := by
        have h1 := hT'_ge y₀ hy₀
        have h2 := (hrange y₀ (Finset.mem_of_mem_erase hy₀)).2
        linarith
      have hih := ih T' (f x₀ + d) ((a + G) - (f x₀ + d)) hcard' hG'_pos
        (fun y hy => ⟨hT'_ge y hy, by
          have h2 := (hrange y (Finset.mem_of_mem_erase hy)).2
          linarith⟩)
        (fun x hx y hy hne =>
          hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne)
      have hm_cast : ((m : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have : m = (m - 1) + 1 := by omega
        calc (m : ℝ) = (((m - 1) + 1 : ℕ) : ℝ) := by rw [← this]
          _ = ((m - 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, hm_cast]
      linarith

private theorem exp_neg_sqrt_succ_le_diff {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    Real.exp (-τ * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
      (2 * Real.sqrt (k : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (k : ℝ)) -
      (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) / τ + 2 / τ ^ 2) *
        Real.exp (-τ * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  let a : ℝ := τ * Real.sqrt (k : ℝ)
  let b : ℝ := τ * Real.sqrt ((k + 1 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := mul_nonneg (le_of_lt hτ) (Real.sqrt_nonneg _)
  have hab : a ≤ b := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by push_cast; linarith)) (le_of_lt hτ)
  let d : ℝ := b - a
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hab
  have hsq_diff : b ^ 2 - a ^ 2 = τ ^ 2 := by
    dsimp only [a, b]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast; ring
  have hexp_d : 1 + d + d ^ 2 / 2 ≤ Real.exp d := by
    have hb := Real.sum_le_exp_of_nonneg hd_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hpoly : τ ^ 2 ≤ 2 * (a + 1) * Real.exp d - 2 * (b + 1) := by
    have hmul : 2 * (a + 1) * (1 + d + d ^ 2 / 2) ≤ 2 * (a + 1) * Real.exp d :=
      mul_le_mul_of_nonneg_left hexp_d (by linarith)
    have hba : b = a + d := by dsimp only [d]; ring
    have hident : 2 * (a + 1) * (1 + d + d ^ 2 / 2) - 2 * (b + 1) = τ ^ 2 + a * d ^ 2 := by
      rw [← hsq_diff, hba]; ring
    have had2 : 0 ≤ a * d ^ 2 := mul_nonneg ha_nn (sq_nonneg d)
    linarith
  have heb_pos : 0 < Real.exp b := Real.exp_pos b
  have htau2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hdiv : τ ^ 2 / (τ ^ 2 * Real.exp b) ≤
      (2 * (a + 1) * Real.exp d - 2 * (b + 1)) / (τ ^ 2 * Real.exp b) :=
    div_le_div_of_nonneg_right hpoly (le_of_lt (mul_pos htau2_pos heb_pos))
  have hlhs : τ ^ 2 / (τ ^ 2 * Real.exp b) = Real.exp (-b) := by
    rw [Real.exp_neg]
    have h1 : τ ^ 2 ≠ 0 := ne_of_gt htau2_pos
    have h2 : Real.exp b ≠ 0 := ne_of_gt heb_pos
    field_simp
  have hrhs : (2 * (a + 1) * Real.exp d - 2 * (b + 1)) / (τ ^ 2 * Real.exp b) =
      (2 * Real.sqrt (k : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-a) -
      (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-b) := by
    have hed : Real.exp d / Real.exp b = Real.exp (-a) := by
      rw [← Real.exp_sub]
      congr 1; dsimp only [d]; ring
    have heb_inv : 1 / Real.exp b = Real.exp (-b) := by
      rw [Real.exp_neg, one_div]
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have heb_ne : Real.exp b ≠ 0 := ne_of_gt heb_pos
    rw [sub_div]
    have ht1 : 2 * (a + 1) * Real.exp d / (τ ^ 2 * Real.exp b) =
        (2 * Real.sqrt (k : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-a) := by
      rw [← hed]
      dsimp only [a]
      field_simp
    have ht2 : 2 * (b + 1) / (τ ^ 2 * Real.exp b) =
        (2 * Real.sqrt ((k + 1 : ℕ) : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-b) := by
      rw [← heb_inv]
      dsimp only [b]
      field_simp
    rw [ht1, ht2]
  have hneg_a : -τ * Real.sqrt (k : ℝ) = -a := by dsimp only [a]; ring
  have hneg_b : -τ * Real.sqrt ((k + 1 : ℕ) : ℝ) = -b := by dsimp only [b]; ring
  rw [hneg_a, hneg_b]
  linarith

private theorem sum_exp_neg_tau_sqrt_le {τ : ℝ} (hτ : 0 < τ) (j₀ M : ℕ) (hM : j₀ ≤ M) :
    ∑ j ∈ Finset.Icc j₀ M, Real.exp (-τ * Real.sqrt (j : ℝ)) ≤
      (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) := by
  let Φ : ℕ → ℝ := fun k =>
    (2 * Real.sqrt (k : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (k : ℝ))
  have hΦ_nn : ∀ k : ℕ, 0 ≤ Φ k := fun k => by dsimp only [Φ]; positivity
  have hstep : ∀ k : ℕ, Real.exp (-τ * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ Φ k - Φ (k + 1) :=
    fun k => exp_neg_sqrt_succ_le_diff hτ k
  have haux : ∀ d : ℕ,
      ∑ j ∈ Finset.Icc j₀ (j₀ + d), Real.exp (-τ * Real.sqrt (j : ℝ)) ≤
        Real.exp (-τ * Real.sqrt (j₀ : ℝ)) + Φ j₀ - Φ (j₀ + d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have hsing : Finset.Icc j₀ j₀ = {j₀} := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton]
      linarith
    | succ d ih =>
      have hins : Finset.Icc j₀ (j₀ + (d + 1)) = insert (j₀ + (d + 1)) (Finset.Icc j₀ (j₀ + d)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : j₀ + (d + 1) ∉ Finset.Icc j₀ (j₀ + d) := by
        simp only [Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert hnot]
      have h1 := hstep (j₀ + d)
      have heq : j₀ + d + 1 = j₀ + (d + 1) := by omega
      rw [heq] at h1
      linarith
  have hd : j₀ + (M - j₀) = M := by omega
  have hmain := haux (M - j₀)
  rw [hd] at hmain
  have hM_nn := hΦ_nn M
  have hrhs : Real.exp (-τ * Real.sqrt (j₀ : ℝ)) + Φ j₀ =
      (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) := by
    dsimp only [Φ]; ring
  linarith

private theorem canopy_side_sum_le {V : Type u} [DecidableEq V]
    (S : Finset V) (f g : V → ℝ) {G τ : ℝ} {j₀ : ℕ}
    (hG : 0 < G) (hτ : 0 < τ)
    (hf_lo : ∀ z ∈ S, (j₀ : ℝ) * G ≤ f z)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → τ / Real.sqrt 3 ≤ |f x - f y|)
    (hg : ∀ z ∈ S, g z ≤ Real.exp 1 * Real.exp (-τ * Real.sqrt (f z / G))) :
    ∑ z ∈ S, g z ≤
      Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
        (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) *
        Real.exp (-τ * Real.sqrt (j₀ : ℝ)) := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨zmax, _, hzmax⟩ := Finset.exists_max_image S (fun z => f z / G) hSne
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (f zmax / G)
    let M : ℕ := max j₀ M₀
    have hM_ge : j₀ ≤ M := le_max_left j₀ M₀
    have hfz_lt : ∀ z ∈ S, f z / G < (M : ℝ) + 1 := by
      intro z hz
      have h1 : f z / G ≤ f zmax / G := hzmax z hz
      have h2 : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right j₀ M₀)
      linarith
    let bucket : V → ℕ := fun z => Nat.find (exists_nat_gt (f z / G)) - 1
    have hbucket_spec : ∀ z ∈ S,
        j₀ ≤ bucket z ∧ bucket z ≤ M ∧
        (bucket z : ℝ) * G ≤ f z ∧ f z < ((bucket z : ℝ) + 1) * G := by
      intro z hz
      have hfz_lo : (j₀ : ℝ) ≤ f z / G := (le_div_iff₀ hG).mpr (hf_lo z hz)
      have hfz_nn : 0 ≤ f z / G := le_trans (Nat.cast_nonneg j₀) hfz_lo
      let N := Nat.find (exists_nat_gt (f z / G))
      have hN_gt : f z / G < (N : ℝ) := Nat.find_spec (exists_nat_gt (f z / G))
      have hN_pos : 1 ≤ N := by
        by_contra h0
        have hNz : N = 0 := by omega
        rw [hNz, Nat.cast_zero] at hN_gt
        linarith
      have hbk_eq : bucket z = N - 1 := rfl
      have hN_cast : (N : ℝ) = (bucket z : ℝ) + 1 := by
        have : N = bucket z + 1 := by omega
        calc (N : ℝ) = ((bucket z + 1 : ℕ) : ℝ) := by rw [← this]
          _ = (bucket z : ℝ) + 1 := by push_cast; rfl
      have hbk_le : (bucket z : ℝ) ≤ f z / G :=
        le_of_not_gt (Nat.find_min (exists_nat_gt (f z / G)) (by omega : bucket z < N))
      have hbk_lt : f z / G < (bucket z : ℝ) + 1 := by linarith
      have hj₀_le : j₀ ≤ bucket z := by
        have hlt_r : (j₀ : ℝ) < ((bucket z + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt_n : j₀ < bucket z + 1 := Nat.cast_lt.mp hlt_r
        omega
      have hbk_le_M : bucket z ≤ M := by
        have hlt_r : (bucket z : ℝ) < ((M + 1 : ℕ) : ℝ) := by
          push_cast; linarith [hfz_lt z hz]
        have hlt_n : bucket z < M + 1 := Nat.cast_lt.mp hlt_r
        omega
      refine ⟨hj₀_le, hbk_le_M, ?_, ?_⟩
      · exact (le_div_iff₀ hG).mp hbk_le
      · exact (div_lt_iff₀ hG).mp hbk_lt
    let Bkt : ℕ → Finset V := fun j => S.filter (fun z => bucket z = j)
    have hS_eq : S = (Finset.Icc j₀ M).biUnion Bkt := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Bkt, Finset.mem_filter]
      constructor
      · intro hz
        rcases hbucket_spec z hz with ⟨h1, h2, _, _⟩
        exact ⟨bucket z, ⟨h1, h2⟩, hz, rfl⟩
      · rintro ⟨_, _, hz, _⟩
        exact hz
    have hdisj : Set.PairwiseDisjoint (Finset.Icc j₀ M : Set ℕ) Bkt := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (by omega)
    have hsum_split : ∑ z ∈ S, g z = ∑ j ∈ Finset.Icc j₀ M, ∑ z ∈ Bkt j, g z := by
      conv_lhs => rw [hS_eq]
      exact Finset.sum_biUnion hdisj
    have hs3_pos : 0 < Real.sqrt 3 := by
      have hlo := sqrt3_rat_bracket.1
      unfold sqrt3Lo at hlo; push_cast at hlo; linarith
    have hd_pos : 0 < τ / Real.sqrt 3 := div_pos hτ hs3_pos
    have hBkt_le : ∀ j ∈ Finset.Icc j₀ M,
        ∑ z ∈ Bkt j, g z ≤
          Real.exp 1 * (1 + Real.sqrt 3 * G / τ) * Real.exp (-τ * Real.sqrt (j : ℝ)) := by
      intro j _
      have hcard_le : ((Bkt j).card : ℝ) ≤ 1 + Real.sqrt 3 * G / τ := by
        by_cases h0 : (Bkt j).card = 0
        · rw [h0, Nat.cast_zero]; positivity
        · have hsep_j := card_le_of_sep_in_interval f hd_pos (Bkt j).card (Bkt j)
            ((j : ℝ) * G) G rfl hG
            (fun z hz => by
              have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
              have hbz : bucket z = j := (Finset.mem_filter.mp hz).2
              rcases hbucket_spec z hzS with ⟨_, _, hlo, hhi⟩
              rw [hbz] at hlo hhi
              exact ⟨hlo, by linarith⟩)
            (fun x hx y hy hne =>
              hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
          have hsub_cast : (((Bkt j).card - 1 : ℕ) : ℝ) = ((Bkt j).card : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ (Bkt j).card), Nat.cast_one]
          rw [hsub_cast] at hsep_j
          have hmul : (((Bkt j).card : ℝ) - 1) * τ < Real.sqrt 3 * G := by
            have h1 := mul_lt_mul_of_pos_right hsep_j hs3_pos
            have hl : (((Bkt j).card : ℝ) - 1) * (τ / Real.sqrt 3) * Real.sqrt 3 =
                (((Bkt j).card : ℝ) - 1) * τ := by
              have hne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
              field_simp
            have hr : G * Real.sqrt 3 = Real.sqrt 3 * G := mul_comm G (Real.sqrt 3)
            linarith
          have hdiv : ((Bkt j).card : ℝ) - 1 < Real.sqrt 3 * G / τ := by
            rw [lt_div_iff₀ hτ]; exact hmul
          linarith
      have hterm_le : ∀ z ∈ Bkt j, g z ≤ Real.exp 1 * Real.exp (-τ * Real.sqrt (j : ℝ)) := by
        intro z hz
        have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
        have hbz : bucket z = j := (Finset.mem_filter.mp hz).2
        rcases hbucket_spec z hzS with ⟨_, _, hlo, _⟩
        rw [hbz] at hlo
        have hdiv : (j : ℝ) ≤ f z / G := (le_div_iff₀ hG).mpr hlo
        have hsq : Real.sqrt (j : ℝ) ≤ Real.sqrt (f z / G) := Real.sqrt_le_sqrt hdiv
        have hexp : Real.exp (-τ * Real.sqrt (f z / G)) ≤ Real.exp (-τ * Real.sqrt (j : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (by linarith : -τ ≤ 0))
        exact le_trans (hg z hzS) (mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos 1)))
      calc ∑ z ∈ Bkt j, g z
          ≤ ∑ _ ∈ Bkt j, (Real.exp 1 * Real.exp (-τ * Real.sqrt (j : ℝ))) :=
            Finset.sum_le_sum hterm_le
        _ = ((Bkt j).card : ℝ) * (Real.exp 1 * Real.exp (-τ * Real.sqrt (j : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 + Real.sqrt 3 * G / τ) * (Real.exp 1 * Real.exp (-τ * Real.sqrt (j : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = Real.exp 1 * (1 + Real.sqrt 3 * G / τ) * Real.exp (-τ * Real.sqrt (j : ℝ)) := by ring
    rw [hsum_split]
    calc ∑ j ∈ Finset.Icc j₀ M, ∑ z ∈ Bkt j, g z
        ≤ ∑ j ∈ Finset.Icc j₀ M,
            (Real.exp 1 * (1 + Real.sqrt 3 * G / τ) * Real.exp (-τ * Real.sqrt (j : ℝ))) :=
          Finset.sum_le_sum hBkt_le
      _ = Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
            ∑ j ∈ Finset.Icc j₀ M, Real.exp (-τ * Real.sqrt (j : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
            ((1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_tau_sqrt_le hτ j₀ M hM_ge) (by positivity)
      _ = Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
            (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) := by
          ring
  · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    rw [hemp, Finset.sum_empty]
    positivity

private def canopyCutLt {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (u v : V) (ℓ : ℝ) (x y : V) : Prop :=
  P.lt x y ∨
  ((avgRank0 P x : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ ∧ P.le u y) ∨
  (P.le x v ∧ (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P y : ℝ)) ∨
  ((avgRank0 P x : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ ∧ P.le u v ∧
    (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P y : ℝ))

private theorem avgRank0_lt_of_canopyCutLt {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {u v : V} {ℓ : ℝ}
    (huv : (avgRank0 P u : ℝ) < (avgRank0 P v : ℝ)) (hℓ : 0 < ℓ)
    {x y : V} (h : canopyCutLt P u v ℓ x y) :
    (avgRank0 P x : ℝ) < (avgRank0 P y : ℝ) := by
  rcases h with h1 | ⟨hlo, huy⟩ | ⟨hxv, hhi⟩ | ⟨hlo, _, hhi⟩
  · exact Rat.cast_strictMono (avgRank0_lt_of_lt P h1)
  · have huy' : (avgRank0 P u : ℝ) ≤ (avgRank0 P y : ℝ) := Rat.cast_mono (avgRank0_le_of_le P huy)
    linarith
  · have hxv' : (avgRank0 P x : ℝ) ≤ (avgRank0 P v : ℝ) := Rat.cast_mono (avgRank0_le_of_le P hxv)
    linarith
  · linarith

private theorem canopyCutLt_irrefl {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {u v : V} {ℓ : ℝ}
    (huv : (avgRank0 P u : ℝ) < (avgRank0 P v : ℝ)) (hℓ : 0 < ℓ) (x : V) :
    ¬ canopyCutLt P u v ℓ x x :=
  fun h => lt_irrefl _ (avgRank0_lt_of_canopyCutLt P huv hℓ h)

private theorem canopyCutLt_trans {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {u v : V} {ℓ : ℝ}
    (huv : (avgRank0 P u : ℝ) < (avgRank0 P v : ℝ)) (hℓ : 0 < ℓ)
    {x y z : V} (hxy : canopyCutLt P u v ℓ x y) (hyz : canopyCutLt P u v ℓ y z) :
    canopyCutLt P u v ℓ x z := by
  have hnot_lo_le : ∀ w : V, (avgRank0 P w : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → P.le u w → False := by
    intro w hlo huw
    have : (avgRank0 P u : ℝ) ≤ (avgRank0 P w : ℝ) := Rat.cast_mono (avgRank0_le_of_le P huw)
    linarith
  have hnot_hi_le : ∀ w : V, (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P w : ℝ) → P.le w v → False := by
    intro w hhi hwv
    have : (avgRank0 P w : ℝ) ≤ (avgRank0 P v : ℝ) := Rat.cast_mono (avgRank0_le_of_le P hwv)
    linarith
  have hnot_hi_lo : ∀ w : V,
      (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P w : ℝ) →
      (avgRank0 P w : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → False := by
    intro w hhi hlo; linarith
  rcases hxy with hxy1 | ⟨hlo_x, huy⟩ | ⟨hxv, hhi_y⟩ | ⟨hlo_x, huv_le, hhi_y⟩
  · have hxy_r : (avgRank0 P x : ℝ) < (avgRank0 P y : ℝ) :=
      Rat.cast_strictMono (avgRank0_lt_of_lt P hxy1)
    rcases hyz with hyz1 | ⟨hlo_y, huz⟩ | ⟨hyv, hhi_z⟩ | ⟨hlo_y, huv_le, hhi_z⟩
    · exact Or.inl (P.lt_trans hxy1 hyz1)
    · exact Or.inr (Or.inl ⟨by linarith, huz⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨P.le_trans (P.le_of_lt hxy1) hyv, hhi_z⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith, huv_le, hhi_z⟩))
  · rcases hyz with hyz1 | ⟨hlo_y, _⟩ | ⟨hyv, hhi_z⟩ | ⟨hlo_y, _, _⟩
    · exact Or.inr (Or.inl ⟨hlo_x, P.le_trans huy (P.le_of_lt hyz1)⟩)
    · exact False.elim (hnot_lo_le y hlo_y huy)
    · exact Or.inr (Or.inr (Or.inr ⟨hlo_x, P.le_trans huy hyv, hhi_z⟩))
    · exact False.elim (hnot_lo_le y hlo_y huy)
  · rcases hyz with hyz1 | ⟨hlo_y, _⟩ | ⟨hyv, _⟩ | ⟨hlo_y, _, _⟩
    · have hyz_r : (avgRank0 P y : ℝ) < (avgRank0 P z : ℝ) :=
        Rat.cast_strictMono (avgRank0_lt_of_lt P hyz1)
      exact Or.inr (Or.inr (Or.inl ⟨hxv, by linarith⟩))
    · exact False.elim (hnot_hi_lo y hhi_y hlo_y)
    · exact False.elim (hnot_hi_le y hhi_y hyv)
    · exact False.elim (hnot_hi_lo y hhi_y hlo_y)
  · rcases hyz with hyz1 | ⟨hlo_y, _⟩ | ⟨hyv, _⟩ | ⟨hlo_y, _, _⟩
    · have hyz_r : (avgRank0 P y : ℝ) < (avgRank0 P z : ℝ) :=
        Rat.cast_strictMono (avgRank0_lt_of_lt P hyz1)
      exact Or.inr (Or.inr (Or.inr ⟨hlo_x, huv_le, by linarith⟩))
    · exact False.elim (hnot_hi_lo y hhi_y hlo_y)
    · exact False.elim (hnot_hi_le y hhi_y hyv)
    · exact False.elim (hnot_hi_lo y hhi_y hlo_y)

private noncomputable def canopyCutPoset {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {u v : V} {ℓ : ℝ}
    (huv : (avgRank0 P u : ℝ) < (avgRank0 P v : ℝ)) (hℓ : 0 < ℓ) : FinPoset V :=
  FinPoset.ofStrictRel (canopyCutLt P u v ℓ) (Classical.decRel _)
    (canopyCutLt_irrefl P huv hℓ) (canopyCutLt_trans P huv hℓ)

private theorem mem_linearExtensions_canopyCutPoset {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {u v : V} {ℓ : ℝ}
    (huv : (avgRank0 P u : ℝ) < (avgRank0 P v : ℝ)) (hℓ : 0 < ℓ)
    (σ : V ≃ Fin (Fintype.card V)) :
    σ ∈ linearExtensions (canopyCutPoset P huv hℓ) ↔
      σ ∈ linearExtensions P ∧
      (∀ z : V, (avgRank0 P z : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → σ z < σ u) ∧
      (∀ z : V, (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P z : ℝ) → σ v < σ z) := by
  simp only [mem_linearExtensions, IsLinearExtension, canopyCutPoset, FinPoset.ofStrictRel_lt]
  constructor
  · intro hσ
    refine ⟨fun x y hxy => hσ x y (Or.inl hxy),
      fun z hlo => hσ z u (Or.inr (Or.inl ⟨hlo, P.le_refl u⟩)),
      fun z hhi => hσ v z (Or.inr (Or.inr (Or.inl ⟨P.le_refl v, hhi⟩)))⟩
  · rintro ⟨hσP, hlo_lt, hhi_lt⟩ x y hxy
    rcases hxy with h1 | ⟨hlo, huy⟩ | ⟨hxv, hhi⟩ | ⟨hlo, huv_le, hhi⟩
    · exact hσP x y h1
    · exact lt_of_lt_of_le (hlo_lt x hlo) (IsLinearExtension.mono_le hσP huy)
    · exact lt_of_le_of_lt (IsLinearExtension.mono_le hσP hxv) (hhi_lt y hhi)
    · exact lt_trans (lt_of_lt_of_le (hlo_lt x hlo) (IsLinearExtension.mono_le hσP huv_le))
        (hhi_lt y hhi)

private theorem acpp_lemma65_dev_and_sep {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hOP : ACPPOrderPolytopeHyp P dev win) {τ : ℝ} (hτ : 0 < τ)
    (hbal : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ)
    {x y : V} (hne : x ≠ y) :
    dev x y ≤ |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| / τ ∧
    τ / Real.sqrt 3 ≤ |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| := by
  have hdev_pos : 0 < dev x y := hOP.dev_pos x y hne
  have hpb_le : (pairBalance P x y : ℝ) ≤ (posetBalance P : ℝ) :=
    Rat.cast_mono (pairBalance_le_posetBalance_of_ne P hne)
  have hlc := hOP.log_concave_balance x y hne
  have hratio : τ ≤ |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| / dev x y := by linarith
  have hmul : τ * dev x y ≤ |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| :=
    (le_div_iff₀ hdev_pos).mp hratio
  have hdev_ub : dev x y ≤ |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| / τ := by
    rw [le_div_iff₀ hτ, mul_comm]; exact hmul
  have hs3_pos : 0 < Real.sqrt 3 := by
    have hlo := sqrt3_rat_bracket.1
    unfold sqrt3Lo at hlo; push_cast at hlo; linarith
  have hwin1 : 1 ≤ win x := hOP.win_ge_one x
  have hdev_lb : 1 / Real.sqrt 3 ≤ dev x y :=
    le_trans (div_le_div_of_nonneg_right hwin1 (le_of_lt hs3_pos))
      (hOP.dev_ge_win_div_sqrt3 x y hne)
  have hsep : τ / Real.sqrt 3 ≤ |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| := by
    have h1 : τ * (1 / Real.sqrt 3) ≤ τ * dev x y :=
      mul_le_mul_of_nonneg_left hdev_lb (le_of_lt hτ)
    have h2 : τ * (1 / Real.sqrt 3) = τ / Real.sqrt 3 := by ring
    linarith
  exact ⟨hdev_ub, hsep⟩

private theorem acpp_lemma66_dev_sq_le {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hOP : ACPPOrderPolytopeHyp P dev win)
    (v_ord : Fin (Fintype.card V) ≃ V)
    (hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v_ord i) ≤ avgRank0 P (v_ord j))
    {G τ : ℝ} (hτ : 0 < τ)
    (hbal : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ)
    (hG_max : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      (avgRank0 P (v_ord ⟨i + 1, hi⟩) : ℝ) -
        (avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ) ≤ G)
    {x y : V} (hne : x ≠ y) :
    dev x y ^ 2 ≤ G * |(avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)| / τ ^ 2 := by
  have hchain : ∀ (d : ℕ) (i : ℕ) (hd : 1 ≤ d) (hid : i + d < Fintype.card V),
      dev (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hid⟩) (v_ord ⟨i + d, hid⟩) ^ 2 ≤
        G * ((avgRank0 P (v_ord ⟨i + d, hid⟩) : ℝ) -
          (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hid⟩) : ℝ)) / τ ^ 2 := by
    intro d
    induction d with
    | zero => intro _ hd; omega
    | succ m ih =>
      intro i _ hid
      by_cases hm : m = 0
      · subst hm
        have hne_step : v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩ ≠
            v_ord ⟨i + 1, hid⟩ := fun h => by
          have := v_ord.injective h
          have : i = i + 1 := congrArg Fin.val this
          omega
        have hdiff_nn : 0 ≤ (avgRank0 P (v_ord ⟨i + 1, hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩) : ℝ) := by
          have := Rat.cast_mono (K := ℝ) (hmono ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩
            ⟨i + 1, hid⟩ (by change i ≤ i + 1; omega))
          linarith
        have hdiff_le : (avgRank0 P (v_ord ⟨i + 1, hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩) : ℝ) ≤ G :=
          hG_max i hid
        have hdev_le := (acpp_lemma65_dev_and_sep P dev win hOP hτ hbal hne_step).1
        have habs : |(avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i + 1, hid⟩) : ℝ)| =
            (avgRank0 P (v_ord ⟨i + 1, hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩) : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
        rw [habs] at hdev_le
        have hdev_nn : 0 ≤ dev (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩)
            (v_ord ⟨i + 1, hid⟩) := le_of_lt (hOP.dev_pos _ _ hne_step)
        have hsq := pow_le_pow_left₀ hdev_nn hdev_le 2
        rw [div_pow] at hsq
        have hmul : ((avgRank0 P (v_ord ⟨i + 1, hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩) : ℝ)) ^ 2 ≤
            G * ((avgRank0 P (v_ord ⟨i + 1, hid⟩) : ℝ) -
              (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i 1) hid⟩) : ℝ)) := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hdiff_le hdiff_nn
        exact le_trans hsq (div_le_div_of_nonneg_right hmul (sq_nonneg τ))
      · have hm1 : 1 ≤ m := by omega
        have him : i + m < Fintype.card V := by omega
        have h1 := ih i hm1 him
        have hne_last : v_ord ⟨i + m, him⟩ ≠ v_ord ⟨i + (m + 1), hid⟩ := fun h => by
          have := v_ord.injective h
          have : i + m = i + (m + 1) := congrArg Fin.val this
          omega
        have hstep_idx : (i + m) + 1 < Fintype.card V := by omega
        have hdiff_nn : 0 ≤ (avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ) := by
          have := Rat.cast_mono (K := ℝ) (hmono ⟨i + m, him⟩ ⟨i + (m + 1), hid⟩
            (by change i + m ≤ i + (m + 1); omega))
          linarith
        have hdiff_le : (avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ) ≤ G := by
          have hgm := hG_max (i + m) hstep_idx
          have heq1 : (⟨(i + m) + 1, hstep_idx⟩ : Fin (Fintype.card V)) = ⟨i + (m + 1), hid⟩ :=
            Fin.ext (by dsimp only; omega)
          have heq2 : (⟨i + m, Nat.lt_of_succ_lt hstep_idx⟩ : Fin (Fintype.card V)) = ⟨i + m, him⟩ :=
            Fin.ext rfl
          rw [heq1, heq2] at hgm
          exact hgm
        have hdev_le := (acpp_lemma65_dev_and_sep P dev win hOP hτ hbal hne_last).1
        have habs : |(avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ)| =
            (avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
        rw [habs] at hdev_le
        have h2 : dev (v_ord ⟨i + m, him⟩) (v_ord ⟨i + (m + 1), hid⟩) ^ 2 ≤
            G * ((avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
              (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ)) / τ ^ 2 := by
          have hsq := pow_le_pow_left₀ (le_of_lt (hOP.dev_pos _ _ hne_last)) hdev_le 2
          rw [div_pow] at hsq
          have hmul : ((avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
              (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ)) ^ 2 ≤
              G * ((avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
                (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ)) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hdiff_le hdiff_nn
          exact le_trans hsq (div_le_div_of_nonneg_right hmul (sq_nonneg τ))
        have htri := hOP.shepp_correlation
          (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i (m + 1)) hid⟩)
          (v_ord ⟨i + m, him⟩)
          (v_ord ⟨i + (m + 1), hid⟩)
        have heq_i : (⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i m) him⟩ : Fin (Fintype.card V)) =
            ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i (m + 1)) hid⟩ := Fin.ext rfl
        rw [heq_i] at h1
        have hadd : G * ((avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ) -
            (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i (m + 1)) hid⟩) : ℝ)) / τ ^ 2 +
            G * ((avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
              (avgRank0 P (v_ord ⟨i + m, him⟩) : ℝ)) / τ ^ 2 =
            G * ((avgRank0 P (v_ord ⟨i + (m + 1), hid⟩) : ℝ) -
              (avgRank0 P (v_ord ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i (m + 1)) hid⟩) : ℝ)) / τ ^ 2 := by
          ring
        linarith
  let ix := v_ord.symm x
  let iy := v_ord.symm y
  have hix_ne_iy : ix ≠ iy := fun h => hne (v_ord.symm.injective h)
  rcases lt_or_gt_of_ne (fun h : ix.val = iy.val => hix_ne_iy (Fin.ext h)) with hlt | hgt
  · have hstep := hchain (iy.val - ix.val) ix.val (by omega) (by omega : ix.val + (iy.val - ix.val) < Fintype.card V)
    have hfx : v_ord ⟨ix.val, Nat.lt_of_le_of_lt (Nat.le_add_right ix.val (iy.val - ix.val))
        (by omega : ix.val + (iy.val - ix.val) < Fintype.card V)⟩ = x :=
      (congrArg v_ord (Fin.ext rfl)).trans (v_ord.apply_symm_apply x)
    have hfy : v_ord ⟨ix.val + (iy.val - ix.val),
        (by omega : ix.val + (iy.val - ix.val) < Fintype.card V)⟩ = y :=
      (congrArg v_ord (Fin.ext (by dsimp only; omega))).trans (v_ord.apply_symm_apply y)
    rw [hfx, hfy] at hstep
    have hle : avgRank0 P x ≤ avgRank0 P y := by
      have h1 := hmono ix iy (le_of_lt (Fin.lt_def.mpr hlt))
      rwa [v_ord.apply_symm_apply, v_ord.apply_symm_apply] at h1
    have hdiff_nn : 0 ≤ (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) := by
      have := Rat.cast_mono (K := ℝ) hle; linarith
    rwa [abs_of_nonneg hdiff_nn]
  · have hstep := hchain (ix.val - iy.val) iy.val (by omega) (by omega : iy.val + (ix.val - iy.val) < Fintype.card V)
    have hfy : v_ord ⟨iy.val, Nat.lt_of_le_of_lt (Nat.le_add_right iy.val (ix.val - iy.val))
        (by omega : iy.val + (ix.val - iy.val) < Fintype.card V)⟩ = y :=
      (congrArg v_ord (Fin.ext rfl)).trans (v_ord.apply_symm_apply y)
    have hfx : v_ord ⟨iy.val + (ix.val - iy.val),
        (by omega : iy.val + (ix.val - iy.val) < Fintype.card V)⟩ = x :=
      (congrArg v_ord (Fin.ext (by dsimp only; omega))).trans (v_ord.apply_symm_apply x)
    rw [hfy, hfx, hOP.dev_symm y x] at hstep
    have hle : avgRank0 P y ≤ avgRank0 P x := by
      have h1 := hmono iy ix (le_of_lt (Fin.lt_def.mpr hgt))
      rwa [v_ord.apply_symm_apply, v_ord.apply_symm_apply] at h1
    have hdiff_nn : 0 ≤ (avgRank0 P x : ℝ) - (avgRank0 P y : ℝ) := by
      have := Rat.cast_mono (K := ℝ) hle; linarith
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hstep

/-- **Pure-Kernel ACPP Canopy Cut, Tail Concentration, Conditional Height Loss, and `2b - 1 ≥ (1 - η) G`
(`acpp_canopy_cond_height_loss`)**:
Given atomic order-polytope inequalities `ACPPOrderPolytopeHyp P dev win`, a height-sorted
enumeration `v_ord` with maximal adjacent gap `G > 0` attained at `(u, v) = (v_ord k₀, v_ord (k₀ + 1))`
(`k₀ + 1 < |V|`), real parameters `τ > 0`, `0 < η < 1`, and cut length `ℓ > 0`, a nonnegative integer
`j₀ : ℕ` with `(j₀ : ℝ) * G ≤ ℓ`, low balance `(posetBalance P : ℝ) ≤ e⁻¹ - τ`, and the concentration
certificate `canopyConcentrationAt G τ j₀ < η² τ² / (1 + η² τ²)`, constructs the genuine canopy-cut
extension poset `Q` on `P` and canopy antichain `B` of `P` (with `I = {z : h_P(z) ≤ h_P(u)}`) and
proves in pure-kernel Lean 4:
1. `Q` extends `P` with exact conditioning event `E = linearExtensions Q` and `0 < extCount Q`;
2. `1 - extCount Q / extCount P ≤ canopyConcentrationAt G τ j₀` (ACPP Lemmas 6.5–6.7);
3. Conditional height loss: `∀ s ∈ I, ∀ t ∈ V \ I, (1 - η) G ≤ h_Q(t) - h_Q(s)` (free-`η` ACPP Lemma 6.4);
4. Canopy antichain `B` of `P` with `(1 - η) G ≤ 2 |B| - 1` and `h_P`-span `≤ ℓ` (free-`η` ACPP Prop. 6.3). -/
theorem acpp_canopy_cond_height_loss {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hOP : ACPPOrderPolytopeHyp P dev win)
    (v_ord : Fin (Fintype.card V) ≃ V)
    (hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v_ord i) ≤ avgRank0 P (v_ord j))
    (k₀ : ℕ) (hk₀ : k₀ + 1 < Fintype.card V)
    {G τ η ℓ : ℝ} {j₀ : ℕ}
    (hG_eq : G = (avgRank0 P (v_ord ⟨k₀ + 1, hk₀⟩) : ℝ) -
      (avgRank0 P (v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩) : ℝ))
    (hG_pos : 0 < G)
    (hG_max : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      (avgRank0 P (v_ord ⟨i + 1, hi⟩) : ℝ) -
        (avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ) ≤ G)
    (hτ_pos : 0 < τ) (hη_pos : 0 < η) (hη_lt : η < 1) (hℓ_pos : 0 < ℓ)
    (hbal : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ)
    (hj₀ : (j₀ : ℝ) * G ≤ ℓ)
    (hconc : canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)) :
    let u := v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩
    let v := v_ord ⟨k₀ + 1, hk₀⟩
    let I := Finset.univ.filter (fun z => avgRank0 P z ≤ avgRank0 P u)
    ∃ (Q : FinPoset V) (B : Finset V),
      (∀ x y : V, P.lt x y → Q.lt x y) ∧
      (∀ σ : V ≃ Fin (Fintype.card V),
        σ ∈ linearExtensions Q ↔
          σ ∈ linearExtensions P ∧
          (∀ z : V, (avgRank0 P z : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → σ z < σ u) ∧
          (∀ z : V, (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P z : ℝ) → σ v < σ z)) ∧
      1 - (extCount Q : ℝ) / (extCount P : ℝ) ≤ canopyConcentrationAt G τ j₀ ∧
      0 < extCount Q ∧
      (∀ s ∈ I, ∀ t ∈ Finset.univ \ I,
        (1 - η) * G ≤ (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y) ∧
      (1 - η) * G ≤ 2 * (B.card : ℝ) - 1 ∧
      (∀ x ∈ B, ∀ y ∈ B, (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ ℓ) := by
  dsimp only
  let u := v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩
  let v := v_ord ⟨k₀ + 1, hk₀⟩
  let I := Finset.univ.filter (fun z => avgRank0 P z ≤ avgRank0 P u)
  let J := Finset.univ \ I
  have huv : (avgRank0 P u : ℝ) < (avgRank0 P v : ℝ) := by linarith
  let Q := canopyCutPoset P huv hℓ_pos
  have hQ_ext : ∀ x y : V, P.lt x y → Q.lt x y := fun x y hxy => Or.inl hxy
  have hQ_mem : ∀ σ : V ≃ Fin (Fintype.card V),
      σ ∈ linearExtensions Q ↔
        σ ∈ linearExtensions P ∧
        (∀ z : V, (avgRank0 P z : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → σ z < σ u) ∧
        (∀ z : V, (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P z : ℝ) → σ v < σ z) :=
    mem_linearExtensions_canopyCutPoset P huv hℓ_pos
  have hextP_pos : (0 : ℝ) < (extCount P : ℝ) := Nat.cast_pos.mpr (extCount_pos P)
  -- Step 1: Tail concentration bound `1 - extCount Q / extCount P ≤ canopyConcentrationAt G τ j₀`
  let badLo : V → Finset (V ≃ Fin (Fintype.card V)) :=
    fun z => (linearExtensions P).filter (fun σ => σ u < σ z)
  let badHi : V → Finset (V ≃ Fin (Fintype.card V)) :=
    fun z => (linearExtensions P).filter (fun σ => σ z < σ v)
  have hprob_le : 1 - (extCount Q : ℝ) / (extCount P : ℝ) ≤ canopyConcentrationAt G τ j₀ := by
    classical
    let I_lo := Finset.univ.filter (fun z : V => (avgRank0 P z : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ)
    let J_hi := Finset.univ.filter (fun z : V => (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P z : ℝ))
    have hQ_sub : linearExtensions Q ⊆ linearExtensions P := fun σ hσ => (hQ_mem σ).mp hσ |>.1
    have hcard_sdiff : (linearExtensions P \ linearExtensions Q).card + extCount Q = extCount P :=
      Finset.card_sdiff_add_card_eq_card hQ_sub
    have hbad_sub : linearExtensions P \ linearExtensions Q ⊆
        (I_lo.biUnion badLo) ∪ (J_hi.biUnion badHi) := by
      intro σ hσ
      have hσP : σ ∈ linearExtensions P := (Finset.mem_sdiff.mp hσ).1
      have hσnQ : σ ∉ linearExtensions Q := (Finset.mem_sdiff.mp hσ).2
      rw [hQ_mem] at hσnQ
      have hfail : ¬ ((∀ z : V, (avgRank0 P z : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → σ z < σ u) ∧
          (∀ z : V, (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P z : ℝ) → σ v < σ z)) :=
        fun h => hσnQ ⟨hσP, h.1, h.2⟩
      by_cases h1 : ∀ z : V, (avgRank0 P z : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ → σ z < σ u
      · have h2 : ¬ ∀ z : V, (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P z : ℝ) → σ v < σ z :=
          fun h => hfail ⟨h1, h⟩
        push Not at h2
        rcases h2 with ⟨z, hhi, hle⟩
        have hne : z ≠ v := fun heq => by rw [heq] at hhi; linarith
        have hne_s : σ z ≠ σ v := fun h => hne (σ.injective h)
        have hlt : σ z < σ v := lt_of_le_of_ne hle hne_s
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hhi⟩
        · exact Finset.mem_filter.mpr ⟨hσP, hlt⟩
      · push Not at h1
        rcases h1 with ⟨z, hlo, hle⟩
        have hne : z ≠ u := fun heq => by rw [heq] at hlo; linarith
        have hne_s : σ u ≠ σ z := fun h => hne (σ.injective h).symm
        have hlt : σ u < σ z := lt_of_le_of_ne hle hne_s
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hlo⟩
        · exact Finset.mem_filter.mpr ⟨hσP, hlt⟩
    have hcard_bad : (linearExtensions P \ linearExtensions Q).card ≤
        (∑ z ∈ I_lo, pairBefore P u z) + (∑ z ∈ J_hi, pairBefore P z v) := by
      calc (linearExtensions P \ linearExtensions Q).card
          ≤ ((I_lo.biUnion badLo) ∪ (J_hi.biUnion badHi)).card := Finset.card_le_card hbad_sub
        _ ≤ (I_lo.biUnion badLo).card + (J_hi.biUnion badHi).card := card_union_le_add _ _
        _ ≤ (∑ z ∈ I_lo, (badLo z).card) + (∑ z ∈ J_hi, (badHi z).card) :=
            Nat.add_le_add (card_biUnion_le_sum I_lo badLo) (card_biUnion_le_sum J_hi badHi)
        _ = (∑ z ∈ I_lo, pairBefore P u z) + (∑ z ∈ J_hi, pairBefore P z v) := rfl
    have hprob_union : 1 - (extCount Q : ℝ) / (extCount P : ℝ) ≤
        (∑ z ∈ I_lo, (pairProb P u z : ℝ)) + (∑ z ∈ J_hi, (pairProb P z v : ℝ)) := by
      have hbad_r : ((linearExtensions P \ linearExtensions Q).card : ℝ) ≤
          (∑ z ∈ I_lo, (pairBefore P u z : ℝ)) + (∑ z ∈ J_hi, (pairBefore P z v : ℝ)) := by
        have hcast : ((linearExtensions P \ linearExtensions Q).card : ℝ) ≤
            (((∑ z ∈ I_lo, pairBefore P u z) + (∑ z ∈ J_hi, pairBefore P z v) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcard_bad
        push_cast at hcast
        exact hcast
      have hdiff_eq : ((linearExtensions P \ linearExtensions Q).card : ℝ) / (extCount P : ℝ) =
          1 - (extCount Q : ℝ) / (extCount P : ℝ) := by
        have hs_r : ((linearExtensions P \ linearExtensions Q).card : ℝ) + (extCount Q : ℝ) =
            (extCount P : ℝ) := by exact_mod_cast hcard_sdiff
        have hne : (extCount P : ℝ) ≠ 0 := ne_of_gt hextP_pos
        field_simp; linarith
      have hsum1 : (∑ z ∈ I_lo, (pairBefore P u z : ℝ)) / (extCount P : ℝ) =
          ∑ z ∈ I_lo, (pairProb P u z : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold pairProb; push_cast; rw [div_eq_mul_inv]
      have hsum2 : (∑ z ∈ J_hi, (pairBefore P z v : ℝ)) / (extCount P : ℝ) =
          ∑ z ∈ J_hi, (pairProb P z v : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold pairProb; push_cast; rw [div_eq_mul_inv]
      have hdiv := div_le_div_of_nonneg_right hbad_r (le_of_lt hextP_pos)
      rw [hdiff_eq, add_div, hsum1, hsum2] at hdiv
      exact hdiv
    have htail_helper : ∀ (x y : V), avgRank0 P x < avgRank0 P y →
        (pairProb P y x : ℝ) ≤
          Real.exp 1 * Real.exp (-τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G)) := by
      intro x y hlt
      have hne : x ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hΔ_pos : 0 < (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) := by
        have := Rat.cast_strictMono (K := ℝ) hlt; linarith
      have hdev_pos : 0 < dev x y := hOP.dev_pos x y hne
      have hdev_sq : dev x y ^ 2 ≤ G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / τ ^ 2 := by
        have h66 := acpp_lemma66_dev_sq_le P dev win hOP v_ord hmono hτ_pos hbal hG_max hne
        rwa [abs_of_nonneg (le_of_lt hΔ_pos)] at h66
      have hdev_le : dev x y ≤ Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) / τ := by
        have hsq : dev x y ^ 2 ≤
            (Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) / τ) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; exact hdev_sq
        rw [← Real.sqrt_sq (le_of_lt hdev_pos),
            ← Real.sqrt_sq (by positivity :
              0 ≤ Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) / τ)]
        exact Real.sqrt_le_sqrt hsq
      have hratio_ge : τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) ≤
          ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / dev x y := by
        rw [le_div_iff₀ hdev_pos]
        have hprod_eq : τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) *
            (Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) / τ) =
            (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) := by
          have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
          have hG_ne : G ≠ 0 := ne_of_gt hG_pos
          have hmul_sq : Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) *
              Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) =
              (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            have hsimp : ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G *
                (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) =
                ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) ^ 2 := by
              field_simp
            rw [hsimp, Real.sqrt_sq (le_of_lt hΔ_pos)]
          calc τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) *
                (Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) / τ)
              = (τ / τ) * (Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) *
                  Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)))) := by ring
            _ = 1 * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) := by rw [div_self hτ_ne, hmul_sq]
            _ = (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) := one_mul _
        calc τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) * dev x y
            ≤ τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G) *
                (Real.sqrt (G * ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ))) / τ) :=
              mul_le_mul_of_nonneg_left hdev_le (by positivity)
          _ = (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) := hprod_eq
      have hlt_tail := hOP.log_concave_tail x y hlt
      have hexp_le : Real.exp (1 - ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / dev x y) ≤
          Real.exp 1 * Real.exp (-τ * Real.sqrt (((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / G)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact le_trans hlt_tail hexp_le
    have hsum_lo : ∑ z ∈ I_lo, (pairProb P u z : ℝ) ≤
        Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
          (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) := by
      apply canopy_side_sum_le I_lo (fun z => (avgRank0 P u : ℝ) - (avgRank0 P z : ℝ))
        (fun z => (pairProb P u z : ℝ)) hG_pos hτ_pos
      · intro z hz
        have hlo := (Finset.mem_filter.mp hz).2
        linarith
      · intro x _ y _ hne
        have hsep := (acpp_lemma65_dev_and_sep P dev win hOP hτ_pos hbal hne).2
        have habs : |((avgRank0 P u : ℝ) - (avgRank0 P x : ℝ)) -
            ((avgRank0 P u : ℝ) - (avgRank0 P y : ℝ))| =
            |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| := by
          rw [show ((avgRank0 P u : ℝ) - (avgRank0 P x : ℝ)) -
              ((avgRank0 P u : ℝ) - (avgRank0 P y : ℝ)) =
              -((avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)) by ring, abs_neg]
        rw [habs]; exact hsep
      · intro z hz
        have hlo := (Finset.mem_filter.mp hz).2
        have hlt_r : (avgRank0 P z : ℝ) < (avgRank0 P u : ℝ) := by linarith
        have hlt_q : avgRank0 P z < avgRank0 P u := Rat.cast_lt.mp hlt_r
        exact htail_helper z u hlt_q
    have hsum_hi : ∑ z ∈ J_hi, (pairProb P z v : ℝ) ≤
        Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
          (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) := by
      apply canopy_side_sum_le J_hi (fun z => (avgRank0 P z : ℝ) - (avgRank0 P v : ℝ))
        (fun z => (pairProb P z v : ℝ)) hG_pos hτ_pos
      · intro z hz
        have hhi := (Finset.mem_filter.mp hz).2
        linarith
      · intro x _ y _ hne
        have hsep := (acpp_lemma65_dev_and_sep P dev win hOP hτ_pos hbal hne).2
        have habs : |((avgRank0 P x : ℝ) - (avgRank0 P v : ℝ)) -
            ((avgRank0 P y : ℝ) - (avgRank0 P v : ℝ))| =
            |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| := by
          congr 1; ring
        rw [habs]; exact hsep
      · intro z hz
        have hhi := (Finset.mem_filter.mp hz).2
        have hlt_r : (avgRank0 P v : ℝ) < (avgRank0 P z : ℝ) := by linarith
        have hlt_q : avgRank0 P v < avgRank0 P z := Rat.cast_lt.mp hlt_r
        exact htail_helper v z hlt_q
    have h2eq :
        Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
          (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) +
        Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
          (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) * Real.exp (-τ * Real.sqrt (j₀ : ℝ)) =
        canopyConcentrationAt G τ j₀ := by
      unfold canopyConcentrationAt; ring
    linarith
  -- Step 2: Conditional height loss `(1 - η) * G ≤ h_Q(t) - h_Q(s)` for all `s ∈ I, t ∈ J`
  have hQ_pos : 0 < extCount Q := extCount_pos Q
  let p : ℝ := (extCount Q : ℝ) / (extCount P : ℝ)
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hQ_pos) hextP_pos
  have hpc_lt : 1 - p < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2) := lt_of_le_of_lt hprob_le hconc
  have hsqrt_cond : Real.sqrt ((1 - p) / p) ≤ η * τ := by
    have hden_pos : 0 < 1 + η ^ 2 * τ ^ 2 := by positivity
    have h1 : (1 - p) * (1 + η ^ 2 * τ ^ 2) < η ^ 2 * τ ^ 2 := (lt_div_iff₀ hden_pos).mp hpc_lt
    have hexp : (1 - p) * (1 + η ^ 2 * τ ^ 2) = (1 - p) + η ^ 2 * τ ^ 2 - η ^ 2 * τ ^ 2 * p := by ring
    have h2 : 1 - p < η ^ 2 * τ ^ 2 * p := by linarith
    have h3 : (1 - p) / p ≤ (η * τ) ^ 2 := by
      rw [div_le_iff₀ hp_pos]
      have hcomm : (η * τ) ^ 2 * p = η ^ 2 * τ ^ 2 * p := by ring
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ η * τ)]
    exact Real.sqrt_le_sqrt h3
  have hIJ_gap : ∀ s ∈ I, ∀ t ∈ J, G ≤ (avgRank0 P t : ℝ) - (avgRank0 P s : ℝ) := by
    intro s hs t ht
    have hs_le : avgRank0 P s ≤ avgRank0 P u := (Finset.mem_filter.mp hs).2
    have ht_notI : t ∉ I := (Finset.mem_sdiff.mp ht).2
    have ht_gt_u : avgRank0 P u < avgRank0 P t := by
      by_contra hle
      exact ht_notI (Finset.mem_filter.mpr ⟨Finset.mem_univ t, le_of_not_gt hle⟩)
    let it := v_ord.symm t
    have hit_ge : k₀ + 1 ≤ it.val := by
      by_contra hlt
      have hle_k0 : it ≤ ⟨k₀, Nat.lt_of_succ_lt hk₀⟩ := by change it.val ≤ k₀; omega
      have hm := hmono it ⟨k₀, Nat.lt_of_succ_lt hk₀⟩ hle_k0
      rw [v_ord.apply_symm_apply] at hm
      exact not_lt_of_ge hm ht_gt_u
    have hv_le_t : avgRank0 P v ≤ avgRank0 P t := by
      have hm := hmono ⟨k₀ + 1, hk₀⟩ it (by change k₀ + 1 ≤ it.val; exact hit_ge)
      rwa [v_ord.apply_symm_apply] at hm
    have hs_r : (avgRank0 P s : ℝ) ≤ (avgRank0 P u : ℝ) := Rat.cast_mono hs_le
    have hv_r : (avgRank0 P v : ℝ) ≤ (avgRank0 P t : ℝ) := Rat.cast_mono hv_le_t
    linarith
  have hcond_loss : ∀ s ∈ I, ∀ t ∈ J,
      (1 - η) * G ≤ (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ) := by
    intro s hs t ht
    have hne : s ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (h ▸ hs)
    have hΔ_ge : G ≤ (avgRank0 P t : ℝ) - (avgRank0 P s : ℝ) := hIJ_gap s hs t ht
    have hΔ_pos : 0 < (avgRank0 P t : ℝ) - (avgRank0 P s : ℝ) := lt_of_lt_of_le hG_pos hΔ_ge
    have hdev_pos : 0 < dev s t := hOP.dev_pos s t hne
    have hdev_sq : dev s t ^ 2 ≤ G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) / τ ^ 2 := by
      have h66 := acpp_lemma66_dev_sq_le P dev win hOP v_ord hmono hτ_pos hbal hG_max hne
      rwa [abs_of_nonneg (le_of_lt hΔ_pos)] at h66
    have hdev_le : dev s t ≤ Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) / τ := by
      have hsq : dev s t ^ 2 ≤ (Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) / τ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; exact hdev_sq
      rw [← Real.sqrt_sq (le_of_lt hdev_pos),
          ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) / τ)]
      exact Real.sqrt_le_sqrt hsq
    have hcs := hOP.cond_height_cauchy_schwarz Q hQ_ext hQ_pos s t
    have hshift : dev s t * Real.sqrt ((1 - p) / p) ≤
        η * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) := by
      have hsq_le : Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) ≤
          (avgRank0 P t : ℝ) - (avgRank0 P s : ℝ) := by
        conv_rhs => rw [← Real.sqrt_sq (le_of_lt hΔ_pos)]
        have hmul : G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) ≤
            ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hΔ_ge (le_of_lt hΔ_pos)
        exact Real.sqrt_le_sqrt hmul
      have h1 : dev s t * Real.sqrt ((1 - p) / p) ≤
          (Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) / τ) * (η * τ) :=
        mul_le_mul hdev_le hsqrt_cond (Real.sqrt_nonneg _) (by positivity)
      have h2 : (Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) / τ) * (η * τ) =
          η * Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) := by
        have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
        field_simp
      have h3 : η * Real.sqrt (G * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))) ≤
          η * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq_le (le_of_lt hη_pos)
      linarith
    have hlo_cs : ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) - dev s t * Real.sqrt ((1 - p) / p) ≤
        (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ) := by
      have habs := (abs_le.mp hcs).1
      change -(dev s t * Real.sqrt ((1 - p) / p)) ≤
        ((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) - ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) at habs
      linarith
    have h1η_nn : 0 ≤ 1 - η := by linarith
    have hmul_G : (1 - η) * G ≤ (1 - η) * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)) :=
      mul_le_mul_of_nonneg_left hΔ_ge h1η_nn
    linarith
  -- Step 3: Haqi-Kahn on `(Q, I)` gives canopy antichain `B` with `2|B| - 1 ≥ (1 - η)G` and span `≤ ℓ`
  have hI_ne : I.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩⟩
  have hJ_ne : J.Nonempty := by
    refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvI => ?_⟩⟩
    have hv_le : (avgRank0 P v : ℝ) ≤ (avgRank0 P u : ℝ) := Rat.cast_mono (Finset.mem_filter.mp hvI).2
    linarith
  have hI_ideal : ∀ x y : V, y ∈ I → Q.lt x y → x ∈ I := by
    intro x y hyI hxy
    have hxy_r : (avgRank0 P x : ℝ) < (avgRank0 P y : ℝ) := avgRank0_lt_of_canopyCutLt P huv hℓ_pos hxy
    have hy_r : (avgRank0 P y : ℝ) ≤ (avgRank0 P u : ℝ) := Rat.cast_mono (Finset.mem_filter.mp hyI).2
    have hx_le : avgRank0 P x ≤ avgRank0 P u := Rat.cast_le.mp (le_of_lt (lt_of_lt_of_le hxy_r hy_r))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_le⟩
  let B₀ := I.filter (fun x => ∀ y ∈ I, ¬ Q.lt x y)
  let B₁ := J.filter (fun y => ∀ x ∈ J, ¬ Q.lt x y)
  rcases hOP.haqi_kahn_ideal Q hQ_ext I hI_ne hJ_ne hI_ideal with ⟨s₀, hs₀, t₀, ht₀, hhk⟩
  have hsum_B : (1 - η) * G ≤ (B₀.card : ℝ) + (B₁.card : ℝ) - 1 :=
    le_trans (hcond_loss s₀ hs₀ t₀ ht₀) hhk
  let B := if B₁.card ≤ B₀.card then B₀ else B₁
  have hB_ge : (1 - η) * G ≤ 2 * (B.card : ℝ) - 1 := by
    by_cases hcmp : B₁.card ≤ B₀.card
    · have hBeq : B = B₀ := by simp only [B, hcmp, ↓reduceIte]
      have hcast : (B₁.card : ℝ) ≤ (B₀.card : ℝ) := Nat.cast_le.mpr hcmp
      rw [hBeq]; linarith
    · have hBeq : B = B₁ := by simp only [B, hcmp, ↓reduceIte]
      have hcast : (B₀.card : ℝ) ≤ (B₁.card : ℝ) := Nat.cast_le.mpr (by omega)
      rw [hBeq]; linarith
  have hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y := by
    by_cases hcmp : B₁.card ≤ B₀.card
    · have hBeq : B = B₀ := by simp only [B, hcmp, ↓reduceIte]
      rw [hBeq]
      intro x hx y hy hne
      exact ⟨hne,
        fun hxy => (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1 (hQ_ext x y hxy),
        fun hyx => (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 (hQ_ext y x hyx)⟩
    · have hBeq : B = B₁ := by simp only [B, hcmp, ↓reduceIte]
      rw [hBeq]
      intro x hx y hy hne
      exact ⟨hne,
        fun hxy => (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 (hQ_ext x y hxy),
        fun hyx => (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1 (hQ_ext y x hyx)⟩
  have hB_span : ∀ x ∈ B, ∀ y ∈ B, (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ ℓ := by
    by_cases hcmp : B₁.card ≤ B₀.card
    · have hBeq : B = B₀ := by simp only [B, hcmp, ↓reduceIte]
      rw [hBeq]
      intro x hx y hy
      have hy_ub : (avgRank0 P y : ℝ) ≤ (avgRank0 P u : ℝ) :=
        Rat.cast_mono (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have hx_lb : (avgRank0 P u : ℝ) - ℓ < (avgRank0 P x : ℝ) := by
        by_contra hnot
        have hlo : (avgRank0 P x : ℝ) ≤ (avgRank0 P u : ℝ) - ℓ := le_of_not_gt hnot
        have hxu : Q.lt x u := Or.inr (Or.inl ⟨hlo, P.le_refl u⟩)
        exact (Finset.mem_filter.mp hx).2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩) hxu
      linarith
    · have hBeq : B = B₁ := by simp only [B, hcmp, ↓reduceIte]
      rw [hBeq]
      intro x hx y hy
      have hx_lb : (avgRank0 P v : ℝ) ≤ (avgRank0 P x : ℝ) := by
        have hxJ : x ∈ J := (Finset.mem_filter.mp hx).1
        have hgap := hIJ_gap u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_rfl⟩) x hxJ
        linarith
      have hy_ub : (avgRank0 P y : ℝ) < (avgRank0 P v : ℝ) + ℓ := by
        by_contra hnot
        have hhi : (avgRank0 P v : ℝ) + ℓ ≤ (avgRank0 P y : ℝ) := le_of_not_gt hnot
        have hvy : Q.lt v y := Or.inr (Or.inr (Or.inl ⟨P.le_refl v, hhi⟩))
        have hvJ : v ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvI => by
          have : (avgRank0 P v : ℝ) ≤ (avgRank0 P u : ℝ) := Rat.cast_mono (Finset.mem_filter.mp hvI).2
          linarith⟩
        exact (Finset.mem_filter.mp hy).2 v hvJ hvy
      linarith
  exact ⟨Q, B, hQ_ext, hQ_mem, hprob_le, hQ_pos, hcond_loss, hB_anti, hB_ge, hB_span⟩

/-- **Pure-Kernel Adjacent-Pair Transfer from Canopy Antichain Back to `P`
(`acpp_canopy_antichain_pair_transfer`)**:
Given atomic order-polytope inequalities `ACPPOrderPolytopeHyp P dev win`, real parameters satisfying
`0 < τ`, `η < 1`, `1 < G`, and `0 < (1 - η)² G² - 1`, and ANY `P`-antichain `B` with `2 ≤ |B|`,
`(1 - η) G ≤ 2 |B| - 1`, and `h_P`-span `∀ x ∈ B, ∀ y ∈ B, h_P(y) - h_P(x) ≤ c_ell G (log G)² / τ²`,
sorts `B` by `avgRank0 P`, applies `exists_adjacent_antichain_pair_bound` (weighted telescoping)
and ACPP Lemmas 5.2–5.3, and produces an actual incomparable pair `(x, y)` in `B` satisfying
`e⁻¹ - canopyDeficit G τ c_ell η ≤ pairBalance P x y ≤ posetBalance P`. -/
theorem acpp_canopy_antichain_pair_transfer {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hOP : ACPPOrderPolytopeHyp P dev win)
    (B : Finset V)
    (hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y)
    (hB_card : 2 ≤ B.card)
    {G τ c_ell η : ℝ}
    (hτ : 0 < τ) (hη_lt : η < 1) (hG : 1 < G)
    (hden_pos : 0 < (1 - η) ^ 2 * G ^ 2 - 1)
    (hB_ge : (1 - η) * G ≤ 2 * (B.card : ℝ) - 1)
    (hB_span : ∀ x ∈ B, ∀ y ∈ B,
      (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2) :
    ∃ x ∈ B, ∃ y ∈ B,
      P.incomp x y ∧
      Real.exp (-1) - canopyDeficit G τ c_ell η ≤ (pairBalance P x y : ℝ) ∧
      Real.exp (-1) - canopyDeficit G τ c_ell η ≤ (posetBalance P : ℝ) := by
  obtain ⟨x, hx_inj, hx_mem, hx_surj, hx_mono⟩ :=
    exists_sorted_finset_by_rat (avgRank0 P) B.card B rfl
  let h : Fin B.card → ℝ := fun i => (avgRank0 P (x i) : ℝ)
  let a : Fin B.card → ℝ := fun i => win (x i)
  have hspan_nn : h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩ ≤
      h ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩ :=
    Rat.cast_mono (hx_mono _ _ (by change 0 ≤ B.card - 1; omega))
  have ha_pos : ∀ i : Fin B.card, 0 < a i := fun i =>
    lt_of_lt_of_le zero_lt_one (hOP.win_ge_one (x i))
  have ha_sum : (B.card : ℝ) ^ 2 / 2 ≤ ∑ i : Fin B.card, a i := by
    have himg : (Finset.univ : Finset (Fin B.card)).image x = B := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hx_mem i, hx_surj v⟩
    have hsum_eq : ∑ i : Fin B.card, win (x i) = ∑ z ∈ B, win z := by
      conv_rhs => rw [← himg]
      exact (Finset.sum_image (f := win) (fun i _ j _ h => hx_inj h)).symm
    change (B.card : ℝ) ^ 2 / 2 ≤ ∑ i : Fin B.card, win (x i)
    rw [hsum_eq]
    exact hOP.window_antichain_sum B hB_anti
  rcases exists_adjacent_antichain_pair_bound hB_card h a hspan_nn ha_pos ha_sum with ⟨j, hj⟩
  let i₁ : Fin B.card := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le B.card 1)⟩
  let i₂ : Fin B.card := ⟨j.val + 1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
      (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hB_card)))⟩
  have huB : x i₁ ∈ B := hx_mem i₁
  have hwB : x i₂ ∈ B := hx_mem i₂
  have hne : x i₁ ≠ x i₂ := fun heq => by
    have hfin := hx_inj heq
    have : i₁.val = i₂.val := congrArg Fin.val hfin
    dsimp only [i₁, i₂] at this; omega
  have hinc : P.incomp (x i₁) (x i₂) := hB_anti (x i₁) huB (x i₂) hwB hne
  have hs3_pos : 0 < Real.sqrt 3 := by
    have hlo := sqrt3_rat_bracket.1
    unfold sqrt3Lo at hlo; push_cast at hlo; linarith
  have hdev_ge : max (a i₁) (a i₂) / Real.sqrt 3 ≤ dev (x i₁) (x i₂) := by
    rw [div_le_iff₀ hs3_pos]
    have h1 := (div_le_iff₀ hs3_pos).mp (hOP.dev_ge_win_div_sqrt3 (x i₁) (x i₂) hne)
    have h2' : win (x i₂) / Real.sqrt 3 ≤ dev (x i₁) (x i₂) := by
      rw [hOP.dev_symm (x i₁) (x i₂)]
      exact hOP.dev_ge_win_div_sqrt3 (x i₂) (x i₁) hne.symm
    have h2 := (div_le_iff₀ hs3_pos).mp h2'
    exact max_le h1 h2
  have hdiff_nn : 0 ≤ h i₂ - h i₁ := by
    have := Rat.cast_mono (K := ℝ) (hx_mono i₁ i₂ (by dsimp only [i₁, i₂]; change j.val ≤ j.val + 1; omega))
    linarith
  have hmax_pos : 0 < max (a i₁) (a i₂) := lt_of_lt_of_le (ha_pos i₁) (le_max_left _ _)
  have hdev_pos : 0 < dev (x i₁) (x i₂) := hOP.dev_pos (x i₁) (x i₂) hne
  have hbal_step : Real.exp (-1) - Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) ≤
      (pairBalance P (x i₁) (x i₂) : ℝ) := by
    have hlc := hOP.log_concave_balance (x i₁) (x i₂) hne
    have habs : |(avgRank0 P (x i₁) : ℝ) - (avgRank0 P (x i₂) : ℝ)| = h i₂ - h i₁ := by
      dsimp only [h]; rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    rw [habs] at hlc
    have hfrac : (h i₂ - h i₁) / dev (x i₁) (x i₂) ≤
        Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) := by
      have h1 : (h i₂ - h i₁) / dev (x i₁) (x i₂) ≤ (h i₂ - h i₁) / (max (a i₁) (a i₂) / Real.sqrt 3) :=
        div_le_div_of_nonneg_left hdiff_nn (div_pos hmax_pos hs3_pos) hdev_ge
      have h2 : (h i₂ - h i₁) / (max (a i₁) (a i₂) / Real.sqrt 3) =
          Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) := by
        have hm_ne : max (a i₁) (a i₂) ≠ 0 := ne_of_gt hmax_pos
        have hs_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
        field_simp
      linarith
    linarith
  have hspan_ub : h ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩ -
      h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩ ≤
      c_ell * G * (Real.log G) ^ 2 / τ ^ 2 :=
    hB_span _ (hx_mem _) _ (hx_mem _)
  have hb_cast : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B.card), Nat.cast_one]
  have hbb_ge : ((1 - η) ^ 2 * G ^ 2 - 1) / 4 ≤ (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ (1 - η) * G := mul_nonneg (by linarith) (by linarith)
    have hsq := pow_le_pow_left₀ hnn hB_ge 2
    have h1 : ((1 - η) * G) ^ 2 = (1 - η) ^ 2 * G ^ 2 := by ring
    have h2 : (2 * (B.card : ℝ) - 1) ^ 2 = 4 * ((B.card : ℝ) * ((B.card : ℝ) - 1)) + 1 := by ring
    rw [hb_cast]
    linarith
  have hden4_pos : 0 < ((1 - η) ^ 2 * G ^ 2 - 1) / 4 := by linarith
  have hbb_pos : 0 < (B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) := lt_of_lt_of_le hden4_pos hbb_ge
  have hratio_le :
      2 * (h ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩ -
        h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩) / ((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ)) ≤
      2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / (((1 - η) ^ 2 * G ^ 2 - 1) / 4) := by
    calc 2 * (h ⟨B.card - 1, _⟩ - h ⟨0, _⟩) / ((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ))
        ≤ 2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / ((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hbb_pos)
      _ ≤ 2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / (((1 - η) ^ 2 * G ^ 2 - 1) / 4) :=
          div_le_div_of_nonneg_left (by linarith [hspan_nn, hspan_ub]) hden4_pos hbb_ge
  have hdef_ge : Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) ≤ canopyDeficit G τ c_ell η := by
    have hstep := mul_le_mul_of_nonneg_left (le_trans hj hratio_le) (Real.sqrt_nonneg 3)
    have heq : Real.sqrt 3 * (2 * (c_ell * G * (Real.log G) ^ 2 / τ ^ 2) / (((1 - η) ^ 2 * G ^ 2 - 1) / 4)) =
        canopyDeficit G τ c_ell η := by
      unfold canopyDeficit
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ
      have hd_ne : (1 - η) ^ 2 * G ^ 2 - 1 ≠ 0 := ne_of_gt hden_pos
      field_simp; ring
    linarith
  have hpb_ge : Real.exp (-1) - canopyDeficit G τ c_ell η ≤ (pairBalance P (x i₁) (x i₂) : ℝ) := by
    linarith
  have hpos_ge : Real.exp (-1) - canopyDeficit G τ c_ell η ≤ (posetBalance P : ℝ) :=
    le_trans hpb_ge (Rat.cast_mono (le_posetBalance_of_incomp P hinc))
  exact ⟨x i₁, huB, x i₂, hwB, hinc, hpb_ge, hpos_ge⟩

/-- **Unified Pure-Kernel Large-Width Canopy Dichotomy (`acpp_large_width_canopy_lower_bound`)**:
For ANY integer `K ≥ 1` and real parameters `0 < τ < e⁻¹`, `0 < η < 1`, `0 < c_ell`, `1 < G₀`
satisfying `2√3 G₀ / τ ≤ K` and the uniform `∀ G ≥ G₀` canopy certificates — namely, a nonnegative
integer cut witness `∃ j₀ : ℕ` with cut-length bound `(j₀ : ℝ) * G ≤ c_ell * G * (log G)² / τ²`
and concentration bound `canopyConcentrationAt G τ j₀ < η² τ² / (1 + η² τ²)`, together with
`canopyDeficit G τ c_ell η < τ` and `1 < (1 - η) G` — proves from the parameter-free atomic external
order-polytope inequalities `ACPPOrderPolytopeHyp P dev win` that either `posetWidthLe P K` or
`Real.exp (-1) - τ < posetBalance P`. Wires ACPP Prop. 6.1, `acpp_canopy_cond_height_loss`, and
`acpp_canopy_antichain_pair_transfer` end-to-end in pure-kernel Lean 4 for both Corollary 6's base
regimes and Theorem 7's tightened regimes. -/
theorem acpp_large_width_canopy_lower_bound {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hOP : ACPPOrderPolytopeHyp P dev win)
    (K : ℕ) (hK : 1 ≤ K) {G₀ τ c_ell η : ℝ}
    (hτ_pos : 0 < τ) (hτ_lt : τ < Real.exp (-1))
    (hη_pos : 0 < η) (hη_lt : η < 1) (hc_pos : 0 < c_ell) (hG₀ : 1 < G₀)
    (hK_ge : 2 * Real.sqrt 3 * G₀ / τ ≤ (K : ℝ))
    (hcert : ∀ G : ℝ, G₀ ≤ G →
      (∃ j₀ : ℕ, (j₀ : ℝ) * G ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2 ∧
        canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)) ∧
      canopyDeficit G τ c_ell η < τ ∧
      1 < (1 - η) * G) :
    posetWidthLe P K ∨ Real.exp (-1) - τ < (posetBalance P : ℝ) := by
  by_cases hw : posetWidthLe P K
  · exact Or.inl hw
  · right
    by_contra hnot
    have hbal : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ := le_of_not_gt hnot
    unfold posetWidthLe at hw
    push Not at hw
    rcases hw with ⟨A, hA_anti, hA_gt⟩
    have hA_card2 : 2 ≤ A.card := by omega
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hn_ge2 : 2 ≤ Fintype.card V := le_trans hA_card2 (by simpa using Finset.card_le_univ A)
    obtain ⟨v_fun, hv_inj, _, hv_surj, hv_mono⟩ :=
      exists_sorted_finset_by_rat (avgRank0 P) (Fintype.card V) Finset.univ Finset.card_univ
    let v_ord : Fin (Fintype.card V) ≃ V :=
      Equiv.ofBijective v_fun ⟨hv_inj, fun v => hv_surj v (Finset.mem_univ v)⟩
    have hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v_ord i) ≤ avgRank0 P (v_ord j) :=
      fun i j hij => hv_mono i j hij
    let gapAt : ℕ → ℚ := fun i =>
      if hi : i + 1 < Fintype.card V then
        avgRank0 P (v_ord ⟨i + 1, hi⟩) - avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩)
      else 0
    have hrange_ne : (Finset.range (Fintype.card V - 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.range (Fintype.card V - 1)) gapAt hrange_ne
    have hk₀ : k₀ + 1 < Fintype.card V := by
      have := Finset.mem_range.mp hk₀_mem; omega
    let G : ℝ := (avgRank0 P (v_ord ⟨k₀ + 1, hk₀⟩) : ℝ) -
      (avgRank0 P (v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩) : ℝ)
    have hG_max : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
        (avgRank0 P (v_ord ⟨i + 1, hi⟩) : ℝ) -
          (avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ) ≤ G := by
      intro i hi
      have him : i ∈ Finset.range (Fintype.card V - 1) := Finset.mem_range.mpr (by omega)
      have hle_q : gapAt i ≤ gapAt k₀ := hk₀_max i him
      dsimp only [gapAt] at hle_q
      simp only [hi, hk₀, ↓reduceDIte] at hle_q
      have hle_r := Rat.cast_mono (K := ℝ) hle_q
      push_cast at hle_r
      exact hle_r
    -- ACPP Proposition 6.1: large width + low balance forces `G₀ < G`
    obtain ⟨x₀, hx₀A, hx₀_max⟩ := Finset.exists_max_image A win hA_ne
    have hwin_ge : (A.card : ℝ) / 2 ≤ win x₀ := by
      have hsum_le : ∑ x ∈ A, win x ≤ (A.card : ℝ) * win x₀ := by
        calc ∑ x ∈ A, win x ≤ ∑ _ ∈ A, win x₀ := Finset.sum_le_sum fun x hx => hx₀_max x hx
          _ = (A.card : ℝ) * win x₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_ge := hOP.window_antichain_sum A hA_anti
      have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq : (A.card : ℝ) * ((A.card : ℝ) / 2) = (A.card : ℝ) ^ 2 / 2 := by ring
      have hcomb : (A.card : ℝ) * ((A.card : ℝ) / 2) ≤ (A.card : ℝ) * win x₀ := by linarith
      exact le_of_mul_le_mul_left hcomb hA_pos
    let i₀ := v_ord.symm x₀
    have hex_adj : ∃ y₀ : V, x₀ ≠ y₀ ∧ |(avgRank0 P x₀ : ℝ) - (avgRank0 P y₀ : ℝ)| ≤ G := by
      by_cases hi_top : i₀.val + 1 < Fintype.card V
      · refine ⟨v_ord ⟨i₀.val + 1, hi_top⟩, ?_, ?_⟩
        · intro heq
          have : i₀ = ⟨i₀.val + 1, hi_top⟩ := by
            apply v_ord.injective; rw [v_ord.apply_symm_apply]; exact heq
          have : i₀.val = i₀.val + 1 := congrArg Fin.val this
          omega
        · have hx0_eq : v_ord ⟨i₀.val, Nat.lt_of_succ_lt hi_top⟩ = x₀ := by
            have : (⟨i₀.val, Nat.lt_of_succ_lt hi_top⟩ : Fin (Fintype.card V)) = i₀ := Fin.ext rfl
            rw [this, v_ord.apply_symm_apply]
          have hle_q : avgRank0 P x₀ ≤ avgRank0 P (v_ord ⟨i₀.val + 1, hi_top⟩) := by
            rw [← hx0_eq]; exact hmono _ _ (by change i₀.val ≤ i₀.val + 1; omega)
          have hnn : 0 ≤ (avgRank0 P (v_ord ⟨i₀.val + 1, hi_top⟩) : ℝ) - (avgRank0 P x₀ : ℝ) := by
            have := Rat.cast_mono (K := ℝ) hle_q; linarith
          rw [abs_sub_comm, abs_of_nonneg hnn, ← hx0_eq]
          exact hG_max i₀.val hi_top
      · have hi_pos : 0 < i₀.val := by have := i₀.isLt; omega
        have hi_sub : (i₀.val - 1) + 1 < Fintype.card V := by have := i₀.isLt; omega
        refine ⟨v_ord ⟨i₀.val - 1, Nat.lt_of_succ_lt hi_sub⟩, ?_, ?_⟩
        · intro heq
          have : i₀ = ⟨i₀.val - 1, Nat.lt_of_succ_lt hi_sub⟩ := by
            apply v_ord.injective; rw [v_ord.apply_symm_apply]; exact heq
          have : i₀.val = i₀.val - 1 := congrArg Fin.val this
          omega
        · have hx0_eq : v_ord ⟨(i₀.val - 1) + 1, hi_sub⟩ = x₀ := by
            have : (⟨(i₀.val - 1) + 1, hi_sub⟩ : Fin (Fintype.card V)) = i₀ :=
              Fin.ext (by dsimp only; omega)
            rw [this, v_ord.apply_symm_apply]
          have hle_q : avgRank0 P (v_ord ⟨i₀.val - 1, Nat.lt_of_succ_lt hi_sub⟩) ≤ avgRank0 P x₀ := by
            rw [← hx0_eq]; exact hmono _ _ (by change i₀.val - 1 ≤ (i₀.val - 1) + 1; omega)
          have hnn : 0 ≤ (avgRank0 P x₀ : ℝ) - (avgRank0 P (v_ord ⟨i₀.val - 1, Nat.lt_of_succ_lt hi_sub⟩) : ℝ) := by
            have := Rat.cast_mono (K := ℝ) hle_q; linarith
          rw [abs_of_nonneg hnn, ← hx0_eq]
          exact hG_max (i₀.val - 1) hi_sub
    rcases hex_adj with ⟨y₀, hne_xy, hdiff_le_G⟩
    have hs3_pos : 0 < Real.sqrt 3 := by
      have hlo := sqrt3_rat_bracket.1
      unfold sqrt3Lo at hlo; push_cast at hlo; linarith
    have hdev_lb : (A.card : ℝ) / (2 * Real.sqrt 3) ≤ dev x₀ y₀ := by
      have h1 : (A.card : ℝ) / 2 / Real.sqrt 3 ≤ win x₀ / Real.sqrt 3 :=
        div_le_div_of_nonneg_right hwin_ge (le_of_lt hs3_pos)
      have h2 := hOP.dev_ge_win_div_sqrt3 x₀ y₀ hne_xy
      have hrew : (A.card : ℝ) / 2 / Real.sqrt 3 = (A.card : ℝ) / (2 * Real.sqrt 3) := by
        rw [div_div]
      linarith
    have h65 := (acpp_lemma65_dev_and_sep P dev win hOP hτ_pos hbal hne_xy).1
    have hG_ge_A : τ * (A.card : ℝ) / (2 * Real.sqrt 3) ≤ G := by
      have h1' : dev x₀ y₀ * τ ≤ |(avgRank0 P x₀ : ℝ) - (avgRank0 P y₀ : ℝ)| :=
        (le_div_iff₀ hτ_pos).mp h65
      have h1 : τ * dev x₀ y₀ ≤ |(avgRank0 P x₀ : ℝ) - (avgRank0 P y₀ : ℝ)| := by
        rw [mul_comm]; exact h1'
      have h2 : τ * ((A.card : ℝ) / (2 * Real.sqrt 3)) ≤ τ * dev x₀ y₀ :=
        mul_le_mul_of_nonneg_left hdev_lb (le_of_lt hτ_pos)
      have h3 : τ * ((A.card : ℝ) / (2 * Real.sqrt 3)) = τ * (A.card : ℝ) / (2 * Real.sqrt 3) := by ring
      linarith
    have hG₀_le_G : G₀ ≤ G := by
      have hKA : (K : ℝ) < (A.card : ℝ) := Nat.cast_lt.mpr hA_gt
      have h1 : G₀ ≤ τ * (K : ℝ) / (2 * Real.sqrt 3) := by
        have hmul : 2 * Real.sqrt 3 * G₀ ≤ (K : ℝ) * τ := (div_le_iff₀ hτ_pos).mp hK_ge
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 3)]
        have hl : G₀ * (2 * Real.sqrt 3) = 2 * Real.sqrt 3 * G₀ := by ring
        have hr : τ * (K : ℝ) = (K : ℝ) * τ := by ring
        linarith
      have h2 : τ * (K : ℝ) / (2 * Real.sqrt 3) ≤ τ * (A.card : ℝ) / (2 * Real.sqrt 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hKA) (le_of_lt hτ_pos)) (by positivity)
      linarith
    have hG_gt1 : 1 < G := lt_of_lt_of_le hG₀ hG₀_le_G
    have hG_pos : 0 < G := by linarith
    rcases hcert G hG₀_le_G with ⟨⟨j₀, hj₀, hconc⟩, hdef, h1ηG⟩
    have hlogG_pos : 0 < Real.log G := Real.log_pos hG_gt1
    let ℓ : ℝ := c_ell * G * (Real.log G) ^ 2 / τ ^ 2
    have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
    rcases acpp_canopy_cond_height_loss P dev win hOP v_ord hmono k₀ hk₀
        rfl hG_pos hG_max hτ_pos hη_pos hη_lt hℓ_pos hbal hj₀ hconc with
      ⟨_, B, _, _, _, _, _, hB_anti, hB_ge, hB_span⟩
    have hB_card2 : 2 ≤ B.card := by
      have hlt_r : ((1 : ℕ) : ℝ) < (B.card : ℝ) := by push_cast; linarith
      have hlt_n : 1 < B.card := Nat.cast_lt.mp hlt_r
      omega
    have hden_pos : 0 < (1 - η) ^ 2 * G ^ 2 - 1 := by
      have hsq : (1 : ℝ) ^ 2 < ((1 - η) * G) ^ 2 := pow_lt_pow_left₀ h1ηG (by norm_num) (by decide)
      have hrew : ((1 - η) * G) ^ 2 = (1 - η) ^ 2 * G ^ 2 := by ring
      linarith
    rcases acpp_canopy_antichain_pair_transfer P dev win hOP B hB_anti hB_card2
        hτ_pos hη_lt hG_gt1 hden_pos hB_ge hB_span with
      ⟨_, _, _, _, _, _, hpos_ge⟩
    linarith

/-- **Corollary 6 Base Uniform `∀ G ≥ G₀` Canopy Certificates & Floor-`j₀` Justification (`base_canopy_uniform`)**:
Certifies concentration, balance deficit, floor-`j₀` bound, and target margin uniformly for every
`G ≥ (19 / 7)^25` (base `1/3` regime: `τ = 17/500`, `c_ell = 25`, `η = 1/2`) and every
`G ≥ (19 / 7)^22` (base `BFT` regime: `τ = 9/100`, `c_ell = 25`, `η = 1/2`), matching Corollary 6's
exact manuscript factor `c_ell = 25` for both base regimes. -/
theorem base_canopy_uniform :
    (∀ G : ℝ, (19 / 7 : ℝ) ^ 25 ≤ G →
      (∃ j₀ : ℕ,
        (25 : ℝ) * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (25 : ℝ) * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (17 / 500) j₀ ≤ canopyConcentration G (17 / 500) 25) ∧
      canopyConcentration G (17 / 500) 25 <
        (1 / 2 : ℝ) ^ 2 * (17 / 500 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (17 / 500 : ℝ) ^ 2) ∧
      canopyDeficit G (17 / 500) 25 (1 / 2) < 17 / 500 ∧
      (1 / 3 : ℝ) < Real.exp (-1) - 17 / 500) ∧
    (∀ G : ℝ, (19 / 7 : ℝ) ^ 22 ≤ G →
      (∃ j₀ : ℕ,
        (25 : ℝ) * (Real.log G) ^ 2 / (9 / 100 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (25 : ℝ) * (Real.log G) ^ 2 / (9 / 100 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (9 / 100) j₀ ≤ canopyConcentration G (9 / 100) 25) ∧
      canopyConcentration G (9 / 100) 25 <
        (1 / 2 : ℝ) ^ 2 * (9 / 100 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (9 / 100 : ℝ) ^ 2) ∧
      canopyDeficit G (9 / 100) 25 (1 / 2) < 9 / 100 ∧
      cBFT + 1 / 700 < Real.exp (-1) - 9 / 100) := by
  have he_lo : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have hb := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 6
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have he_hi : Real.exp 1 < (68 / 25 : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hc_hi : cBFT < (cBFTHi : ℝ) := cBFT_rat_bracket.2
  have hc_num : cBFT < (5 - 2236067977499789 / 1000000000000000 : ℝ) / 10 := by
    unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; exact hc_hi
  have hbase1 :
      canopyConcentration ((19 / 7 : ℝ) ^ 25) (17 / 500) 25 <
        (1 / 2 : ℝ) ^ 2 * (17 / 500 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (17 / 500 : ℝ) ^ 2) ∧
      canopyDeficit ((19 / 7 : ℝ) ^ 25) (17 / 500) 25 (1 / 2) < 17 / 500 ∧
      (1 / 3 : ℝ) < Real.exp (-1) - 17 / 500 := by
    have hlog_lo : (24 : ℝ) < Real.log ((19 / 7 : ℝ) ^ 25) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have hpow : Real.exp 24 = (Real.exp 1) ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact lt_trans (pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (by decide)) (by norm_num)
    have hlog_hi : Real.log ((19 / 7 : ℝ) ^ 25) < (25 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have hpow : Real.exp 25 = (Real.exp 1) ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have hsc : Real.sqrt (25 : ℝ) < (51 / 10 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgpow : (10 : ℝ) ^ 40 ≤ Real.exp (4 * 24) := by
      have hpow : Real.exp (4 * 24) = (Real.exp 1) ^ 96 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact le_trans (by norm_num : (10 : ℝ) ^ 40 ≤ (27 / 10 : ℝ) ^ 96)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 96)
    exact canopy_cert_of_brackets (lg_lo := 24) (lg_hi := 25) (sc_hi := 51 / 10)
      (alpha_lo := 4) (g_pow_lo := (10 : ℝ) ^ 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlog_lo hlog_hi (by norm_num) hsc (by norm_num) (by norm_num)
      (by positivity) hgpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbase2 :
      canopyConcentration ((19 / 7 : ℝ) ^ 22) (9 / 100) 25 <
        (1 / 2 : ℝ) ^ 2 * (9 / 100 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (9 / 100 : ℝ) ^ 2) ∧
      canopyDeficit ((19 / 7 : ℝ) ^ 22) (9 / 100) 25 (1 / 2) < 9 / 100 ∧
      cBFT + 1 / 700 < Real.exp (-1) - 9 / 100 := by
    have hlog_lo : (21 : ℝ) < Real.log ((19 / 7 : ℝ) ^ 22) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      have hpow : Real.exp 21 = (Real.exp 1) ^ 21 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact lt_trans (pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (by decide)) (by norm_num)
    have hlog_hi : Real.log ((19 / 7 : ℝ) ^ 22) < (22 : ℝ) := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have hpow : Real.exp 22 = (Real.exp 1) ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    have hsc : Real.sqrt (25 : ℝ) < (51 / 10 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 51 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgpow : (10 : ℝ) ^ 35 ≤ Real.exp (4 * 21) := by
      have hpow : Real.exp (4 * 21) = (Real.exp 1) ^ 84 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      exact le_trans (by norm_num : (10 : ℝ) ^ 35 ≤ (27 / 10 : ℝ) ^ 84)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 84)
    exact canopy_cert_of_brackets (lg_lo := 21) (lg_hi := 22) (sc_hi := 51 / 10)
      (alpha_lo := 4) (g_pow_lo := (10 : ℝ) ^ 35)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlog_lo hlog_hi (by norm_num) hsc (by norm_num) (by norm_num)
      (by positivity) hgpow (by norm_num) (by norm_num) (by norm_num) (by linarith)
  refine ⟨fun G hG => ?_, fun G hG => ?_⟩
  · exact canopy_uniform_step (by norm_num) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbase1
  · exact canopy_uniform_step (by norm_num) hG (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbase2

private theorem rat_cast_inv_two_pow_add_lt (n : ℕ) {q : ℚ} {c x : ℝ}
    (h : (1 : ℚ) / (2 : ℚ) ^ n < q) (hcx : c + (q : ℝ) < x) :
    c + (1 : ℝ) / (2 : ℝ) ^ n < x := by
  have h' : (((1 : ℚ) / (2 : ℚ) ^ n : ℚ) : ℝ) < (q : ℝ) := Rat.cast_strictMono h
  push_cast at h'
  linarith

private theorem inv_two_pow_lt_1024 (n : ℕ) (hn : 10 < n) :
    (1 : ℚ) / (2 : ℚ) ^ n < (1 : ℚ) / 1024 := by
  have hlt : (1024 : ℚ) < (2 : ℚ) ^ n := by
    have h1 : (1024 : ℚ) = (2 : ℚ) ^ 10 := by norm_num
    rw [h1]
    exact pow_lt_pow_right₀ (by norm_num) hn
  exact one_div_lt_one_div_of_lt (by norm_num) hlt

private theorem seven_le_akRangeL_E_BFT_at (K2 : ℕ) :
    7 ≤ akRangeL (E_BFT_at K2) := by
  have h4pos : 0 < 4 ^ K2 := pow_pos (by decide) K2
  have h4le9 : 4 ^ K2 ≤ 9 ^ K2 := Nat.pow_le_pow_left (by decide) K2
  have hE_ge2 : 2 ≤ E_BFT_at K2 := by
    unfold E_BFT_at
    have hnum : 2 * 4 ^ K2 ≤ 1680 * 9 ^ K2 + 4 ^ K2 - 1 := by omega
    exact (Nat.le_div_iff_mul_le h4pos).mpr hnum
  have h12 : (E_BFT_at K2) ^ 12 < akRangeL (E_BFT_at K2) :=
    pow_twelve_lt_akRangeL (E_BFT_at K2) (by omega)
  have h7 : 7 ≤ (E_BFT_at K2) ^ 12 :=
    le_trans (by decide : 7 ≤ 2 ^ 12) (Nat.pow_le_pow_left hE_ge2 12)
  omega

/-- **Conditional Global BFT Tower Assembly (Theorem 7(2) Three-Way Global Case Split)**:
Assembles the full three-way global case split inside pure-kernel Lean 4 for any finite non-chain
poset `P` at the tightened Theorem 7 BFT parameter tuple `(K_BFT_dagger, G₀ = 40,800,000, L_BFT_dagger)`
to establish `cBFT + etaDagger L_BFT_dagger < posetBalance P`:
1. Large width (`¬ posetWidthLe P K_BFT_dagger`): wires `tightened_canopy_uniform` and
   `acpp_large_width_canopy_lower_bound` directly from the parameter-free atomic order-polytope
   inequalities `ACPPOrderPolytopeHyp P dev win` (proving Prop. 6.1, Lemmas 6.5–6.7, conditional
   height loss, `2b - 1 ≥ (1 - η) G`, and adjacent-pair transfer back to `P` in pure-kernel Lean 4)
   to obtain `cBFT + etaDagger L_BFT_dagger < cBFT + 1 / 1024 < cBFT + 1 / 700 < e⁻¹ - 90057/1000000 < δ(P)`;
2. Bounded width (`posetWidthLe P K_BFT_dagger`) with `posetBalance P > 5 / 18`: closes directly
   by the numerical comparison `cBFT + etaDagger L_BFT_dagger < cBFT + 1 / 1024 < 5 / 18 < δ(P)`;
3. Bounded width (`posetWidthLe P K_BFT_dagger`) with `posetBalance P ≤ 5 / 18`: wires
   `ak25b_range_bridge_specializations` under the hypothesized quantitative instantiation
   `AK25bQuantitativeHyp` of AK25b Theorem 3.2 to bound `∀ v, incompDeg P v ≤ L_BFT_dagger`,
   then applies `acpp_small_range_poset_bridge` at `D = L_BFT_dagger ≥ 7` under
   `ACPPExtremalTripleHyp` (eliminating any redundant `D ≤ 6` premise).
After the three-way case split, applies the common tower conversion `eps_dagger_three_level_tower`
(`1 / 2 ^ (2 ^ (2 ^ 66)) < etaDagger L_BFT_dagger`) to conclude both
`cBFT + etaDagger L_BFT_dagger < posetBalance P` and
`cBFT + 1 / 2 ^ (2 ^ (2 ^ 66)) < posetBalance P`. -/
theorem global_bft_tower_conditional_assembly {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hnc : ∃ x y : V, P.incomp x y)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
    (hOP : ACPPOrderPolytopeHyp P dev win)
    (hAK : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))) :
    cBFT + (etaDagger L_BFT_dagger : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 66)) < (posetBalance P : ℝ) := by
  have _ := hnc
  suffices hdag : cBFT + (etaDagger L_BFT_dagger : ℝ) < (posetBalance P : ℝ) by
    exact ⟨hdag, rat_cast_inv_two_pow_add_lt (2 ^ (2 ^ 66)) eps_dagger_three_level_tower.1 hdag⟩
  have heta_lt_1024 : etaDagger L_BFT_dagger < (1 : ℚ) / 1024 :=
    lt_trans eps_dagger_three_level_tower.2.1 (inv_two_pow_lt_1024 (2 ^ 66)
      (lt_of_lt_of_le (by decide : 10 < 2 ^ 4)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 4 ≤ 66))))
  have heta_lt_1024_r : (etaDagger L_BFT_dagger : ℝ) < (1 : ℝ) / 1024 := by
    have h : (etaDagger L_BFT_dagger : ℝ) < ((1 / 1024 : ℚ) : ℝ) := Rat.cast_strictMono heta_lt_1024
    push_cast at h; exact h
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  have hc_518 : cBFT + (1 : ℝ) / 1024 < (5 : ℝ) / 18 := by
    have hc_hi := cBFT_rat_bracket.2
    unfold cBFTHi sqrt5Lo at hc_hi
    push_cast at hc_hi
    linarith
  have hmarg : cBFT + 1 / 700 < Real.exp (-1) - 90057 / 1000000 :=
    tightened_canopy_certificates.2.1.2.2
  have hcanopy_or := acpp_large_width_canopy_lower_bound P dev win hOP K_BFT_dagger
    (by unfold K_BFT_dagger; omega)
    (G₀ := 40800000) (τ := 90057 / 1000000) (c_ell := 59 / 10) (η := 1 / 22)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    K_dagger_thresholds_exact_ceil.2.2.2.1
    (fun G hG => by
      rcases tightened_canopy_uniform.2.1 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
      refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, by linarith⟩
      have hm := mul_le_mul_of_nonneg_right hj₀_hi (by linarith : (0 : ℝ) ≤ G)
      have hrew : (59 / 10 : ℝ) * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 * G =
          (59 / 10 : ℝ) * G * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 := by ring
      linarith)
  rcases hcanopy_or with hw | hexp_gt
  · by_cases h518 : (5 : ℚ) / 18 < posetBalance P
    · have h518_r : (5 : ℝ) / 18 < (posetBalance P : ℝ) := by
        have h : ((5 / 18 : ℚ) : ℝ) < (posetBalance P : ℝ) := Rat.cast_strictMono h518
        push_cast at h; exact h
      linarith
    · have hbal518 : posetBalance P ≤ (5 : ℚ) / 18 := le_of_not_gt h518
      have hdeg_L : ∀ v : V, incompDeg P v ≤ L_BFT_dagger := fun v =>
        ((ak25b_range_bridge_specializations P).2.2.1 hw hbal518 hAK v).1
      have hL_ge7 : 7 ≤ L_BFT_dagger := seven_le_akRangeL_E_BFT_at (K_BFT_dagger ^ 2)
      exact (acpp_small_range_poset_bridge P L_BFT_dagger hL_ge7 hdeg_L hACPP).1
  · linarith

/-- **Corollary 6 Base-Parameter Global Case-Split Assembly (`global_base_bft_tower_conditional_assembly`)**:
Assembles the full three-way global case split inside pure-kernel Lean 4 for any finite non-chain
poset `P` at Corollary 6's base BFT parameter tuple `(K_BFT, G₀ = (19 / 7)^22, L_BFT)` to
establish `cBFT + etaStar L_BFT < posetBalance P`:
1. Large width (`¬ posetWidthLe P K_BFT`): wires `base_canopy_uniform` and
   `acpp_large_width_canopy_lower_bound` from the parameter-free atomic order-polytope
   inequalities `ACPPOrderPolytopeHyp P dev win` to obtain
   `cBFT + etaStar L_BFT < cBFT + 1 / 1024 < cBFT + 1 / 700 < e⁻¹ - 9/100 < δ(P)`;
2. Bounded width (`posetWidthLe P K_BFT`) with `posetBalance P > 5 / 18`: closes directly by the
   numerical comparison `cBFT + etaStar L_BFT < cBFT + 1 / 1024 < 5 / 18 < δ(P)`;
3. Bounded width (`posetWidthLe P K_BFT`) with `posetBalance P ≤ 5 / 18`: wires
   `ak25b_range_bridge_specializations` under the hypothesized quantitative instantiation
   `AK25bQuantitativeHyp` of AK25b Theorem 3.2 to bound `∀ v, incompDeg P v ≤ L_BFT`,
   then applies `acpp_small_range_poset_bridge` at `D = L_BFT ≥ 7` under `ACPPExtremalTripleHyp`.
After the three-way case split, applies the common tower conversion
`eps_star_three_level_tower_and_refute_two_level` (`1 / 2 ^ (2 ^ (2 ^ 79)) < etaStar L_BFT`) to
conclude both `cBFT + etaStar L_BFT < posetBalance P` and
`cBFT + 1 / 2 ^ (2 ^ (2 ^ 79)) < posetBalance P`. -/
theorem global_base_bft_tower_conditional_assembly {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (dev : V → V → ℝ) (win : V → ℝ)
    (hnc : ∃ x y : V, P.incomp x y)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P)
    (hOP : ACPPOrderPolytopeHyp P dev win)
    (hAK : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT) :
    cBFT + (etaStar L_BFT : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 79)) < (posetBalance P : ℝ) := by
  have _ := hnc
  suffices hstar : cBFT + (etaStar L_BFT : ℝ) < (posetBalance P : ℝ) by
    exact ⟨hstar, rat_cast_inv_two_pow_add_lt (2 ^ (2 ^ 79))
      eps_star_three_level_tower_and_refute_two_level.2.1 hstar⟩
  have heta_lt_1024 : etaStar L_BFT < (1 : ℚ) / 1024 :=
    lt_trans eps_star_three_level_tower_and_refute_two_level.2.2.1
      (lt_trans eps_star_three_level_tower_and_refute_two_level.2.2.2
        (inv_two_pow_lt_1024 80 (by decide)))
  have heta_lt_1024_r : (etaStar L_BFT : ℝ) < (1 : ℝ) / 1024 := by
    have h : (etaStar L_BFT : ℝ) < ((1 / 1024 : ℚ) : ℝ) := Rat.cast_strictMono heta_lt_1024
    push_cast at h; exact h
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  have hc_518 : cBFT + (1 : ℝ) / 1024 < (5 : ℝ) / 18 := by
    have hc_hi := cBFT_rat_bracket.2
    unfold cBFTHi sqrt5Lo at hc_hi
    push_cast at hc_hi
    linarith
  have hmarg : cBFT + 1 / 700 < Real.exp (-1) - 9 / 100 :=
    (base_canopy_uniform.2 ((19 / 7 : ℝ) ^ 22) le_rfl).2.2.2
  have hcanopy_or := acpp_large_width_canopy_lower_bound P dev win hOP K_BFT
    (by unfold K_BFT; omega)
    (G₀ := (19 / 7 : ℝ) ^ 22) (τ := 9 / 100) (c_ell := 25) (η := 1 / 2)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := pow_lt_pow_left₀ (by norm_num : (1 : ℝ) < 19 / 7)
        (by norm_num : (0 : ℝ) ≤ 1) (by decide : 22 ≠ 0)
      rwa [one_pow] at h)
    K_thresholds_exact_ceil.2.2.2
    (fun G hG => by
      rcases base_canopy_uniform.2 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
      refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, ?_⟩
      · have hm := mul_le_mul_of_nonneg_right hj₀_hi (le_trans (by positivity) hG : (0 : ℝ) ≤ G)
        have hrew : (25 : ℝ) * (Real.log G) ^ 2 / (9 / 100 : ℝ) ^ 2 * G =
            (25 : ℝ) * G * (Real.log G) ^ 2 / (9 / 100 : ℝ) ^ 2 := by ring
        linarith
      · have hG_big : (4 : ℝ) < G := by
          have h2 : (2 : ℝ) ≤ 19 / 7 := by norm_num
          have h22 : (2 : ℝ) ^ 22 ≤ (19 / 7 : ℝ) ^ 22 := pow_le_pow_left₀ (by norm_num) h2 22
          have h4 : (4 : ℝ) < (2 : ℝ) ^ 22 := by norm_num
          linarith
        linarith)
  rcases hcanopy_or with hw | hexp_gt
  · by_cases h518 : (5 : ℚ) / 18 < posetBalance P
    · have h518_r : (5 : ℝ) / 18 < (posetBalance P : ℝ) := by
        have h : ((5 / 18 : ℚ) : ℝ) < (posetBalance P : ℝ) := Rat.cast_strictMono h518
        push_cast at h; exact h
      linarith
    · have hbal518 : posetBalance P ≤ (5 : ℚ) / 18 := le_of_not_gt h518
      have hdeg_L : ∀ v : V, incompDeg P v ≤ L_BFT := fun v =>
        ((ak25b_range_bridge_specializations P).2.1 hw hbal518 hAK v).1
      have hL_ge7 : 7 ≤ L_BFT := seven_le_akRangeL_E_BFT_at (K_BFT ^ 2)
      exact (acpp_small_range_poset_bridge P L_BFT hL_ge7 hdeg_L hACPP).2
  · linarith

end AK25bSpecializations

end PosetBalance
