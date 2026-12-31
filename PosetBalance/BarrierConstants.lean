/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.OneNeighborhood
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic

/-!
# Sharpened $\eta_D^\star$ Envelope, $D = 7$ Fiber Sharpening, and Three-Level Barrier Towers

Pure-kernel formalization of the quantitative finite-barrier constants and inequalities.
Generated and checked by AI systems.

1. **Theorem 4 (`etaStar`, `caseD_quadratic_envelope`, `acpp_sharpened_eta_bound`)**:
   - Defines $\eta_D^\star = \frac{309}{2500 \, D(D + 2)(D + 1)^{D - 2}}$ and ACPP's baseline
     $\eta_D^{\mathrm{ACPP}} = \frac{1}{12 (D + 1)^{3(D + 1)}}$.
   - Evaluates $\eta_7^\star = \frac{103}{1{,}720{,}320{,}000}$ and certifies the exact improvement
     ratio $\eta_7^\star / \eta_7^{\mathrm{ACPP}} > 3{,}392{,}883{,}284{,}985{,}863$.
   - Proves across **all $D \ge 7$** and **all five BFT branches** (Cases A, B, C, Case D
     non-rigid quadratic envelope $5S^2 - 2(5 - R)S + (4 - R^2) \le 0$ for all $R \in [r_D, 1]$,
     and Case D bridge-rigid $M \ge \frac{1}{D + 1}$) in both exact `ℚ` arithmetic and `ℝ`
     ($C_{\mathrm{BFT}} = \frac{5 - \sqrt{5}}{10}$) that the guaranteed balance strictly exceeds
     $C_{\mathrm{BFT}} + \eta_D^\star$.
2. **Proposition 5 and the constants of Corollary 6 (`K_one_third`, `K_BFT`,
   `log_concave_variance_bound`, `L_one_third`, `L_BFT`)**:
   - Certifies the exact large-width canopy thresholds $K_{1/3} = 7{,}071{,}323{,}883{,}878$ and
     $K_{\mathrm{BFT}} = 133{,}588{,}924{,}745$ (including exact `ℝ` ceiling characterizations and
     all rational canopy inequalities).
   - Proves the per-element discrete log-concave variance bound
     $r_0^2 + 22 q r_0^3 \le 67 r_0^2 \le \frac{603}{q^2} \le \frac{603}{\varepsilon_1^2}$ and
     discrete variance constant $288 \cdot 4832 < 1680^2$.
   - Formalizes the explicit quantitative `AK25b` range function `akRangeL`, proving
     $L_{1/3} < 3^{13 K_{1/3}^2}$ ($13 K_{1/3}^2 < 6.51 \times 10^{26}$) and the certified
     three-level tower bracket $2^{2^{77}} < 2^{14 K_{\mathrm{BFT}}^2} < L_{\mathrm{BFT}} <
     2^{16 K_{\mathrm{BFT}}^2} < 2^{2^{78}}$, whence
     $2^{-2^{2^{80}}} < 2^{-2^{2^{79}}} < \eta_{L_{\mathrm{BFT}}}^\star < 2^{-2^{80}} < 2^{-80}$.

Theorem numbers are those of the companion paper. Some Lean names keep the numbers of an earlier
draft: `Theorem11Case` and the sections `Theorem11Constants` and `Theorem11Envelope` (earlier
Theorem 1.1) belong to Theorem 4, `Theorem11CaseDagger` in `TightenedTowerKaramata.lean` belongs to
Theorem 7(1), and the section `Theorem12Barriers` (earlier Theorem 1.2) belongs to Proposition 5 and
Corollary 6.
-/

@[expose] public section

namespace PosetBalance

section Theorem11Constants

/-- One-neighborhood probability floor $r_D = \frac{1}{D(D + 2)(D + 1)^{D - 2}} \in \mathbb{Q}$. -/
def rOneNbhd (D : ℕ) : ℚ :=
  1 / (totalSlotBound D : ℚ)

/-- Sharpened balance excess of Theorem 4, $\eta_D^\star = \frac{309}{2500 \, D(D + 2)(D + 1)^{D - 2}} \in \mathbb{Q}$. -/
def etaStar (D : ℕ) : ℚ :=
  309 / (2500 * (totalSlotBound D : ℚ))

/-- ACPP (`arXiv:2609.30888v2`, Theorem 1.3) baseline excess $\eta_D = \frac{1}{12 (D + 1)^{3(D + 1)}} \in \mathbb{Q}$. -/
def etaACPP (D : ℕ) : ℚ :=
  1 / (12 * ((D + 1 : ℚ) ^ (3 * (D + 1))))

/-- Exact Brightwell–Felsner–Trotter constant $C_{\mathrm{BFT}} = \frac{5 - \sqrt{5}}{10} \in \mathbb{R}$. -/
noncomputable def cBFT : ℝ :=
  (5 - Real.sqrt 5) / 10

/-- Certified 15-digit rational lower bound on $\sqrt{5}$. -/
def sqrt5Lo : ℚ := 2236067977499789 / 1000000000000000

/-- Certified 15-digit rational upper bound on $\sqrt{5}$. -/
def sqrt5Hi : ℚ := 2236067977499790 / 1000000000000000

/-- Certified rational upper bound on $C_{\mathrm{BFT}}$. -/
def cBFTHi : ℚ := (5 - sqrt5Lo) / 10

/-- Certified rational lower bound on $C_{\mathrm{BFT}}$. -/
def cBFTLo : ℚ := (5 - sqrt5Hi) / 10

theorem sqrt5_rat_bracket :
    (sqrt5Lo : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (sqrt5Hi : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by unfold sqrt5Lo; norm_num)]
    unfold sqrt5Lo; norm_num
  · have hpos : (0 : ℝ) ≤ (sqrt5Hi : ℝ) := by unfold sqrt5Hi; norm_num
    rw [← Real.sqrt_sq hpos]
    apply Real.sqrt_lt_sqrt (by norm_num)
    unfold sqrt5Hi; norm_num

theorem cBFT_rat_bracket :
    (cBFTLo : ℝ) < cBFT ∧ cBFT < (cBFTHi : ℝ) := by
  rcases sqrt5_rat_bracket with ⟨hlo, hhi⟩
  unfold cBFT cBFTLo cBFTHi
  push_cast
  constructor <;> linarith

theorem totalSlotBound_seven : totalSlotBound 7 = 2064384 := by
  unfold totalSlotBound
  norm_num

/-- Exact evaluation $\eta_7^\star = \frac{103}{1{,}720{,}320{,}000}$ at the first open thinness
class $D = 7$ beyond Peczarski's $6$-thin theorem. -/
theorem etaStar_seven : etaStar 7 = 103 / 1720320000 := by
  unfold etaStar
  rw [totalSlotBound_seven]
  norm_num

theorem etaACPP_seven : etaACPP 7 = 1 / (12 * 8 ^ 24) := by
  unfold etaACPP
  norm_num

/-- **Exact $D = 7$ Improvement Factor**:
$\eta_7^\star / \eta_7^{\mathrm{ACPP}} > 3{,}392{,}883{,}284{,}985{,}863$ ($> 3.39 \times 10^{15}\times$). -/
theorem etaStar_seven_div_etaACPP_gt :
    (3392883284985863 : ℚ) < etaStar 7 / etaACPP 7 ∧
    etaStar 7 / etaACPP 7 < 3392883284985864 := by
  rw [etaStar_seven, etaACPP_seven]
  norm_num

theorem totalSlotBound_pos {D : ℕ} (hD : 1 ≤ D) : 0 < totalSlotBound D := by
  unfold totalSlotBound
  have h1 : 0 < D * (D + 2) := by nlinarith
  have h2 : 0 < (D + 1) ^ (D - 2) := pow_pos (by omega) _
  exact Nat.mul_pos h1 h2

theorem totalSlotBound_mono {D₁ D₂ : ℕ} (hD₁ : 2 ≤ D₁) (hle : D₁ ≤ D₂) :
    totalSlotBound D₁ ≤ totalSlotBound D₂ := by
  unfold totalSlotBound
  have hmul : D₁ * (D₁ + 2) ≤ D₂ * (D₂ + 2) := by nlinarith
  have hpow1 : (D₁ + 1) ^ (D₁ - 2) ≤ (D₂ + 1) ^ (D₁ - 2) :=
    Nat.pow_le_pow_left (by omega) _
  have hpow2 : (D₂ + 1) ^ (D₁ - 2) ≤ (D₂ + 1) ^ (D₂ - 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul hmul (le_trans hpow1 hpow2)

theorem rOneNbhd_anti {D₁ D₂ : ℕ} (hD₁ : 2 ≤ D₁) (hle : D₁ ≤ D₂) :
    rOneNbhd D₂ ≤ rOneNbhd D₁ := by
  unfold rOneNbhd
  have hp1 : (0 : ℚ) < (totalSlotBound D₁ : ℚ) :=
    Nat.cast_pos.mpr (totalSlotBound_pos (by omega))
  have hm : (totalSlotBound D₁ : ℚ) ≤ (totalSlotBound D₂ : ℚ) :=
    Nat.cast_le.mpr (totalSlotBound_mono hD₁ hle)
  exact one_div_le_one_div_of_le hp1 hm

theorem etaStar_anti {D₁ D₂ : ℕ} (hD₁ : 2 ≤ D₁) (hle : D₁ ≤ D₂) :
    etaStar D₂ ≤ etaStar D₁ := by
  have hr := rOneNbhd_anti hD₁ hle
  have h1 : etaStar D₂ = (309 / 2500 : ℚ) * rOneNbhd D₂ := by unfold etaStar rOneNbhd; ring
  have h2 : etaStar D₁ = (309 / 2500 : ℚ) * rOneNbhd D₁ := by unfold etaStar rOneNbhd; ring
  rw [h1, h2]
  linarith

theorem etaStar_pos {D : ℕ} (hD : 1 ≤ D) : 0 < etaStar D := by
  unfold etaStar
  have hp : (0 : ℚ) < (totalSlotBound D : ℚ) := Nat.cast_pos.mpr (totalSlotBound_pos hD)
  positivity

end Theorem11Constants

section Theorem11Envelope

/-- Exact Case-D quadratic polynomial $Q(R, S) = 5S^2 - 2(5 - R)S + (4 - R^2)$ of branch (D1) of Theorem 4. -/
def caseDQuad (R S : ℚ) : ℚ :=
  5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)

/-- Pure-`ℚ` characterization of $\delta > \frac{5 - \sqrt{5}}{10} + \eta$:
when $5 - 10(\delta - \eta) > 0$, $(5 - 10(\delta - \eta))^2 < 5 \iff \frac{5 - \sqrt{5}}{10} + \eta < \delta$. -/
def ExceedsCBFTPlusRat (δ η : ℚ) : Prop :=
  δ ≥ 3 / 10 ∨ (0 < 5 - 10 * (δ - η) ∧ (5 - 10 * (δ - η)) ^ 2 < 5)

theorem exceedsCBFTPlusRat_imp_real {δ η : ℚ} (h : ExceedsCBFTPlusRat δ η)
    (hη : η ≤ 1 / 100) :
    cBFT + (η : ℝ) < (δ : ℝ) := by
  have hc := cBFT_rat_bracket.2
  have hchi : (cBFTHi : ℝ) < (277 / 1000 : ℝ) := by unfold cBFTHi sqrt5Lo; norm_num
  have hηr : (η : ℝ) ≤ (1 / 100 : ℝ) := by
    have h1 : (η : ℝ) ≤ ((1 / 100 : ℚ) : ℝ) := Rat.cast_mono hη
    push_cast at h1
    exact h1
  rcases h with hge | ⟨hpos, hsq⟩
  · have hδr : (3 / 10 : ℝ) ≤ (δ : ℝ) := by
      have h1 : ((3 / 10 : ℚ) : ℝ) ≤ (δ : ℝ) := Rat.cast_mono hge
      push_cast at h1
      exact h1
    linarith
  · have hpos_r : (0 : ℝ) < ((5 - 10 * (δ - η) : ℚ) : ℝ) := by exact_mod_cast hpos
    have hsq_r : (((5 - 10 * (δ - η) : ℚ) : ℝ)) ^ 2 < 5 := by exact_mod_cast hsq
    have hlt_sqrt : ((5 - 10 * (δ - η) : ℚ) : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (le_of_lt hpos_r)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_r
    unfold cBFT
    push_cast at hlt_sqrt
    linarith

/-- **Exact Case-D Quadratic Envelope (`caseD_quadratic_envelope_rat` — Theorem 4, branch (D1))**:
For all $D \ge 7$ and all $R, S \in \mathbb{Q}$ with $r_D \le R \le 1$, $S < \frac{4}{5}$, and
$5S^2 - 2(5 - R)S + (4 - R^2) \le 0$, $S / 2$ strictly exceeds $C_{\mathrm{BFT}} + \eta_D^\star$. -/
theorem caseD_quadratic_envelope_rat (D : ℕ) (hD : 7 ≤ D) {R S : ℚ}
    (hR_lo : rOneNbhd D ≤ R) (hR_hi : R ≤ 1)
    (hS_hi : S < 4 / 5) (hquad : caseDQuad R S ≤ 0) :
    ExceedsCBFTPlusRat (S / 2) (etaStar D) := by
  have hrpos : 0 < rOneNbhd D := by
    unfold rOneNbhd
    have hp : (0 : ℚ) < (totalSlotBound D : ℚ) := Nat.cast_pos.mpr (totalSlotBound_pos (by omega))
    positivity
  have hR_pos_strict : 0 < R := lt_of_lt_of_le hrpos hR_lo
  have hR_pos : 0 ≤ R := le_of_lt hR_pos_strict
  have heta_pos : 0 < etaStar D := etaStar_pos (by omega)
  have heta_le7 : etaStar D ≤ 103 / 1720320000 := by
    rw [← etaStar_seven]
    exact etaStar_anti (by decide) hD
  unfold caseDQuad at hquad
  -- Step 1: Universal lower bound S > 276393 / 500000 across all R ∈ [0, 1].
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
      have hfac1 : 0 ≤ s0 - S := by dsimp [s0]; linarith only [hle]
      have hfac2 : 0 ≤ 2 * (5 - R) - 5 * (S + s0) := by dsimp [s0]; linarith only [hle, hR_hi]
      linarith [mul_nonneg hfac1 hfac2]
    have hsum_id : 5 * s0 ^ 2 - 2 * (5 - R) * s0 + (4 - R ^ 2) =
        (5 * s0 ^ 2 - 10 * s0 + 4) + R * (2 * s0 - R) := by ring
    linarith only [hq_s0, hR_term, hdiff, hsum_id, hquad]
  -- Step 2: Split at R ≤ 1 / 50000 vs 1 / 50000 < R ≤ 1.
  by_cases hR_cut : R ≤ 1 / 50000
  · right
    have heta_eq : etaStar D = (309 / 2500 : ℚ) * rOneNbhd D := by
      unfold etaStar rOneNbhd; ring
    have heta_le_R : etaStar D ≤ (309 / 2500 : ℚ) * R := by
      rw [heta_eq]
      exact mul_le_mul_of_nonneg_left hR_lo (by norm_num)
    have hw_pos : 0 < 5 - 10 * (S / 2 - etaStar D) := by
      linarith only [hS_hi, heta_pos]
    refine ⟨hw_pos, ?_⟩
    have hid : (5 - 10 * (S / 2 - etaStar D)) ^ 2 - 5 =
        5 * (5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)) +
        (5 * R ^ 2 - 10 * R * S + 20 * etaStar D * (5 - 5 * S) + 100 * etaStar D ^ 2) := by ring
    have h5S_pos : 0 < 5 - 5 * S := by linarith only [hS_hi]
    have h5S_lt : 5 - 5 * S ≤ 5 - 5 * (276393 / 500000 : ℚ) := by linarith only [hS_gt_s0]
    have hterm1 : 20 * etaStar D * (5 - 5 * S) ≤
        20 * ((309 / 2500 : ℚ) * R) * (5 - 5 * (276393 / 500000 : ℚ)) := by
      have hm := mul_le_mul heta_le_R h5S_lt (le_of_lt h5S_pos) (by positivity)
      linarith only [hm]
    have hterm2 : 100 * etaStar D ^ 2 ≤ 100 * (309 / 2500 : ℚ) ^ 2 * R ^ 2 := by
      have hsq := pow_le_pow_left₀ (le_of_lt heta_pos) heta_le_R 2
      calc 100 * etaStar D ^ 2
          ≤ 100 * ((309 / 2500 : ℚ) * R) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 100 * (309 / 2500 : ℚ) ^ 2 * R ^ 2 := by ring
    have hRS_lt : 10 * R * (276393 / 500000 : ℚ) < 10 * R * S :=
      mul_lt_mul_of_pos_left hS_gt_s0 (by positivity)
    have hbr : (5 + 100 * (309 / 2500 : ℚ) ^ 2) * R -
        10 * (276393 / 500000 : ℚ) +
        20 * (309 / 2500 : ℚ) * (5 - 5 * (276393 / 500000 : ℚ)) < 0 := by
      linarith only [hR_cut]
    have hcoeff : R * ((5 + 100 * (309 / 2500 : ℚ) ^ 2) * R -
        10 * (276393 / 500000 : ℚ) +
        20 * (309 / 2500 : ℚ) * (5 - 5 * (276393 / 500000 : ℚ))) < 0 :=
      mul_neg_of_pos_of_neg hR_pos_strict hbr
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
      have h_end2 : 0 < 5 * s1 ^ 2 - 2 * (5 - 1) * s1 + (4 - 1 ^ 2) := by
        norm_num [s1]
      have h_conc : 0 < 5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2) := by
        have hid_r : 5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2) =
            (5 * s1 ^ 2 - 2 * (5 - (1 / 50000 : ℚ)) * s1 + (4 - (1 / 50000 : ℚ) ^ 2)) *
              ((1 - R) / (1 - (1 / 50000 : ℚ))) +
            (5 * s1 ^ 2 - 2 * (5 - 1) * s1 + (4 - 1 ^ 2)) *
              ((R - (1 / 50000 : ℚ)) / (1 - (1 / 50000 : ℚ))) +
            (R - (1 / 50000 : ℚ)) * (1 - R) := by ring
        have hw1 : 0 ≤ (1 - R) / (1 - (1 / 50000 : ℚ)) :=
          div_nonneg (by linarith only [hR_hi]) (by norm_num)
        have hw2 : 0 < (R - (1 / 50000 : ℚ)) / (1 - (1 / 50000 : ℚ)) :=
          div_pos (by linarith only [hR_gt_cut]) (by norm_num)
        have hw3 : 0 ≤ (R - (1 / 50000 : ℚ)) * (1 - R) :=
          mul_nonneg (by linarith only [hR_gt_cut]) (by linarith only [hR_hi])
        have hp1 := mul_nonneg (le_of_lt h_end1) hw1
        have hp2 := mul_pos h_end2 hw2
        rw [hid_r]
        exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hp1 hp2) hw3
      have hdiff : 5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2) ≤
          5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2) := by
        have hid_s : (5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)) -
            (5 * s1 ^ 2 - 2 * (5 - R) * s1 + (4 - R ^ 2)) =
            (s1 - S) * (2 * (5 - R) - 5 * (S + s1)) := by ring
        have hf1 : 0 ≤ s1 - S := by linarith only [hle]
        have hf2 : 0 ≤ 2 * (5 - R) - 5 * (S + s1) := by dsimp [s1] at hle ⊢; linarith only [hle, hR_hi]
        have hm := mul_nonneg hf1 hf2
        linarith only [hid_s, hm]
      linarith only [h_conc, hdiff, hquad]
    have hw_pos : 0 < 5 - 10 * (S / 2 - etaStar D) := by linarith only [hS_hi, heta_pos]
    have hw_lt : 5 - 10 * (S / 2 - etaStar D) < sqrt5Lo := by
      unfold sqrt5Lo; dsimp [s1] at hS_gt_s1
      linarith only [hS_gt_s1, heta_le7]
    have hsq_lo : sqrt5Lo ^ 2 < 5 := by unfold sqrt5Lo; norm_num
    have hpow_lt : (5 - 10 * (S / 2 - etaStar D)) ^ 2 < sqrt5Lo ^ 2 :=
      pow_lt_pow_left₀ hw_lt (le_of_lt hw_pos) (by decide)
    exact ⟨hw_pos, lt_trans hpow_lt hsq_lo⟩

/-- Real corollary of `caseD_quadratic_envelope_rat` (Theorem 4, branch (D1)): under the same
hypotheses on $D$, $R$ and $S$, $C_{\mathrm{BFT}} + \eta_D^\star < S / 2$. -/
theorem caseD_quadratic_envelope (D : ℕ) (hD : 7 ≤ D) {R S : ℚ}
    (hR_lo : rOneNbhd D ≤ R) (hR_hi : R ≤ 1)
    (hS_hi : S < 4 / 5) (hquad : caseDQuad R S ≤ 0) :
    cBFT + (etaStar D : ℝ) < (S : ℝ) / 2 := by
  have heta_small : etaStar D ≤ 1 / 100 := by
    have h7 : etaStar D ≤ etaStar 7 := etaStar_anti (by decide) hD
    rw [etaStar_seven] at h7
    linarith
  have hr := exceedsCBFTPlusRat_imp_real
    (caseD_quadratic_envelope_rat D hD hR_lo hR_hi hS_hi hquad) heta_small
  simpa using hr

/-- Exact $D = 2$ Case-D quadratic envelope: $C_{\mathrm{BFT}} + \frac{3}{25} r_2 < S / 2$ at $r_2 = \frac{1}{8}$. -/
theorem caseD_d2_envelope_rat :
    0 < caseDQuad (1 / 8) (2 * cBFTHi + 2 * (3 / 25) * (1 / 8)) ∧
    2 * cBFTHi + 2 * (3 / 25) * (1 / 8) < 4 / 5 := by
  unfold caseDQuad cBFTHi sqrt5Lo
  norm_num

/-- Exact $D = 7$ Case-D bridge-rigid root check (`a = 3 / 10`, `a - (1 - a)(1 - 3a)/(1 - 2a) = 1 / 8`). -/
theorem caseD_d7_rigid_exact_root :
    let a : ℚ := 3 / 10
    a - (1 - a) * (1 - 3 * a) / (1 - 2 * a) = 1 / 8 ∧ cBFTHi + etaStar 7 < a := by
  rw [etaStar_seven]
  unfold cBFTHi sqrt5Lo
  norm_num

/-- Five scalar BFT/ACPP balance branches paired with parameter $D$ (Cases A, B, C, Case D
non-rigid with $r_D \le R \le 1$, and Case D rigid with $1 / (D + 1) \le M$). On finite posets
with $\pi(P) \le D$, supplying one of these branches when $\delta(P) < 1 / 3$ is handled
conditionally by `acpp_small_range_poset_bridge` under `ACPPExtremalTripleHyp P` (the reduction
to a maximizing non-singleton component of the incomparability graph is not formalized in Lean). -/
inductive Theorem11Case (D : ℕ) (δ : ℝ) : Prop where
  | caseA (h : (1 : ℝ) / 3 ≤ δ)
  | caseB (h : (1 : ℝ) / 3 ≤ δ)
  | caseC (h : (67 : ℝ) / 242 ≤ δ)
  | caseD_nonrigid (R S : ℚ) (hR_lo : rOneNbhd D ≤ R) (hR_hi : R ≤ 1)
      (hS_hi : S < 4 / 5) (hquad : caseDQuad R S ≤ 0) (hδ : (S : ℝ) / 2 ≤ δ)
  | caseD_rigid (M : ℚ) (hM : (1 : ℚ) / (D + 1 : ℚ) ≤ M) (hδ : cBFT + (M : ℝ) / 6 ≤ δ)

/-- **Theorem 4 Scalar Five-Branch Envelope (`acpp_sharpened_eta_bound`)**:
For every $D \ge 7$ and every real $\delta$ satisfying the scalar premise `Theorem11Case D δ`
(Cases A, B, C, Case D non-rigid, or Case D rigid), proves $\frac{5 - \sqrt{5}}{10} + \eta_D^\star < \delta$.
For the conditional finite-poset application under $\pi(P) \le D$ and
`1 / 3 ≤ posetBalance P ∨ ACPPExtremalTripleHyp P`, see `acpp_small_range_poset_bridge`. -/
theorem acpp_sharpened_eta_bound (D : ℕ) (hD : 7 ≤ D) (δ : ℝ)
    (hbranch : Theorem11Case D δ) :
    cBFT + (etaStar D : ℝ) < δ := by
  have hc_hi : cBFT < (cBFTHi : ℝ) := cBFT_rat_bracket.2
  have hc_num : (cBFTHi : ℝ) < (2764 / 10000 : ℝ) := by unfold cBFTHi sqrt5Lo; norm_num
  have heta7_le : (etaStar D : ℝ) ≤ (103 / 1720320000 : ℝ) := by
    have hq : etaStar D ≤ 103 / 1720320000 := by
      rw [← etaStar_seven]
      exact etaStar_anti (by decide) hD
    have h1 : (etaStar D : ℝ) ≤ ((103 / 1720320000 : ℚ) : ℝ) := Rat.cast_mono hq
    push_cast at h1
    exact h1
  rcases hbranch with hA | hB | hC | ⟨R, S, hR_lo, hR_hi, hS_hi, hquad, hδ⟩ | ⟨M, hM, hδ⟩
  · linarith
  · linarith
  · linarith
  · exact lt_of_lt_of_le (caseD_quadratic_envelope D hD hR_lo hR_hi hS_hi hquad) hδ
  · -- Rigid branch: etaStar D < 1 / (6 * (D + 1)) for all D ≥ 7!
    have hslot_gt : 6 * 309 * (D + 1) < 2500 * totalSlotBound D := by
      have hpow : 1 ≤ (D + 1) ^ (D - 2) := Nat.one_le_pow _ _ (by omega)
      have hbase : 6 * 309 * (D + 1) < 2500 * (D * (D + 2)) := by nlinarith
      unfold totalSlotBound
      calc 6 * 309 * (D + 1)
          < 2500 * (D * (D + 2)) := hbase
        _ = 2500 * (D * (D + 2)) * 1 := by ring
        _ ≤ 2500 * (D * (D + 2)) * (D + 1) ^ (D - 2) := Nat.mul_le_mul_left _ hpow
        _ = 2500 * (D * (D + 2) * (D + 1) ^ (D - 2)) := by ring
    have heta_lt_rigid : etaStar D < (1 : ℚ) / (6 * (D + 1 : ℚ)) := by
      unfold etaStar
      have hp1 : (0 : ℚ) < 2500 * (totalSlotBound D : ℚ) := by
        have := totalSlotBound_pos (by omega : 1 ≤ D)
        positivity
      have hp2 : (0 : ℚ) < 6 * (D + 1 : ℚ) := by positivity
      rw [div_lt_div_iff₀ hp1 hp2]
      have hcast : ((6 * 309 * (D + 1) : ℕ) : ℚ) < ((2500 * totalSlotBound D : ℕ) : ℚ) :=
        Nat.cast_lt.mpr hslot_gt
      push_cast at hcast
      linarith
    have heta_lt_M : (etaStar D : ℝ) < (M : ℝ) / 6 := by
      have hdiv : (1 : ℚ) / (6 * (D + 1 : ℚ)) = ((1 : ℚ) / (D + 1 : ℚ)) / 6 := by
        rw [div_div, mul_comm]
      rw [hdiv] at heta_lt_rigid
      have hq : etaStar D < M / 6 := by linarith
      have h1 : (etaStar D : ℝ) < ((M / 6 : ℚ) : ℝ) := Rat.cast_strictMono hq
      push_cast at h1
      exact h1
    linarith

end Theorem11Envelope

section Theorem12Barriers

/-- Explicit large-width threshold $K_{1/3} = 7{,}071{,}323{,}883{,}878$ (Corollary 6(2)):
under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, `cor6_large_width_one_third` proves
$w(P) > K_{1/3} \implies \delta(P) > \frac{1}{3}$. -/
def K_one_third : ℕ := 7071323883878

/-- Explicit large-width BFT threshold $K_{\mathrm{BFT}} = 133{,}588{,}924{,}745$ (Corollary 6(2)):
under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, `cor6_large_width_bft` proves
$w(P) > K_{\mathrm{BFT}} \implies \delta(P) > C_{\mathrm{BFT}} + \frac{1}{700}$. -/
def K_BFT : ℕ := 133588924745

/-- Certified 15-digit rational lower and upper bounds on $\sqrt{3}$. -/
def sqrt3Lo : ℚ := 1732050807568877 / 1000000000000000
def sqrt3Hi : ℚ := 1732050807568878 / 1000000000000000

/-- Alternating Leibniz brackets $\sum_{m=0}^9 \frac{(-1)^m}{m!} < e^{-1} < \sum_{m=0}^{10} \frac{(-1)^m}{m!}$. -/
def invELo : ℚ := 16687 / 45360
def invEHi : ℚ := 16481 / 44800

theorem sqrt3_rat_bracket :
    (sqrt3Lo : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (sqrt3Hi : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by unfold sqrt3Lo; norm_num)]
    unfold sqrt3Lo; norm_num
  · have hpos : (0 : ℝ) ≤ (sqrt3Hi : ℝ) := by unfold sqrt3Hi; norm_num
    rw [← Real.sqrt_sq hpos]
    apply Real.sqrt_lt_sqrt (by norm_num)
    unfold sqrt3Hi; norm_num

/-- Exact `ℝ` ceiling characterization of $K_{1/3} = \lceil \frac{2\sqrt{3}}{17/500} (19/7)^{25} \rceil$
and $K_{\mathrm{BFT}} = \lceil \frac{2\sqrt{3}}{9/100} (19/7)^{22} \rceil$. -/
theorem K_thresholds_exact_ceil :
    ((K_one_third - 1 : ℕ) : ℝ) < 2 * Real.sqrt 3 * (19 / 7 : ℝ) ^ 25 / (17 / 500 : ℝ) ∧
    2 * Real.sqrt 3 * (19 / 7 : ℝ) ^ 25 / (17 / 500 : ℝ) ≤ (K_one_third : ℝ) ∧
    ((K_BFT - 1 : ℕ) : ℝ) < 2 * Real.sqrt 3 * (19 / 7 : ℝ) ^ 22 / (9 / 100 : ℝ) ∧
    2 * Real.sqrt 3 * (19 / 7 : ℝ) ^ 22 / (9 / 100 : ℝ) ≤ (K_BFT : ℝ) := by
  rcases sqrt3_rat_bracket with ⟨hlo, hhi⟩
  have h1_lo : ((K_one_third - 1 : ℕ) : ℚ) < 2 * sqrt3Lo * (19 / 7 : ℚ) ^ 25 / (17 / 500 : ℚ) := by
    unfold K_one_third sqrt3Lo; norm_num
  have h1_hi : 2 * sqrt3Hi * (19 / 7 : ℚ) ^ 25 / (17 / 500 : ℚ) ≤ (K_one_third : ℚ) := by
    unfold K_one_third sqrt3Hi; norm_num
  have h2_lo : ((K_BFT - 1 : ℕ) : ℚ) < 2 * sqrt3Lo * (19 / 7 : ℚ) ^ 22 / (9 / 100 : ℚ) := by
    unfold K_BFT sqrt3Lo; norm_num
  have h2_hi : 2 * sqrt3Hi * (19 / 7 : ℚ) ^ 22 / (9 / 100 : ℚ) ≤ (K_BFT : ℚ) := by
    unfold K_BFT sqrt3Hi; norm_num
  have h1_lo_r : ((K_one_third - 1 : ℕ) : ℝ) < 2 * (sqrt3Lo : ℝ) * (19 / 7 : ℝ) ^ 25 / (17 / 500 : ℝ) := by
    have h : (((K_one_third - 1 : ℕ) : ℚ) : ℝ) < ((2 * sqrt3Lo * (19 / 7 : ℚ) ^ 25 / (17 / 500 : ℚ) : ℚ) : ℝ) :=
      Rat.cast_strictMono h1_lo
    push_cast at h; exact h
  have h1_hi_r : 2 * (sqrt3Hi : ℝ) * (19 / 7 : ℝ) ^ 25 / (17 / 500 : ℝ) ≤ (K_one_third : ℝ) := by
    have h : ((2 * sqrt3Hi * (19 / 7 : ℚ) ^ 25 / (17 / 500 : ℚ) : ℚ) : ℝ) ≤ ((K_one_third : ℚ) : ℝ) :=
      Rat.cast_mono h1_hi
    push_cast at h; exact h
  have h2_lo_r : ((K_BFT - 1 : ℕ) : ℝ) < 2 * (sqrt3Lo : ℝ) * (19 / 7 : ℝ) ^ 22 / (9 / 100 : ℝ) := by
    have h : (((K_BFT - 1 : ℕ) : ℚ) : ℝ) < ((2 * sqrt3Lo * (19 / 7 : ℚ) ^ 22 / (9 / 100 : ℚ) : ℚ) : ℝ) :=
      Rat.cast_strictMono h2_lo
    push_cast at h; exact h
  have h2_hi_r : 2 * (sqrt3Hi : ℝ) * (19 / 7 : ℝ) ^ 22 / (9 / 100 : ℝ) ≤ (K_BFT : ℝ) := by
    have h : ((2 * sqrt3Hi * (19 / 7 : ℚ) ^ 22 / (9 / 100 : ℚ) : ℚ) : ℝ) ≤ ((K_BFT : ℚ) : ℝ) :=
      Rat.cast_mono h2_hi
    push_cast at h; exact h
  have hp25 : (0 : ℝ) < (19 / 7 : ℝ) ^ 25 := by positivity
  have hp22 : (0 : ℝ) < (19 / 7 : ℝ) ^ 22 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_trans h1_lo_r (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hp25) (by norm_num))
  · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hp25)) (by norm_num)) h1_hi_r
  · exact lt_trans h2_lo_r (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hp22) (by norm_num))
  · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hp22)) (by norm_num)) h2_hi_r

/-- Certified rational canopy verification for $\tau = \frac{17}{500}, b = 25$ and
$\tau = \frac{9}{100}, b = 22$. -/
theorem large_width_canopy_certificates :
    (1 / 3 : ℚ) < invELo - 17 / 500 ∧
    cBFTHi + 1 / 700 < invELo - 9 / 100 ∧
    44 * 25 * (1 / invELo) / ((17 / 500 : ℚ) ^ 3 * (19 / 7 : ℚ) ^ 75) <
      (17 / 500 : ℚ) ^ 2 / (4 + (17 / 500 : ℚ) ^ 2) ∧
    1600 * 25 ^ 2 * sqrt3Hi / ((17 / 500 : ℚ) ^ 2 * (19 / 7 : ℚ) ^ 25) < 17 / 500 ∧
    44 * 22 * (1 / invELo) / ((9 / 100 : ℚ) ^ 3 * (19 / 7 : ℚ) ^ 66) <
      (9 / 100 : ℚ) ^ 2 / (4 + (9 / 100 : ℚ) ^ 2) ∧
    1600 * 22 ^ 2 * sqrt3Hi / ((9 / 100 : ℚ) ^ 2 * (19 / 7 : ℚ) ^ 22) < 9 / 100 := by
  unfold invELo cBFTHi sqrt5Lo sqrt3Hi
  norm_num

/-- **Per-Element Log-Concave Variance Bound (Corollary 6(3) / `AK25b` quantitative variance)**:
For any $0 < \varepsilon_1 \le q \le 1$ and any rational $r_0 \ge 0$ satisfying
$r_0 \le \frac{2}{q} + 1$ (in particular, $r_0 = \lceil 2 / q \rceil$),
$r_0^2 + 22 q r_0^3 \le 67 r_0^2 \le \frac{603}{q^2} \le \frac{603}{\varepsilon_1^2}$. -/
theorem log_concave_variance_bound {q ε₁ r₀ : ℚ}
    (hε : 0 < ε₁) (hq_lo : ε₁ ≤ q) (hq_hi : q ≤ 1)
    (hr_pos : 0 ≤ r₀) (hr_ceil : r₀ ≤ 2 / q + 1) :
    r₀ ^ 2 + 22 * q * r₀ ^ 3 ≤ 67 * r₀ ^ 2 ∧
    67 * r₀ ^ 2 ≤ 603 / q ^ 2 ∧
    603 / q ^ 2 ≤ 603 / ε₁ ^ 2 := by
  have hq_pos : 0 < q := lt_of_lt_of_le hε hq_lo
  have hqr : q * r₀ ≤ 3 := by
    have hmul : q * r₀ ≤ q * (2 / q + 1) := mul_le_mul_of_nonneg_left hr_ceil (le_of_lt hq_pos)
    have hsimp : q * (2 / q + 1) = 2 + q := by field_simp
    linarith
  have h1 : r₀ ^ 2 + 22 * q * r₀ ^ 3 ≤ 67 * r₀ ^ 2 := by
    have : 22 * (q * r₀) * r₀ ^ 2 ≤ 66 * r₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r₀)
    linarith
  have h2 : 67 * r₀ ^ 2 ≤ 603 / q ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hq_pos)]
    have hqr_nn : 0 ≤ q * r₀ := mul_nonneg (le_of_lt hq_pos) hr_pos
    have hsq : r₀ ^ 2 * q ^ 2 ≤ 9 := by
      calc r₀ ^ 2 * q ^ 2 = (q * r₀) ^ 2 := by ring
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ hqr_nn hqr 2
        _ = 9 := by norm_num
    linarith
  have h3 : 603 / q ^ 2 ≤ 603 / ε₁ ^ 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hε)
    exact pow_le_pow_left₀ (le_of_lt hε) hq_lo 2
  exact ⟨h1, h2, h3⟩

/-- Discrete variance threshold check (`AK25b` Theorem 3.2): $288 \times 2(4 \cdot 603 + 4) < 1680^2$. -/
theorem discrete_variance_threshold_check :
    288 * (2 * (4 * 603 + 4)) < 1680 ^ 2 := by
  norm_num

/-- Quantitative `AK25b` range-bound parameters as functions of $E = \lceil 1680 / \varepsilon_1 \rceil$. -/
def akKBL2 (E : ℕ) : ℕ := 256 * E ^ 2
def akS0 (E : ℕ) : ℕ := 2 * E + 1
def akK0 (E : ℕ) : ℕ := Nat.clog 2 (16 * akS0 E * E)
def akD (E : ℕ) : ℕ := akS0 E * akK0 E
def akC (E : ℕ) : ℕ := 6000 * (4 * akKBL2 E + 5) * akD E
def akTUpper (E : ℕ) : ℕ := 2 + (4 * akKBL2 E + 5) * Nat.clog 2 (18000 * E)
def akKML (E : ℕ) : ℕ := 1280 * E * akC E * akTUpper E
def akRangeL (E : ℕ) : ℕ := 16 * (akKML E) ^ 2

/-- Symbolic polynomial upper bound on `akRangeL E` whenever $1 \le E \le 2^m$ and $15 \le m$. -/
theorem akRangeL_le_pow_mul (E m : ℕ) (hE_pos : 1 ≤ E) (hE_le : E ≤ 2 ^ m) (hm : 15 ≤ m) :
    akRangeL E ≤ 2 ^ 108 * E ^ 12 * m ^ 4 := by
  have hkbl : 4 * akKBL2 E + 5 ≤ 2 ^ 11 * E ^ 2 := by
    unfold akKBL2
    have hE2 : 1 ≤ E ^ 2 := Nat.one_le_pow _ _ hE_pos
    nlinarith
  have hs0 : akS0 E ≤ 4 * E := by unfold akS0; omega
  have h16 : 16 * akS0 E * E ≤ 2 ^ (2 * m + 6) := by
    calc 16 * akS0 E * E ≤ 16 * (4 * E) * E := by nlinarith
      _ = 2 ^ 6 * E ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE_le 2)
      _ = 2 ^ (2 * m + 6) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hk0 : akK0 E ≤ 3 * m := by
    unfold akK0
    have hc : Nat.clog 2 (16 * akS0 E * E) ≤ 2 * m + 6 :=
      Nat.clog_le_of_le_pow h16
    omega
  have h18000 : 18000 * E ≤ 2 ^ (m + 15) := by
    have h18 : 18000 ≤ 2 ^ 15 := by norm_num
    calc 18000 * E ≤ 2 ^ 15 * 2 ^ m := Nat.mul_le_mul h18 hE_le
      _ = 2 ^ (m + 15) := by rw [← pow_add]; ring_nf
  have hclog18 : Nat.clog 2 (18000 * E) ≤ 2 * m := by
    have hc : Nat.clog 2 (18000 * E) ≤ m + 15 := Nat.clog_le_of_le_pow h18000
    omega
  have hd : akD E ≤ 12 * E * m := by
    unfold akD
    calc akS0 E * akK0 E ≤ (4 * E) * (3 * m) := Nat.mul_le_mul hs0 hk0
      _ = 12 * E * m := by ring
  have hc_ak : akC E ≤ 2 ^ 28 * E ^ 3 * m := by
    unfold akC
    have h6000 : 6000 * 2 ^ 11 * 12 ≤ 2 ^ 28 := by norm_num
    calc 6000 * (4 * akKBL2 E + 5) * akD E
        ≤ 6000 * (2 ^ 11 * E ^ 2) * (12 * E * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6000 hkbl) hd
      _ = (6000 * 2 ^ 11 * 12) * (E ^ 3 * m) := by ring
      _ ≤ 2 ^ 28 * (E ^ 3 * m) := Nat.mul_le_mul_right _ h6000
      _ = 2 ^ 28 * E ^ 3 * m := by ring
  have ht_ak : akTUpper E ≤ 2 ^ 13 * E ^ 2 * m := by
    unfold akTUpper
    have hprod : (4 * akKBL2 E + 5) * Nat.clog 2 (18000 * E) ≤
        (2 ^ 11 * E ^ 2) * (2 * m) := Nat.mul_le_mul hkbl hclog18
    have h1 : 1 ≤ E ^ 2 * m := Nat.mul_pos (Nat.one_le_pow _ _ hE_pos) (by omega)
    have hnum : 2 + 2 ^ 11 * 2 ≤ 2 ^ 13 := by norm_num
    calc 2 + (4 * akKBL2 E + 5) * Nat.clog 2 (18000 * E)
        ≤ 2 * (E ^ 2 * m) + (2 ^ 11 * E ^ 2) * (2 * m) := by nlinarith
      _ = (2 + 2 ^ 11 * 2) * (E ^ 2 * m) := by ring
      _ ≤ 2 ^ 13 * (E ^ 2 * m) := Nat.mul_le_mul_right _ hnum
      _ = 2 ^ 13 * E ^ 2 * m := by ring
  have hkml : akKML E ≤ 2 ^ 52 * E ^ 6 * m ^ 2 := by
    unfold akKML
    have h1280 : 1280 * 2 ^ 28 * 2 ^ 13 ≤ 2 ^ 52 := by norm_num
    calc 1280 * E * akC E * akTUpper E
        ≤ 1280 * E * (2 ^ 28 * E ^ 3 * m) * (2 ^ 13 * E ^ 2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (1280 * E) hc_ak) ht_ak
      _ = (1280 * 2 ^ 28 * 2 ^ 13) * (E ^ 6 * m ^ 2) := by ring
      _ ≤ 2 ^ 52 * (E ^ 6 * m ^ 2) := Nat.mul_le_mul_right _ h1280
      _ = 2 ^ 52 * E ^ 6 * m ^ 2 := by ring
  unfold akRangeL
  calc 16 * (akKML E) ^ 2
      ≤ 16 * (2 ^ 52 * E ^ 6 * m ^ 2) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hkml 2)
    _ = 2 ^ 108 * E ^ 12 * m ^ 4 := by ring

/-- Symbolic lower bound $E^{12} < \text{akRangeL } E$ for all $E \ge 1$. -/
theorem pow_twelve_lt_akRangeL (E : ℕ) (hE : 1 ≤ E) :
    E ^ 12 < akRangeL E := by
  have hk0 : 1 ≤ akK0 E := by
    unfold akK0 akS0
    have hgt1 : 1 < 16 * (2 * E + 1) * E := by nlinarith
    exact Nat.clog_pos (by decide) hgt1
  have hd : E ≤ akD E := by
    unfold akD akS0
    calc E ≤ 2 * E + 1 := by omega
      _ ≤ (2 * E + 1) * akK0 E := Nat.le_mul_of_pos_right _ hk0
  have hc : E ^ 3 ≤ akC E := by
    unfold akC akKBL2
    have h1 : E ^ 2 ≤ 4 * (256 * E ^ 2) + 5 := by nlinarith
    calc E ^ 3 = E ^ 2 * E := by ring
      _ ≤ (4 * (256 * E ^ 2) + 5) * akD E := Nat.mul_le_mul h1 hd
      _ ≤ 6000 * (4 * (256 * E ^ 2) + 5) * akD E := by nlinarith
  have ht : E ^ 2 ≤ akTUpper E := by
    unfold akTUpper akKBL2
    have hclog : 1 ≤ Nat.clog 2 (18000 * E) :=
      Nat.clog_pos (by decide) (by omega)
    have h1 : E ^ 2 ≤ 4 * (256 * E ^ 2) + 5 := by nlinarith
    have h2 : E ^ 2 ≤ (4 * (256 * E ^ 2) + 5) * Nat.clog 2 (18000 * E) :=
      le_trans h1 (Nat.le_mul_of_pos_right _ hclog)
    omega
  have hkml : E ^ 6 ≤ akKML E := by
    unfold akKML
    calc E ^ 6 = E * E ^ 3 * E ^ 2 := by ring
      _ ≤ E * akC E * akTUpper E :=
          Nat.mul_le_mul (Nat.mul_le_mul_left E hc) ht
      _ ≤ 1280 * E * akC E * akTUpper E := by
          have h1280 : E ≤ 1280 * E := by omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1280)
  unfold akRangeL
  have hpos : 0 < E ^ 12 := pow_pos (by omega) 12
  have hsq : E ^ 12 ≤ (akKML E) ^ 2 := by
    calc E ^ 12 = (E ^ 6) ^ 2 := by ring
      _ ≤ (akKML E) ^ 2 := Nat.pow_le_pow_left hkml 2
  omega

/-- Parametric `AK25b` step count $E_{1/3}(K_2) = 1680 \cdot 3^{K_2}$ before substituting $K_2 = K_{1/3}^2$. -/
noncomputable def E_one_third_at (K2 : ℕ) : ℕ := 1680 * 3 ^ K2

/-- Explicit `AK25b` parameters $E_{1/3} = 1680 \cdot 3^{K_{1/3}^2}$ and $L_{1/3} = \text{akRangeL } E_{1/3}$. -/
noncomputable def E_one_third : ℕ := E_one_third_at (K_one_third ^ 2)
noncomputable def L_one_third : ℕ := akRangeL E_one_third

private theorem L_one_third_lt_pow_aux (K2 : ℕ)
    (hK2_lo : 1000 ≤ K2) (hm_lt : 2 * K2 + 11 < 2 ^ 88) :
    akRangeL (E_one_third_at K2) < 3 ^ (13 * K2) := by
  unfold E_one_third_at
  let m := 2 * K2 + 11
  have hE_pos : 1 ≤ 1680 * 3 ^ K2 := by
    have : 1 ≤ 3 ^ K2 := Nat.one_le_pow _ _ (by decide)
    omega
  have hE_le : 1680 * 3 ^ K2 ≤ 2 ^ m := by
    have h1680 : 1680 ≤ 2 ^ 11 := by norm_num
    have h34 : 3 ^ K2 ≤ 4 ^ K2 := Nat.pow_le_pow_left (by decide) K2
    calc 1680 * 3 ^ K2 ≤ 2 ^ 11 * 4 ^ K2 := Nat.mul_le_mul h1680 h34
      _ = 2 ^ m := by
          dsimp [m]
          rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add]
          congr 1; ring
  have hmain := akRangeL_le_pow_mul (1680 * 3 ^ K2) m hE_pos hE_le (by dsimp [m]; omega)
  have hm4_lt : m ^ 4 < 2 ^ 352 := by
    calc m ^ 4 < (2 ^ 88) ^ 4 := Nat.pow_lt_pow_left hm_lt (by decide)
      _ = 2 ^ 352 := by rw [← pow_mul]
  have hE12 : (1680 * 3 ^ K2) ^ 12 = 1680 ^ 12 * 3 ^ (12 * K2) := by
    rw [mul_pow, ← pow_mul, mul_comm K2 12]
  have hpref : 2 ^ 108 * 1680 ^ 12 * 2 ^ 352 < 3 ^ K2 := by
    have hhalf : 2 ^ 54 * 1680 ^ 6 * 2 ^ 176 < 3 ^ 250 := by norm_num
    have hle250 : 3 ^ 250 ≤ 3 ^ (K2 / 2) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    have hsq := Nat.pow_lt_pow_left (lt_of_lt_of_le hhalf hle250) (by decide : 2 ≠ 0)
    have hlhs : (2 ^ 54 * 1680 ^ 6 * 2 ^ 176) ^ 2 = 2 ^ 108 * 1680 ^ 12 * 2 ^ 352 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [hlhs, ← pow_mul] at hsq
    exact lt_of_lt_of_le hsq (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.div_mul_le_self K2 2))
  calc akRangeL (1680 * 3 ^ K2)
      ≤ 2 ^ 108 * (1680 * 3 ^ K2) ^ 12 * m ^ 4 := hmain
    _ = (2 ^ 108 * 1680 ^ 12 * m ^ 4) * 3 ^ (12 * K2) := by rw [hE12]; ring
    _ < (2 ^ 108 * 1680 ^ 12 * 2 ^ 352) * 3 ^ (12 * K2) := by
        apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by decide) _)
        apply Nat.mul_lt_mul_of_pos_left hm4_lt (by positivity)
    _ < 3 ^ K2 * 3 ^ (12 * K2) :=
        Nat.mul_lt_mul_of_pos_right hpref (pow_pos (by decide) _)
    _ = 3 ^ (13 * K2) := by rw [← pow_add]; congr 1; ring

/-- **Proposition 5 / Corollary 6(3) Large-Range $\frac{1}{3}$ Barrier Bound**:
$L_{1/3} < 3^{13 K_{1/3}^2}$ and $13 K_{1/3}^2 < 6.51 \times 10^{26}$. -/
theorem L_one_third_lt_pow :
    L_one_third < 3 ^ (13 * K_one_third ^ 2) ∧
    13 * K_one_third ^ 2 < 651 * 10 ^ 24 :=
  ⟨L_one_third_lt_pow_aux (K_one_third ^ 2)
      (by unfold K_one_third; norm_num)
      (by unfold K_one_third; norm_num),
   by unfold K_one_third; norm_num⟩

/-- Parametric `AK25b` step count $E_{\mathrm{BFT}}(K_2) = \lceil 1680 (9/4)^{K_2} \rceil$ before substituting $K_2 = K_{\mathrm{BFT}}^2$. -/
noncomputable def E_BFT_at (K2 : ℕ) : ℕ :=
  (1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2

/-- Explicit `AK25b` parameters $E_{\mathrm{BFT}} = \lceil 1680 (9/4)^{K_{\mathrm{BFT}}^2} \rceil$ and
$L_{\mathrm{BFT}} = \text{akRangeL } E_{\mathrm{BFT}}$. -/
noncomputable def E_BFT : ℕ := E_BFT_at (K_BFT ^ 2)
noncomputable def L_BFT : ℕ := akRangeL E_BFT

private theorem L_BFT_tower_bounds_aux (K2 e77 e78 : ℕ)
    (h14_raw : e77 < 14 * K2) (h16_raw : 16 * K2 < e78)
    (hm_raw : 2 * K2 + 11 < 2 ^ 76) (hK2_raw : 600 < K2) :
    2 ^ e77 < 2 ^ (14 * K2) ∧
    2 ^ (14 * K2) < akRangeL (E_BFT_at K2) ∧
    akRangeL (E_BFT_at K2) < 2 ^ (16 * K2) ∧
    2 ^ (16 * K2) < 2 ^ e78 := by
  let E := E_BFT_at K2
  have hpow77 : 2 ^ e77 < 2 ^ (14 * K2) := Nat.pow_lt_pow_right (by decide) h14_raw
  have hpow78 : 2 ^ (16 * K2) < 2 ^ e78 := Nat.pow_lt_pow_right (by decide) h16_raw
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
    by_contra h0
    have hz : E = 0 := by omega
    rw [hz, mul_zero] at hE_mul_lo
    omega
  have hL_gt_E12 : E ^ 12 < akRangeL E := pow_twelve_lt_akRangeL E hE_pos
  have hE12_gt : 2 ^ (14 * K2) < E ^ 12 := by
    have h9_12 : 2 ^ 38 ≤ 9 ^ 12 := by norm_num
    have hpow_9 : (2 ^ 38) ^ K2 ≤ (9 ^ 12) ^ K2 := Nat.pow_le_pow_left h9_12 K2
    have hlt12 : (9 ^ K2) ^ 12 < (4 ^ K2 * E) ^ 12 :=
      Nat.pow_lt_pow_left hE_mul_lo (by decide)
    have lhs_eq : (2 ^ 38) ^ K2 = (4 ^ K2) ^ 12 * 2 ^ (14 * K2) := by
      have h4 : (4 ^ K2) ^ 12 = 2 ^ (24 * K2) := by
        calc (4 ^ K2) ^ 12 = ((2 ^ 2) ^ K2) ^ 12 := by rfl
          _ = 2 ^ (24 * K2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [h4, ← pow_add, ← pow_mul]
      congr 1; ring
    have rhs_eq : (9 ^ 12) ^ K2 = (9 ^ K2) ^ 12 := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [lhs_eq, rhs_eq] at hpow_9
    rw [mul_pow] at hlt12
    have hcomb : (4 ^ K2) ^ 12 * 2 ^ (14 * K2) < (4 ^ K2) ^ 12 * E ^ 12 :=
      lt_of_le_of_lt hpow_9 hlt12
    exact (Nat.mul_lt_mul_left (pow_pos h4pos 12)).mp hcomb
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
      rw [h4, h16, ← pow_add, ← pow_add]
      dsimp [m]; congr 1; ring
    have hle : 4 ^ K2 * E ≤ 4 ^ K2 * 2 ^ m := by
      calc 4 ^ K2 * E ≤ 2 ^ 11 * 9 ^ K2 := hE_mul_hi
        _ ≤ 2 ^ 11 * 16 ^ K2 := Nat.mul_le_mul_left _ h9_le_16
        _ = 4 ^ K2 * 2 ^ m := h16_eq
    exact Nat.le_of_mul_le_mul_left hle h4pos
  have hE12_hi : E ^ 12 ≤ 2 ^ (15 * K2 + 132) := by
    have h9_12_hi : 9 ^ 12 ≤ 2 ^ 39 := by norm_num
    have hpow12 : (4 ^ K2 * E) ^ 12 ≤ (2 ^ 11 * 9 ^ K2) ^ 12 :=
      Nat.pow_le_pow_left hE_mul_hi 12
    have hrhs : (2 ^ 11 * 9 ^ K2) ^ 12 ≤ (4 ^ K2) ^ 12 * 2 ^ (15 * K2 + 132) := by
      calc (2 ^ 11 * 9 ^ K2) ^ 12
          = 2 ^ 132 * (9 ^ 12) ^ K2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm K2 12]
        _ ≤ 2 ^ 132 * (2 ^ 39) ^ K2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h9_12_hi K2)
        _ = (4 ^ K2) ^ 12 * 2 ^ (15 * K2 + 132) := by
            have h4 : (4 ^ K2) ^ 12 = 2 ^ (24 * K2) := by
              rw [show 4 = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
            rw [h4, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [mul_pow] at hpow12
    exact Nat.le_of_mul_le_mul_left (le_trans hpow12 hrhs) (pow_pos h4pos 12)
  have hm4_lt : m ^ 4 < 2 ^ 304 := by
    calc m ^ 4 < (2 ^ 76) ^ 4 := Nat.pow_lt_pow_left hm_raw (by decide)
      _ = 2 ^ 304 := by rw [← pow_mul]
  have hL_lt : akRangeL E < 2 ^ (16 * K2) := by
    have hmain := akRangeL_le_pow_mul E m hE_pos hE_le_2m (by dsimp [m]; omega)
    calc akRangeL E
        ≤ 2 ^ 108 * E ^ 12 * m ^ 4 := hmain
      _ ≤ 2 ^ 108 * 2 ^ (15 * K2 + 132) * m ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hE12_hi)
      _ < 2 ^ 108 * 2 ^ (15 * K2 + 132) * 2 ^ 304 :=
          Nat.mul_lt_mul_of_pos_left hm4_lt (by positivity)
      _ = 2 ^ (15 * K2 + 544) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ < 2 ^ (16 * K2) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨hpow77, lt_trans hE12_gt hL_gt_E12, hL_lt, hpow78⟩

/-- **Proposition 5 Certified Three-Level Tower Bounds on $L_{\mathrm{BFT}}$**:
$2^{2^{77}} < 2^{14 K_{\mathrm{BFT}}^2} < L_{\mathrm{BFT}} < 2^{16 K_{\mathrm{BFT}}^2} < 2^{2^{78}}$. -/
theorem L_BFT_tower_bounds :
    2 ^ (2 ^ 77) < 2 ^ (14 * K_BFT ^ 2) ∧
    2 ^ (14 * K_BFT ^ 2) < L_BFT ∧
    L_BFT < 2 ^ (16 * K_BFT ^ 2) ∧
    2 ^ (16 * K_BFT ^ 2) < 2 ^ (2 ^ 78) :=
  L_BFT_tower_bounds_aux (K_BFT ^ 2) (2 ^ 77) (2 ^ 78)
    (by unfold K_BFT; norm_num)
    (by unfold K_BFT; norm_num)
    (by unfold K_BFT; norm_num)
    (by unfold K_BFT; norm_num)

private theorem eps_star_tower_aux (L e77 e78 e79 e80 : ℕ)
    (hL_gt_raw : 2 ^ e77 < L) (hL_lt_raw : L < 2 ^ e78)
    (he77_ge : 81 ≤ e77) (he78_ge : 80 ≤ e78)
    (he78_add2 : e78 + 2 < 2 ^ 80) (he79_sum : e79 = e78 + e78)
    (he79_lt_80 : e79 < e80) (h80_lt_e80 : 80 < e80)
    (he80_add2 : e80 + 2 < 2 ^ 81) :
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ e80) < (1 : ℚ) / (2 : ℚ) ^ (2 ^ e79) ∧
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ e79) < etaStar L ∧
    etaStar L < (1 : ℚ) / (2 : ℚ) ^ e80 ∧
    (1 : ℚ) / (2 : ℚ) ^ e80 < (1 : ℚ) / (2 : ℚ) ^ 80 := by
  have hL_ge4 : 4 ≤ L := by
    have h4_le : 2 ^ 2 ≤ 2 ^ e77 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ e77)
    exact le_of_lt (lt_of_le_of_lt h4_le hL_gt_raw)
  have hden_lt : 2500 * totalSlotBound L < 2 ^ (2 ^ e79) := by
    have hL_add2 : L + 2 ≤ 2 ^ (e78 + 1) := by
      have h2_le : 2 ≤ 2 ^ e78 := Nat.le_self_pow (by omega : e78 ≠ 0) 2
      calc L + 2 ≤ 2 ^ e78 + 2 := Nat.add_le_add_right (le_of_lt hL_lt_raw) 2
        _ ≤ 2 ^ e78 + 2 ^ e78 := Nat.add_le_add_left h2_le _
        _ = 2 ^ (e78 + 1) := by rw [pow_succ]; ring
    have hslot_le : totalSlotBound L ≤ (2 ^ (e78 + 1)) ^ L := by
      unfold totalSlotBound
      calc L * (L + 2) * (L + 1) ^ (L - 2)
          ≤ (L + 2) * (L + 2) * (L + 2) ^ (L - 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
        _ = (L + 2) ^ 2 * (L + 2) ^ (L - 2) := by ring
        _ = (L + 2) ^ (2 + (L - 2)) := (pow_add _ _ _).symm
        _ = (L + 2) ^ L := by congr 1; omega
        _ ≤ (2 ^ (e78 + 1)) ^ L := Nat.pow_le_pow_left hL_add2 L
    have hexp_lt : 12 + (e78 + 1) * L < 2 ^ e79 := by
      have h2B : 2 ^ e79 = 2 ^ e78 * 2 ^ e78 := by rw [he79_sum, pow_add]
      have hB_lt_2B : e78 + 2 < 2 ^ e78 :=
        lt_of_lt_of_le he78_add2 (Nat.pow_le_pow_right (by decide) he78_ge)
      have h12_lt : 12 < 2 ^ e78 :=
        lt_of_lt_of_le (by decide : 12 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
      calc 12 + (e78 + 1) * L
          < 2 ^ e78 + (e78 + 1) * 2 ^ e78 :=
            Nat.add_lt_add h12_lt (Nat.mul_lt_mul_of_pos_left hL_lt_raw (Nat.succ_pos e78))
        _ = (e78 + 2) * 2 ^ e78 := by ring
        _ < 2 ^ e78 * 2 ^ e78 := Nat.mul_lt_mul_of_pos_right hB_lt_2B (Nat.two_pow_pos e78)
        _ = 2 ^ e79 := h2B.symm
    calc 2500 * totalSlotBound L
        ≤ 2 ^ 12 * (2 ^ (e78 + 1)) ^ L := Nat.mul_le_mul (by norm_num) hslot_le
      _ = 2 ^ (12 + (e78 + 1) * L) := by rw [← pow_mul, ← pow_add]
      _ < 2 ^ (2 ^ e79) := Nat.pow_lt_pow_right (by decide) hexp_lt
  have hexp80 : e80 < L - 2 := by
    have h2 : 2 ^ 81 ≤ 2 ^ e77 := Nat.pow_le_pow_right (by decide) he77_ge
    exact Nat.lt_sub_of_add_lt (lt_trans (lt_of_lt_of_le he80_add2 h2) hL_gt_raw)
  have hslot_gt_two_level : 309 * 2 ^ e80 < 2500 * totalSlotBound L := by
    have hpow_gt : 2 ^ e80 < (L + 1) ^ (L - 2) := by
      calc 2 ^ e80 < 2 ^ (L - 2) := Nat.pow_lt_pow_right (by decide) hexp80
        _ ≤ (L + 1) ^ (L - 2) := Nat.pow_le_pow_left (by omega) _
    unfold totalSlotBound
    have hbase : 309 ≤ 2500 * (L * (L + 2)) := by nlinarith
    calc 309 * 2 ^ e80
        < 2500 * (L * (L + 2)) * (L + 1) ^ (L - 2) :=
          Nat.mul_lt_mul_of_le_of_lt hbase hpow_gt (by positivity)
      _ = 2500 * (L * (L + 2) * (L + 1) ^ (L - 2)) := by ring
  have h_tower_lt : 2 ^ e79 < 2 ^ e80 := Nat.pow_lt_pow_right (by decide) he79_lt_80
  have hp_79 : (0 : ℚ) < (2 : ℚ) ^ (2 ^ e79) := pow_pos (by norm_num) _
  have hp_2_80 : (0 : ℚ) < (2 : ℚ) ^ e80 := pow_pos (by norm_num) _
  have hp_plain80 : (0 : ℚ) < (2 : ℚ) ^ 80 := pow_pos (by norm_num) _
  have hp_den : (0 : ℚ) < 2500 * (totalSlotBound L : ℚ) := by
    have := totalSlotBound_pos (by omega : 1 ≤ L)
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hp_79 (pow_lt_pow_right₀ (by norm_num) h_tower_lt)
  · unfold etaStar
    rw [div_lt_div_iff₀ hp_79 hp_den, one_mul]
    have hq : ((2500 * totalSlotBound L : ℕ) : ℚ) < ((2 ^ (2 ^ e79) : ℕ) : ℚ) :=
      Nat.cast_lt.mpr hden_lt
    push_cast at hq
    linarith
  · unfold etaStar
    rw [div_lt_div_iff₀ hp_den hp_2_80, one_mul]
    have hq : ((309 * 2 ^ e80 : ℕ) : ℚ) < ((2500 * totalSlotBound L : ℕ) : ℚ) :=
      Nat.cast_lt.mpr hslot_gt_two_level
    push_cast at hq
    linarith
  · exact one_div_lt_one_div_of_lt hp_plain80 (pow_lt_pow_right₀ (by norm_num) h80_lt_e80)

/-- **Proposition 5 Certified Three-Level Unconditional Constant $\varepsilon_\star := \eta_{L_{\mathrm{BFT}}}^\star$
(Proving $2^{-2^{2^{79}}} < \eta_{L_{\mathrm{BFT}}}^\star$ while Refuting Two-Level $2^{-2^{80}}$ & $2^{-80}$)**:
1. $(1 : \mathbb{Q}) / 2^{2^{2^{80}}} < (1 : \mathbb{Q}) / 2^{2^{2^{79}}} < \eta_{L_{\mathrm{BFT}}}^\star$;
2. $\eta_{L_{\mathrm{BFT}}}^\star < (1 : \mathbb{Q}) / 2^{2^{80}} < (1 : \mathbb{Q}) / 2^{80}$. -/
theorem eps_star_three_level_tower_and_refute_two_level :
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 80)) < (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 79)) ∧
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 79)) < etaStar L_BFT ∧
    etaStar L_BFT < (1 : ℚ) / (2 : ℚ) ^ (2 ^ 80) ∧
    (1 : ℚ) / (2 : ℚ) ^ (2 ^ 80) < (1 : ℚ) / (2 : ℚ) ^ 80 := by
  rcases L_BFT_tower_bounds with ⟨h77, h14, h16, h78⟩
  exact eps_star_tower_aux L_BFT (2 ^ 77) (2 ^ 78) (2 ^ 79) (2 ^ 80)
    (lt_trans h77 h14) (lt_trans h16 h78)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Theorem12Barriers

/-! ## Explicit Quantitative AK25b Range Bridge (Corollary 6(3)) -/

section QuantitativeAK25bBridge

open Finset

universe u

/-- Exact 0-indexed rank probability $\mathbb{P}_P[\sigma(x) = k] \in \mathbb{Q}$ for a finite poset $P$. -/
def rankProb {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) (k : Fin (Fintype.card V)) : ℚ :=
  (((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ) / (extCount P : ℚ)

/-- Exact 0-indexed rank variance $\operatorname{Var}_P(\sigma(x)) =
\sum_k \mathbb{P}_P[\sigma(x) = k] (k - \mathbb{E}[\sigma(x)])^2 \in \mathbb{Q}$. -/
def rankVar {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) : ℚ :=
  ∑ k : Fin (Fintype.card V), rankProb P x k * ((k.val : ℚ) - avgRank0 P x) ^ 2

/-- Log-concavity with contiguous support for a finite nonnegative rational sequence
$p : \mathrm{Fin}\,n \to \mathbb{Q}$ (Stanley 1981 property of finite poset rank distributions). -/
def IsLogConcaveSeq {n : ℕ} (p : Fin n → ℚ) : Prop :=
  (∀ k : Fin n, 0 ≤ p k) ∧
  (∀ (i : ℕ) (hi : i + 2 < n),
    p ⟨i, Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi)⟩ *
      p ⟨i + 2, hi⟩ ≤
    p ⟨i + 1, Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi⟩ ^ 2) ∧
  (∀ (i j k : Fin n), i.val ≤ j.val → j.val ≤ k.val →
    0 < p i → 0 < p k → 0 < p j)

/-- Width upper bound $w(P) \le K$: every antichain (pairwise incomparable subset) of $P$
has cardinality at most $K$. -/
def posetWidthLe {V : Type u} [DecidableEq V] (P : FinPoset V) (K : ℕ) : Prop :=
  ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → P.incomp x y) → A.card ≤ K

theorem rankProb_nonneg {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) (k : Fin (Fintype.card V)) :
    0 ≤ rankProb P x k := by
  unfold rankProb
  positivity

theorem rankVar_nonneg {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) :
    0 ≤ rankVar P x := by
  unfold rankVar
  exact Finset.sum_nonneg fun k _ => mul_nonneg (rankProb_nonneg P x k) (sq_nonneg _)

theorem sum_rankProb_eq_one {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) :
    ∑ k : Fin (Fintype.card V), rankProb P x k = 1 := by
  unfold rankProb
  rw [← Finset.sum_div]
  have hcard : (∑ k : Fin (Fintype.card V),
      ((linearExtensions P).filter (fun σ => σ x = k)).card) = extCount P := by
    unfold extCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hσ, _⟩ => hσ, fun hσ => ⟨σ x, hσ, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hcast : (∑ k : Fin (Fintype.card V),
      (((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ)) = (extCount P : ℚ) := by
    exact_mod_cast hcard
  rw [hcast]
  exact div_self (Nat.cast_ne_zero.mpr (extCount_ne_zero P))

theorem sum_val_mul_rankProb {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) :
    ∑ k : Fin (Fintype.card V), rankProb P x k * (k.val : ℚ) = avgRank0 P x := by
  have hsum : (∑ σ ∈ linearExtensions P, ((σ x).val : ℚ)) =
      ∑ k : Fin (Fintype.card V),
        (((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ) * (k.val : ℚ) := by
    calc ∑ σ ∈ linearExtensions P, ((σ x).val : ℚ)
        = ∑ σ ∈ linearExtensions P, ∑ k : Fin (Fintype.card V),
            if σ x = k then (k.val : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_eq_single (σ x)
                (fun k _ hk => if_neg (Ne.symm hk))
                (fun h => False.elim (h (Finset.mem_univ _)))]
              rw [if_pos rfl]
      _ = ∑ k : Fin (Fintype.card V), ∑ σ ∈ linearExtensions P,
            if σ x = k then (k.val : ℚ) else 0 := Finset.sum_comm
      _ = ∑ k : Fin (Fintype.card V),
            (((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ) * (k.val : ℚ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold rankProb avgRank0
  have hdiv : ∀ k : Fin (Fintype.card V),
      (((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ) / (extCount P : ℚ) * (k.val : ℚ) =
      ((((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ) * (k.val : ℚ)) / (extCount P : ℚ) :=
    fun _ => div_mul_eq_mul_div _ _ _
  simp_rw [hdiv]
  rw [← Finset.sum_div, ← hsum]

theorem rankVar_le_sum_sq_sub {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) (c : ℚ) :
    rankVar P x ≤ ∑ k : Fin (Fintype.card V), rankProb P x k * ((k.val : ℚ) - c) ^ 2 := by
  have hdiff :
      (∑ k : Fin (Fintype.card V), rankProb P x k * ((k.val : ℚ) - c) ^ 2) - rankVar P x =
      (avgRank0 P x - c) ^ 2 := by
    unfold rankVar
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin (Fintype.card V),
        rankProb P x k * ((k.val : ℚ) - c) ^ 2 -
          rankProb P x k * ((k.val : ℚ) - avgRank0 P x) ^ 2 =
        2 * (avgRank0 P x - c) * (rankProb P x k * (k.val : ℚ)) +
          (c ^ 2 - (avgRank0 P x) ^ 2) * rankProb P x k := fun k => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_val_mul_rankProb, sum_rankProb_eq_one]
    ring
  have hsq : (0 : ℚ) ≤ (avgRank0 P x - c) ^ 2 := sq_nonneg _
  linarith

private theorem sum_le_sum_of_subset_nonneg {α : Type*} [DecidableEq α]
    {s t : Finset α} {f : α → ℚ} (hst : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  have hdisj : Disjoint s (t \ s) := Finset.disjoint_sdiff
  rw [← hunion, Finset.sum_union hdisj]
  have hnn : 0 ≤ ∑ x ∈ t \ s, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  linarith

private theorem sum_filter_split {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → ℚ) :
    (∑ x ∈ s.filter p, f x) + (∑ x ∈ s.filter (fun x => ¬ p x), f x) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_union]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : p x <;> simp [hx]
  · rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

private theorem rankProb_le_one {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) (k : Fin (Fintype.card V)) :
    rankProb P x k ≤ 1 := by
  have hle : ∑ j ∈ ({k} : Finset (Fin (Fintype.card V))), rankProb P x j ≤
      ∑ j ∈ (Finset.univ : Finset (Fin (Fintype.card V))), rankProb P x j :=
    sum_le_sum_of_subset_nonneg (Finset.subset_univ _) fun j _ => rankProb_nonneg P x j
  rw [Finset.sum_singleton, sum_rankProb_eq_one] at hle
  exact hle

private theorem logConcave_cross_mul {n : ℕ} {p : Fin n → ℚ} (hlc : IsLogConcaveSeq p) :
    ∀ (d a : ℕ) (h : a + d + 1 < n),
      p ⟨a, by omega⟩ * p ⟨a + d + 1, h⟩ ≤
      p ⟨a + 1, by omega⟩ * p ⟨a + d, by omega⟩ := by
  intro d
  induction d with
  | zero =>
    intro a h
    exact le_of_eq (mul_comm _ _)
  | succ k ih =>
    intro a h
    have ha_nn : 0 ≤ p ⟨a, by omega⟩ := hlc.1 _
    have h1_nn : 0 ≤ p ⟨a + 1, by omega⟩ := hlc.1 _
    have hk1_nn : 0 ≤ p ⟨a + k + 1, by omega⟩ := hlc.1 _
    have hk2_nn : 0 ≤ p ⟨a + k + 2, by omega⟩ := hlc.1 _
    by_cases hmid : p ⟨a + k + 1, by omega⟩ = 0
    · by_cases ha0 : p ⟨a, by omega⟩ = 0
      · rw [ha0, zero_mul]; exact mul_nonneg h1_nn hk1_nn
      · by_cases hk20 : p ⟨a + k + 2, by omega⟩ = 0
        · have hgoal : p ⟨a, by omega⟩ * p ⟨a + (k + 1) + 1, h⟩ = 0 := by
            have heq : (⟨a + (k + 1) + 1, h⟩ : Fin n) = ⟨a + k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, hk20, mul_zero]
          rw [hgoal]; exact mul_nonneg h1_nn hk1_nn
        · have ha_pos : 0 < p ⟨a, by omega⟩ := lt_of_le_of_ne ha_nn (Ne.symm ha0)
          have hk2_pos : 0 < p ⟨a + k + 2, by omega⟩ := lt_of_le_of_ne hk2_nn (Ne.symm hk20)
          have hpos := hlc.2.2 ⟨a, by omega⟩ ⟨a + k + 1, by omega⟩ ⟨a + k + 2, by omega⟩
            (by dsimp; omega) (by dsimp; omega) ha_pos hk2_pos
          linarith
    · have hmid_pos : 0 < p ⟨a + k + 1, by omega⟩ := lt_of_le_of_ne hk1_nn (Ne.symm hmid)
      have hih := ih a (by omega)
      have hloc := hlc.2.1 (a + k) (by omega)
      have hmul1 :
          p ⟨a, by omega⟩ * p ⟨a + k + 1, by omega⟩ * p ⟨a + k + 2, by omega⟩ ≤
          p ⟨a + 1, by omega⟩ * (p ⟨a + k, by omega⟩ * p ⟨a + k + 2, by omega⟩) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hih hk2_nn
      have hmul2 :
          p ⟨a + 1, by omega⟩ * (p ⟨a + k, by omega⟩ * p ⟨a + k + 2, by omega⟩) ≤
          p ⟨a + 1, by omega⟩ * (p ⟨a + k + 1, by omega⟩ * p ⟨a + k + 1, by omega⟩) := by
        have hloc' : p ⟨a + k, by omega⟩ * p ⟨a + k + 2, by omega⟩ ≤
            p ⟨a + k + 1, by omega⟩ * p ⟨a + k + 1, by omega⟩ := by
          simpa [sq] using hloc
        exact mul_le_mul_of_nonneg_left hloc' h1_nn
      have hre1 :
          p ⟨a + k + 1, by omega⟩ * (p ⟨a, by omega⟩ * p ⟨a + k + 2, by omega⟩) =
          p ⟨a, by omega⟩ * p ⟨a + k + 1, by omega⟩ * p ⟨a + k + 2, by omega⟩ := by ring
      have hre2 :
          p ⟨a + k + 1, by omega⟩ * (p ⟨a + 1, by omega⟩ * p ⟨a + k + 1, by omega⟩) =
          p ⟨a + 1, by omega⟩ * (p ⟨a + k + 1, by omega⟩ * p ⟨a + k + 1, by omega⟩) := by ring
      have hcomb :
          p ⟨a + k + 1, by omega⟩ * (p ⟨a, by omega⟩ * p ⟨a + k + 2, by omega⟩) ≤
          p ⟨a + k + 1, by omega⟩ * (p ⟨a + 1, by omega⟩ * p ⟨a + k + 1, by omega⟩) := by
        rw [hre1, hre2]
        exact le_trans hmul1 hmul2
      have hfin := le_of_mul_le_mul_left hcomb hmid_pos
      have heq1 : (⟨a + (k + 1) + 1, h⟩ : Fin n) = ⟨a + k + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨a + (k + 1), by omega⟩ : Fin n) = ⟨a + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2]
      exact hfin

private theorem logConcave_shift_mul {n : ℕ} {p : Fin n → ℚ} (hlc : IsLogConcaveSeq p) :
    ∀ (r a b : ℕ) (hab : a ≤ b) (h : b + r < n),
      p ⟨a, by omega⟩ * p ⟨b + r, h⟩ ≤
      p ⟨a + r, by omega⟩ * p ⟨b, by omega⟩ := by
  intro r
  induction r with
  | zero =>
    intro a b hab h
    have h1 : (⟨b + 0, h⟩ : Fin n) = ⟨b, by omega⟩ := Fin.ext rfl
    have h2 : (⟨a + 0, by omega⟩ : Fin n) = ⟨a, by omega⟩ := Fin.ext rfl
    rw [h1, h2]
  | succ s ih =>
    intro a b hab h
    have ha_nn : 0 ≤ p ⟨a, by omega⟩ := hlc.1 _
    have hbr_nn : 0 ≤ p ⟨b + (s + 1), h⟩ := hlc.1 _
    have har_nn : 0 ≤ p ⟨a + (s + 1), by omega⟩ := hlc.1 _
    have hb_nn : 0 ≤ p ⟨b, by omega⟩ := hlc.1 _
    by_cases ha0 : p ⟨a, by omega⟩ = 0
    · rw [ha0, zero_mul]; exact mul_nonneg har_nn hb_nn
    · by_cases hbr0 : p ⟨b + (s + 1), h⟩ = 0
      · rw [hbr0, mul_zero]; exact mul_nonneg har_nn hb_nn
      · have ha_pos : 0 < p ⟨a, by omega⟩ := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have hbr_pos : 0 < p ⟨b + (s + 1), h⟩ := lt_of_le_of_ne hbr_nn (Ne.symm hbr0)
        have has_pos : 0 < p ⟨a + s, by omega⟩ :=
          hlc.2.2 ⟨a, by omega⟩ ⟨a + s, by omega⟩ ⟨b + (s + 1), h⟩
            (by dsimp; omega) (by dsimp; omega) ha_pos hbr_pos
        have hbs_pos : 0 < p ⟨b + s, by omega⟩ :=
          hlc.2.2 ⟨a, by omega⟩ ⟨b + s, by omega⟩ ⟨b + (s + 1), h⟩
            (by dsimp; omega) (by dsimp; omega) ha_pos hbr_pos
        have hih := ih a b hab (by omega)
        have hcross := logConcave_cross_mul hlc (b - a) (a + s) (by omega)
        have heq1 : (⟨a + s + (b - a) + 1, by omega⟩ : Fin n) = ⟨b + (s + 1), h⟩ :=
          Fin.ext (by dsimp; omega)
        have heq2 : (⟨a + s + 1, by omega⟩ : Fin n) = ⟨a + (s + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have heq3 : (⟨a + s + (b - a), by omega⟩ : Fin n) = ⟨b + s, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2, heq3] at hcross
        have hmul :
            (p ⟨a, by omega⟩ * p ⟨b + s, by omega⟩) *
              (p ⟨a + s, by omega⟩ * p ⟨b + (s + 1), h⟩) ≤
            (p ⟨a + s, by omega⟩ * p ⟨b, by omega⟩) *
              (p ⟨a + (s + 1), by omega⟩ * p ⟨b + s, by omega⟩) :=
          mul_le_mul hih hcross (mul_nonneg (le_of_lt has_pos) hbr_nn)
            (mul_nonneg (le_of_lt has_pos) hb_nn)
        have hre1 :
            (p ⟨a + s, by omega⟩ * p ⟨b + s, by omega⟩) *
              (p ⟨a, by omega⟩ * p ⟨b + (s + 1), h⟩) =
            (p ⟨a, by omega⟩ * p ⟨b + s, by omega⟩) *
              (p ⟨a + s, by omega⟩ * p ⟨b + (s + 1), h⟩) := by ring
        have hre2 :
            (p ⟨a + s, by omega⟩ * p ⟨b + s, by omega⟩) *
              (p ⟨a + (s + 1), by omega⟩ * p ⟨b, by omega⟩) =
            (p ⟨a + s, by omega⟩ * p ⟨b, by omega⟩) *
              (p ⟨a + (s + 1), by omega⟩ * p ⟨b + s, by omega⟩) := by ring
        have hcomb :
            (p ⟨a + s, by omega⟩ * p ⟨b + s, by omega⟩) *
              (p ⟨a, by omega⟩ * p ⟨b + (s + 1), h⟩) ≤
            (p ⟨a + s, by omega⟩ * p ⟨b + s, by omega⟩) *
              (p ⟨a + (s + 1), by omega⟩ * p ⟨b, by omega⟩) := by
          rw [hre1, hre2]
          exact hmul
        exact le_of_mul_le_mul_left hcomb (mul_pos has_pos hbs_pos)

private theorem logConcave_min_le_between {n : ℕ} {p : Fin n → ℚ} (hlc : IsLogConcaveSeq p)
    {a j c : Fin n} (haj : a.val ≤ j.val) (hjc : j.val ≤ c.val) :
    min (p a) (p c) ≤ p j := by
  by_contra hlt
  have hja : p j < p a := lt_of_not_ge fun h => hlt (le_trans (min_le_left _ _) h)
  have hjc' : p j < p c := lt_of_not_ge fun h => hlt (le_trans (min_le_right _ _) h)
  let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => a.val ≤ u.val ∧ u.val ≤ c.val)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj, hjc⟩
  have hSne : S.Nonempty := ⟨j, hjS⟩
  let M := (S.image p).min' (hSne.image p)
  have hM_mem : M ∈ S.image p := Finset.min'_mem (S.image p) (hSne.image p)
  have hM_le : ∀ u ∈ S, M ≤ p u := fun u hu =>
    Finset.min'_le (S.image p) (p u) (Finset.mem_image_of_mem p hu)
  have hM_le_j : M ≤ p j := hM_le j hjS
  have hM_lt_a : M < p a := lt_of_le_of_lt hM_le_j hja
  have hM_lt_c : M < p c := lt_of_le_of_lt hM_le_j hjc'
  let T : Finset (Fin n) := S.filter (fun u => p u = M)
  have hTne : T.Nonempty := by
    rcases Finset.mem_image.mp hM_mem with ⟨u, huS, huM⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨huS, huM⟩⟩
  let t : Fin n := T.min' hTne
  have htT : t ∈ T := Finset.min'_mem T hTne
  have htS : t ∈ S := (Finset.mem_filter.mp htT).1
  have hpt : p t = M := (Finset.mem_filter.mp htT).2
  have ht_bounds := (Finset.mem_filter.mp htS).2
  have hta : a.val < t.val := by
    by_contra hle
    have heq : t = a := Fin.ext (by omega)
    rw [heq] at hpt
    linarith
  have htc : t.val < c.val := by
    by_contra hle
    have heq : t = c := Fin.ext (by omega)
    rw [heq] at hpt
    linarith
  have hM_nn : 0 ≤ M := hpt ▸ hlc.1 t
  have ha_pos : 0 < p a := lt_of_le_of_lt hM_nn hM_lt_a
  have hc_pos : 0 < p c := lt_of_le_of_lt hM_nn hM_lt_c
  have hM_pos : 0 < M := by
    rw [← hpt]
    exact hlc.2.2 a t c ht_bounds.1 ht_bounds.2 ha_pos hc_pos
  let tPrev : Fin n := ⟨t.val - 1, by have := t.isLt; omega⟩
  let tNext : Fin n := ⟨t.val + 1, by have := c.isLt; omega⟩
  have hprevS : tPrev ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [tPrev]; omega, by dsimp [tPrev]; omega⟩
  have hnextS : tNext ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [tNext]; omega, by dsimp [tNext]; omega⟩
  have hprev_gt : M < p tPrev := by
    have hle := hM_le tPrev hprevS
    have hne : p tPrev ≠ M := by
      intro heq
      have hmemT : tPrev ∈ T := Finset.mem_filter.mpr ⟨hprevS, heq⟩
      have htle : t ≤ tPrev := Finset.min'_le T tPrev hmemT
      have hval : t.val ≤ tPrev.val := htle
      dsimp [tPrev] at hval
      omega
    exact lt_of_le_of_ne hle (Ne.symm hne)
  have hnext_ge : M ≤ p tNext := hM_le tNext hnextS
  have hloc := hlc.2.1 (t.val - 1) (by have := c.isLt; omega)
  have heq_p : (⟨t.val - 1, by omega⟩ : Fin n) = tPrev := Fin.ext rfl
  have heq_m : (⟨t.val - 1 + 1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
  have heq_n : (⟨t.val - 1 + 2, by omega⟩ : Fin n) = tNext := Fin.ext (by dsimp [tNext]; omega)
  rw [heq_p, heq_m, heq_n, hpt] at hloc
  nlinarith

private theorem logConcave_half_step {n : ℕ} {p : Fin n → ℚ}
    (hlc : IsLogConcaveSeq p) (hsum : ∑ k : Fin n, p k = 1)
    (m : Fin n) (hq_pos : 0 < p m)
    {r₀ : ℕ} (hr₀_pos : 1 ≤ r₀) (h2_le : (2 : ℚ) ≤ p m * (r₀ : ℚ))
    (hmr : m.val + r₀ < n) :
    p ⟨m.val + r₀, hmr⟩ ≤ p m / 2 := by
  by_contra hgt
  have hgt' : p m / 2 < p ⟨m.val + r₀, hmr⟩ := lt_of_not_ge hgt
  let W : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => m.val ≤ u.val ∧ u.val < m.val + r₀)
  have hW_card : W.card = r₀ := by
    rw [← Finset.card_range r₀]
    refine Finset.card_bij (fun u _ => u.val - m.val)
      (fun u hu => by
        have hb := (Finset.mem_filter.mp hu).2
        exact Finset.mem_range.mpr (by omega))
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact Fin.ext (by omega))
      (fun j hj => by
        have hjlt := Finset.mem_range.mp hj
        refine ⟨⟨m.val + j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
        dsimp; omega)
  have hWne : W.Nonempty := Finset.card_pos.mp (by rw [hW_card]; omega)
  have hterm : ∀ u ∈ W, p m / 2 < p u := by
    intro u hu
    have hb := (Finset.mem_filter.mp hu).2
    have hmin := logConcave_min_le_between hlc (a := m) (j := u) (c := ⟨m.val + r₀, hmr⟩)
      hb.1 (by dsimp; omega)
    have hmin_gt : p m / 2 < min (p m) (p ⟨m.val + r₀, hmr⟩) := lt_min (by linarith) hgt'
    exact lt_of_lt_of_le hmin_gt hmin
  have hsum_gt : ∑ _ ∈ W, (p m / 2) < ∑ u ∈ W, p u :=
    Finset.sum_lt_sum_of_nonempty hWne hterm
  rw [Finset.sum_const, nsmul_eq_mul, hW_card] at hsum_gt
  have hsum_le : ∑ u ∈ W, p u ≤ ∑ k : Fin n, p k :=
    sum_le_sum_of_subset_nonneg (Finset.subset_univ W) fun k _ => hlc.1 k
  rw [hsum] at hsum_le
  have hmul_eq : (r₀ : ℚ) * (p m / 2) = p m * (r₀ : ℚ) / 2 := by ring
  linarith

private theorem logConcave_right_block_decay {n : ℕ} {p : Fin n → ℚ}
    (hlc : IsLogConcaveSeq p) (hsum : ∑ k : Fin n, p k = 1)
    (m : Fin n) (hq_pos : 0 < p m) (hmode : ∀ k : Fin n, p k ≤ p m)
    {r₀ : ℕ} (hr₀_pos : 1 ≤ r₀) (h2_le : (2 : ℚ) ≤ p m * (r₀ : ℚ)) :
    ∀ (b s : ℕ) (h : m.val + b * r₀ + s < n),
      p ⟨m.val + b * r₀ + s, h⟩ ≤ p m / (2 : ℚ) ^ b := by
  intro b
  induction b with
  | zero =>
    intro s h
    simpa using hmode ⟨m.val + 0 * r₀ + s, h⟩
  | succ k ih =>
    intro s h
    have hmr : m.val + r₀ < n := by
      have : r₀ ≤ (k + 1) * r₀ := Nat.le_mul_of_pos_left r₀ (Nat.succ_pos k)
      omega
    have hhalf := logConcave_half_step hlc hsum m hq_pos hr₀_pos h2_le hmr
    have hih := ih s (by
      have : k * r₀ ≤ (k + 1) * r₀ := Nat.mul_le_mul_right r₀ (Nat.le_succ k)
      omega)
    have hshift := logConcave_shift_mul hlc r₀ m.val (m.val + k * r₀ + s) (by omega)
      (by have : (k + 1) * r₀ = k * r₀ + r₀ := by ring
          omega)
    have heq1 : (⟨m.val + k * r₀ + s + r₀, by
        have : (k + 1) * r₀ = k * r₀ + r₀ := by ring
        omega⟩ : Fin n) =
        ⟨m.val + (k + 1) * r₀ + s, h⟩ := Fin.ext (by dsimp; ring)
    have heq2 : (⟨m.val, by omega⟩ : Fin n) = m := Fin.ext rfl
    rw [heq1, heq2] at hshift
    have hmul :
        p ⟨m.val + r₀, hmr⟩ * p ⟨m.val + k * r₀ + s, by
          have : k * r₀ ≤ (k + 1) * r₀ := Nat.mul_le_mul_right r₀ (Nat.le_succ k); omega⟩ ≤
        (p m / 2) * (p m / (2 : ℚ) ^ k) :=
      mul_le_mul hhalf hih (hlc.1 _) (by linarith)
    have hrhs : (p m / 2) * (p m / (2 : ℚ) ^ k) = p m * (p m / (2 : ℚ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    have hcomb : p m * p ⟨m.val + (k + 1) * r₀ + s, h⟩ ≤ p m * (p m / (2 : ℚ) ^ (k + 1)) :=
      le_trans hshift (hrhs ▸ hmul)
    exact le_of_mul_le_mul_left hcomb hq_pos

private theorem sum_quad_div_two_pow_eq (B : ℕ) :
    ∑ b ∈ Finset.range B, (((b + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b + 1)) =
      11 - ((B : ℚ) ^ 2 + 6 * (B : ℚ) + 11) / (2 : ℚ) ^ B := by
  induction B with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    rw [pow_succ]
    field_simp
    ring

private theorem sum_quad_div_two_pow_le_eleven (B : ℕ) :
    ∑ b ∈ Finset.range B, (((b + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b + 1)) ≤ 11 := by
  rw [sum_quad_div_two_pow_eq B]
  have hnn : (0 : ℚ) ≤ ((B : ℚ) ^ 2 + 6 * (B : ℚ) + 11) / (2 : ℚ) ^ B := by positivity
  linarith

private theorem logConcave_right_tail_sum {n : ℕ} {p : Fin n → ℚ}
    (hlc : IsLogConcaveSeq p) (hsum : ∑ k : Fin n, p k = 1)
    (m : Fin n) (hq_pos : 0 < p m) (hmode : ∀ k : Fin n, p k ≤ p m)
    {r₀ : ℕ} (hr₀_pos : 1 ≤ r₀) (h2_le : (2 : ℚ) ≤ p m * (r₀ : ℚ)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => m.val + r₀ ≤ k.val),
      p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤
    11 * p m * (r₀ : ℚ) ^ 3 := by
  let R : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => m.val + r₀ ≤ k.val)
  let Rblk : ℕ → Finset (Fin n) := fun b' =>
    R.filter (fun k => (k.val - m.val) / r₀ = b' + 1)
  have hR_eq : R = (Finset.range n).biUnion Rblk := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_range, Rblk, Finset.mem_filter]
    constructor
    · intro hkR
      have hkm : m.val + r₀ ≤ k.val := (Finset.mem_filter.mp hkR).2
      have hdiv_pos : 1 ≤ (k.val - m.val) / r₀ := Nat.div_pos (by omega) (by omega)
      have hdiv_lt : (k.val - m.val) / r₀ < n :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by have := k.isLt; omega)
      exact ⟨(k.val - m.val) / r₀ - 1, by omega, hkR, by omega⟩
    · rintro ⟨_, _, hkR, _⟩
      exact hkR
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) Rblk := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (by omega)
  have hsum_split :
      ∑ k ∈ R, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 =
      ∑ b' ∈ Finset.range n, ∑ k ∈ Rblk b', p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 := by
    conv_lhs => rw [hR_eq]
    exact Finset.sum_biUnion hdisj
  rw [hsum_split]
  have hblk_le : ∀ b' ∈ Finset.range n,
      ∑ k ∈ Rblk b', p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤
      p m * (r₀ : ℚ) ^ 3 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1)) := by
    intro b' _
    have hcard_le : (Rblk b').card ≤ r₀ := by
      rw [← Finset.card_range r₀]
      refine Finset.card_le_card_of_injOn (fun k => (k.val - m.val) % r₀)
        (fun k _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))))
        (fun k₁ hk₁ k₂ hk₂ heq => by
          rw [Finset.mem_coe] at hk₁ hk₂
          have hR1 := (Finset.mem_filter.mp hk₁).1
          have hd1 := (Finset.mem_filter.mp hk₁).2
          have hR2 := (Finset.mem_filter.mp hk₂).1
          have hd2 := (Finset.mem_filter.mp hk₂).2
          have hm1 : m.val + r₀ ≤ k₁.val := (Finset.mem_filter.mp hR1).2
          have hm2 : m.val + r₀ ≤ k₂.val := (Finset.mem_filter.mp hR2).2
          have h1 := Nat.div_add_mod (k₁.val - m.val) r₀
          have h2 := Nat.div_add_mod (k₂.val - m.val) r₀
          dsimp only at heq
          rw [hd1, heq] at h1
          rw [hd2] at h2
          exact Fin.ext (by omega))
    have hterm_le : ∀ k ∈ Rblk b',
        p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤
        p m * (r₀ : ℚ) ^ 2 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1)) := by
      intro k hk
      have hkR := (Finset.mem_filter.mp hk).1
      have hdiv := (Finset.mem_filter.mp hk).2
      have hkm : m.val + r₀ ≤ k.val := (Finset.mem_filter.mp hkR).2
      let s := (k.val - m.val) % r₀
      have hs_lt : s < r₀ := Nat.mod_lt _ (by omega)
      have hdecomp : m.val + (b' + 1) * r₀ + s = k.val := by
        have hdm := Nat.div_add_mod (k.val - m.val) r₀
        rw [hdiv] at hdm
        have hmul_comm : r₀ * (b' + 1) = (b' + 1) * r₀ := mul_comm _ _
        omega
      have hp_le : p k ≤ p m / (2 : ℚ) ^ (b' + 1) := by
        have hdec := logConcave_right_block_decay hlc hsum m hq_pos hmode hr₀_pos h2_le (b' + 1) s
          (by have := k.isLt; omega)
        have hkeq : (⟨m.val + (b' + 1) * r₀ + s, by have := k.isLt; omega⟩ : Fin n) = k :=
          Fin.ext hdecomp
        rwa [hkeq] at hdec
      have hdist_nat : k.val - m.val ≤ (b' + 2) * r₀ := by
        have : (b' + 2) * r₀ = (b' + 1) * r₀ + r₀ := by ring
        omega
      have hdist_q : (k.val : ℚ) - (m.val : ℚ) ≤ ((b' + 2 : ℕ) : ℚ) * (r₀ : ℚ) := by
        have h1 : ((k.val - m.val : ℕ) : ℚ) ≤ (((b' + 2) * r₀ : ℕ) : ℚ) := Nat.cast_le.mpr hdist_nat
        have h2 : ((k.val - m.val : ℕ) : ℚ) = (k.val : ℚ) - (m.val : ℚ) :=
          Nat.cast_sub (by omega)
        rw [h2, Nat.cast_mul] at h1
        exact h1
      have hdist_nn : (0 : ℚ) ≤ (k.val : ℚ) - (m.val : ℚ) := by
        have : (m.val : ℚ) ≤ (k.val : ℚ) := Nat.cast_le.mpr (by omega)
        linarith
      have hsq_le : ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤ (((b' + 2 : ℕ) : ℚ) * (r₀ : ℚ)) ^ 2 :=
        pow_le_pow_left₀ hdist_nn hdist_q 2
      have hmul := mul_le_mul hp_le hsq_le (sq_nonneg _) (by positivity)
      calc p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2
          ≤ p m / (2 : ℚ) ^ (b' + 1) * (((b' + 2 : ℕ) : ℚ) * (r₀ : ℚ)) ^ 2 := hmul
        _ = p m * (r₀ : ℚ) ^ 2 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1)) := by ring
    calc ∑ k ∈ Rblk b', p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2
        ≤ ∑ _ ∈ Rblk b', (p m * (r₀ : ℚ) ^ 2 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1))) :=
          Finset.sum_le_sum hterm_le
      _ = ((Rblk b').card : ℚ) * (p m * (r₀ : ℚ) ^ 2 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r₀ : ℚ) * (p m * (r₀ : ℚ) ^ 2 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ = p m * (r₀ : ℚ) ^ 3 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1)) := by ring
  calc ∑ b' ∈ Finset.range n, ∑ k ∈ Rblk b', p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2
      ≤ ∑ b' ∈ Finset.range n,
          p m * (r₀ : ℚ) ^ 3 * (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1)) :=
        Finset.sum_le_sum hblk_le
    _ = p m * (r₀ : ℚ) ^ 3 * ∑ b' ∈ Finset.range n, (((b' + 2 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ (b' + 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ p m * (r₀ : ℚ) ^ 3 * 11 :=
        mul_le_mul_of_nonneg_left (sum_quad_div_two_pow_le_eleven n) (by positivity)
    _ = 11 * p m * (r₀ : ℚ) ^ 3 := by ring

private theorem isLogConcaveSeq_rev {n : ℕ} {p : Fin n → ℚ} (hlc : IsLogConcaveSeq p) :
    IsLogConcaveSeq (fun k : Fin n => p ⟨n - 1 - k.val, by have := k.isLt; omega⟩) := by
  refine ⟨fun k => hlc.1 _, ?_, ?_⟩
  · intro i hi
    have hloc := hlc.2.1 (n - 3 - i) (by omega)
    have h1 : (⟨n - 1 - i, by omega⟩ : Fin n) = ⟨n - 3 - i + 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨n - 1 - (i + 2), by omega⟩ : Fin n) = ⟨n - 3 - i, by omega⟩ := Fin.ext (by dsimp; omega)
    have h3 : (⟨n - 1 - (i + 1), by omega⟩ : Fin n) = ⟨n - 3 - i + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    dsimp only
    rw [h1, h2, h3, mul_comm]
    exact hloc
  · intro i j k hij hjk hi hk
    exact hlc.2.2 ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      ⟨n - 1 - j.val, by have := j.isLt; omega⟩
      ⟨n - 1 - i.val, by have := i.isLt; omega⟩
      (by dsimp; have := k.isLt; omega) (by dsimp; have := j.isLt; omega) hk hi

private theorem exists_nat_ceil_rat {q : ℚ} (hq : 0 < q) :
    ∃ r : ℕ, 1 ≤ r ∧ q ≤ (r : ℚ) ∧ (r : ℚ) ≤ q + 1 := by
  classical
  have hex : ∃ n : ℕ, q ≤ (n : ℚ) := by
    rcases exists_nat_gt q with ⟨n, hn⟩
    exact ⟨n, le_of_lt hn⟩
  let r : ℕ := Nat.find hex
  have hr_ge : q ≤ (r : ℚ) := Nat.find_spec hex
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hz : r = 0 := by omega
    rw [hz, Nat.cast_zero] at hr_ge
    linarith
  have hr_lt : ((r - 1 : ℕ) : ℚ) < q :=
    lt_of_not_ge (Nat.find_min hex (by omega : r - 1 < r))
  have hsub : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
    rw [Nat.cast_sub hr_pos, Nat.cast_one]
  rw [hsub] at hr_lt
  exact ⟨r, hr_pos, hr_ge, by linarith⟩

/-- **Corollary 6(3) / AK25b Quantitative Rank-Tail Variance Bound (Coefficient `22`)**:
For any finite poset `P`, vertex `x`, and mode `m` of a log-concave rank distribution
`IsLogConcaveSeq (rankProb P x)` with `0 < ε₁ ≤ q := rankProb P x m`, the exported
theorem guarantees the existence of a natural number `r₀ ≥ 1` satisfying `2 ≤ q * r₀`,
`r₀ ≤ 2 / q + 1`, and
$\operatorname{Var}_P(\sigma(x)) \le r_0^2 + 22 q r_0^3$,
$\operatorname{Var}_P(\sigma(x)) \le 67 r_0^2$, and
$\operatorname{Var}_P(\sigma(x)) \le \frac{603}{\varepsilon_1^2}$.
The compared statement is existential with the non-strict upper bound `r₀ ≤ 2 / q + 1`;
the implementation below instantiates the existential witness with the ceiling choice
`r₀ = ⌈2 / q⌉` via `exists_nat_ceil_rat`. -/
theorem rankVar_le_of_logConcave_mode {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) (m : Fin (Fintype.card V)) {ε₁ : ℚ}
    (hε : 0 < ε₁) (hm : ε₁ ≤ rankProb P x m)
    (hmode : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ rankProb P x m)
    (hlc : IsLogConcaveSeq (rankProb P x)) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      (2 : ℚ) ≤ rankProb P x m * (r₀ : ℚ) ∧
      (r₀ : ℚ) ≤ 2 / rankProb P x m + 1 ∧
      rankVar P x ≤ (r₀ : ℚ) ^ 2 + 22 * rankProb P x m * (r₀ : ℚ) ^ 3 ∧
      rankVar P x ≤ 67 * (r₀ : ℚ) ^ 2 ∧
      rankVar P x ≤ 603 / ε₁ ^ 2 := by
  let n := Fintype.card V
  let p : Fin n → ℚ := rankProb P x
  have hq_pos : 0 < p m := lt_of_lt_of_le hε hm
  have hq_le1 : p m ≤ 1 := rankProb_le_one P x m
  have hsum : ∑ k : Fin n, p k = 1 := sum_rankProb_eq_one P x
  rcases exists_nat_ceil_rat (by positivity : (0 : ℚ) < 2 / p m) with ⟨r₀, hr₀_pos, hr₀_ge, hr₀_le⟩
  have h2_le : (2 : ℚ) ≤ p m * (r₀ : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hr₀_ge (le_of_lt hq_pos)
    have hsimp : p m * (2 / p m) = 2 := mul_div_cancel₀ 2 (ne_of_gt hq_pos)
    linarith
  have hvar_m : rankVar P x ≤ ∑ k : Fin n, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 :=
    rankVar_le_sum_sq_sub P x (m.val : ℚ)
  let C : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < m.val + r₀ ∧ m.val < k.val + r₀)
  let R : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => m.val + r₀ ≤ k.val)
  let L : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val + r₀ ≤ m.val)
  have hdisj_CR : Disjoint C R := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hdisj_CRL : Disjoint (C ∪ R) L := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hC | hR
    · have a := (Finset.mem_filter.mp hC).2; omega
    · have b := (Finset.mem_filter.mp hR).2; omega
  have huniv : C ∪ R ∪ L = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, C, R, L]
    omega
  have hpart :
      ∑ k : Fin n, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 =
      (∑ k ∈ C, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2) +
      (∑ k ∈ R, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2) +
      (∑ k ∈ L, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2) := by
    conv_lhs => rw [← huniv]
    rw [Finset.sum_union hdisj_CRL, Finset.sum_union hdisj_CR]
  have hC_le : ∑ k ∈ C, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤ (r₀ : ℚ) ^ 2 := by
    have hterm : ∀ k ∈ C, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤ p k * (r₀ : ℚ) ^ 2 := by
      intro k hk
      have hb := (Finset.mem_filter.mp hk).2
      have h1 : (k.val : ℚ) - (m.val : ℚ) < (r₀ : ℚ) := by
        have : ((k.val : ℚ) : ℚ) < ((m.val + r₀ : ℕ) : ℚ) := Nat.cast_lt.mpr hb.1
        push_cast at this; linarith
      have h2 : -(r₀ : ℚ) < (k.val : ℚ) - (m.val : ℚ) := by
        have : ((m.val : ℚ) : ℚ) < ((k.val + r₀ : ℕ) : ℚ) := Nat.cast_lt.mpr hb.2
        push_cast at this; linarith
      have hsq : ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤ (r₀ : ℚ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (hlc.1 k)
    calc ∑ k ∈ C, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2
        ≤ ∑ k ∈ C, p k * (r₀ : ℚ) ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ k ∈ C, p k) * (r₀ : ℚ) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k : Fin n, p k) * (r₀ : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_nonneg (Finset.subset_univ C) fun k _ => hlc.1 k) (sq_nonneg _)
      _ = (r₀ : ℚ) ^ 2 := by rw [hsum, one_mul]
  have hR_le : ∑ k ∈ R, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤ 11 * p m * (r₀ : ℚ) ^ 3 :=
    logConcave_right_tail_sum hlc hsum m hq_pos hmode hr₀_pos h2_le
  have hL_le : ∑ k ∈ L, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 ≤ 11 * p m * (r₀ : ℚ) ^ 3 := by
    let pRev : Fin n → ℚ := fun k => p ⟨n - 1 - k.val, by have := k.isLt; omega⟩
    let mRev : Fin n := ⟨n - 1 - m.val, by have := m.isLt; omega⟩
    have hsum_rev : ∑ k : Fin n, pRev k = 1 := by
      rw [← hsum]
      refine Finset.sum_bij (fun k _ => ⟨n - 1 - k.val, by have := k.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq => by
          have hv := congrArg Fin.val heq; dsimp at hv
          have := k₁.isLt; have := k₂.isLt; exact Fin.ext (by omega))
        (fun k _ => ⟨⟨n - 1 - k.val, by have := k.isLt; omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; have := k.isLt; omega)⟩)
        (fun _ _ => rfl)
    have hpmRev : pRev mRev = p m := by
      dsimp [pRev, mRev]
      congr 1; exact Fin.ext (by dsimp; have := m.isLt; omega)
    have hL_eq :
        ∑ k ∈ L, p k * ((k.val : ℚ) - (m.val : ℚ)) ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => mRev.val + r₀ ≤ k.val),
          pRev k * ((k.val : ℚ) - (mRev.val : ℚ)) ^ 2 := by
      refine Finset.sum_bij (fun k _ => ⟨n - 1 - k.val, by have := k.isLt; omega⟩)
        (fun k hk => by
          have hkm : k.val + r₀ ≤ m.val := (Finset.mem_filter.mp hk).2
          have := m.isLt; have := k.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [mRev]; omega⟩)
        (fun k₁ _ k₂ _ heq => by
          have hv := congrArg Fin.val heq; dsimp at hv
          have := k₁.isLt; have := k₂.isLt; exact Fin.ext (by omega))
        (fun k hk => by
          have hkm : mRev.val + r₀ ≤ k.val := (Finset.mem_filter.mp hk).2
          have := m.isLt; have := k.isLt
          refine ⟨⟨n - 1 - k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [mRev] at hkm ⊢; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
        (fun k _ => by
          have hklt := k.isLt; have hmlt := m.isLt
          have hp_eq : p k = pRev ⟨n - 1 - k.val, by omega⟩ := by
            dsimp [pRev]; congr 1; exact Fin.ext (by dsimp; omega)
          have hcast1 : ((n - 1 - k.val : ℕ) : ℚ) = (n : ℚ) - 1 - (k.val : ℚ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          have hcast2 : ((n - 1 - m.val : ℕ) : ℚ) = (n : ℚ) - 1 - (m.val : ℚ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          dsimp only [mRev]
          rw [hp_eq, hcast1, hcast2]
          ring)
    rw [hL_eq]
    have hlc_rev : IsLogConcaveSeq pRev := isLogConcaveSeq_rev hlc
    have hrt := logConcave_right_tail_sum hlc_rev hsum_rev mRev
      (by rw [hpmRev]; exact hq_pos)
      (fun k => by rw [hpmRev]; exact hmode ⟨n - 1 - k.val, by have := k.isLt; omega⟩)
      hr₀_pos
      (by rw [hpmRev]; exact h2_le)
    rwa [hpmRev] at hrt
  have hvar_22 : rankVar P x ≤ (r₀ : ℚ) ^ 2 + 22 * p m * (r₀ : ℚ) ^ 3 := by
    linarith
  rcases log_concave_variance_bound hε hm hq_le1 (Nat.cast_nonneg r₀) hr₀_le with ⟨h67, h603q, h603e⟩
  exact ⟨r₀, hr₀_pos, h2_le, hr₀_le, hvar_22, le_trans hvar_22 h67,
    le_trans (le_trans hvar_22 h67) (le_trans h603q h603e)⟩

/-- **Corollary 6(3) / AK25b Quantitative Chebyshev Anti-Concentration Lower Bound**:
For any finite poset `P`, vertex `x`, and $0 < \varepsilon_2 \le \frac{1}{12}$, if
$\mathbb{P}_P[\sigma(x) = k] \le \varepsilon_2$ for all ranks $k$, then
$\operatorname{Var}_P(\sigma(x)) > \frac{1}{288 \, \varepsilon_2^2}$. -/
theorem rankVar_gt_of_max_rankProb_le {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x : V) {ε₂ : ℚ}
    (hε_pos : 0 < ε₂) (hε_hi : ε₂ ≤ (1 : ℚ) / 12)
    (hmax : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ ε₂) :
    1 / (288 * ε₂ ^ 2) < rankVar P x := by
  classical
  have hε_ne : ε₂ ≠ 0 := ne_of_gt hε_pos
  let qb : ℚ := 1 / (4 * ε₂) - 1
  have hqb_ge2 : (2 : ℚ) ≤ qb := by
    dsimp [qb]
    have h4 : 4 * ε₂ ≤ 1 / 3 := by linarith
    have hinv : (3 : ℚ) ≤ 1 / (4 * ε₂) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < 4 * ε₂)]; linarith
    linarith
  have hex : ∃ n : ℕ, qb < (n : ℚ) := exists_nat_gt qb
  let N : ℕ := Nat.find hex
  have hN_gt : qb < (N : ℚ) := Nat.find_spec hex
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hz : N = 0 := by omega
    rw [hz, Nat.cast_zero] at hN_gt
    linarith
  let r : ℕ := N - 1
  have hr_le : (r : ℚ) ≤ qb := le_of_not_gt (Nat.find_min hex (by omega : r < N))
  have hr_gt : qb - 1 < (r : ℚ) := by
    have hcast : (N : ℚ) = (r : ℚ) + 1 := by
      have : N = r + 1 := by omega
      exact_mod_cast this
    linarith
  have hr_gt_12 : 1 / (12 * ε₂) < (r : ℚ) := by
    have h6 : 6 * ε₂ ≤ 1 / 2 := by linarith
    have hinv : (2 : ℚ) ≤ 1 / (6 * ε₂) := by
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < 6 * ε₂)]; linarith
    have hdiff : qb - 1 - 1 / (12 * ε₂) = 1 / (6 * ε₂) - 2 := by
      dsimp [qb]; field_simp; ring
    linarith
  have hr_2eps : 2 * (r : ℚ) * ε₂ < 1 / 2 := by
    have hmul : 2 * (r : ℚ) * ε₂ ≤ 2 * qb * ε₂ := by
      have h1 := mul_le_mul_of_nonneg_left hr_le (by norm_num : (0 : ℚ) ≤ 2)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hε_pos)
    have hsimp : 2 * qb * ε₂ = 1 / 2 - 2 * ε₂ := by
      dsimp [qb]; field_simp; ring
    linarith
  let μ := avgRank0 P x
  let pIn : Fin (Fintype.card V) → Prop :=
    fun k => -(r : ℚ) < (k.val : ℚ) - μ ∧ (k.val : ℚ) - μ < (r : ℚ)
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter pIn
  let Sout : Finset (Fin (Fintype.card V)) := Finset.univ.filter (fun k => ¬ pIn k)
  have hS_card : S.card ≤ 2 * r := by
    by_cases hS0 : S.card = 0
    · omega
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let kMin := (S.image Fin.val).min' (hSne.image Fin.val)
      let kMax := (S.image Fin.val).max' (hSne.image Fin.val)
      rcases Finset.mem_image.mp (Finset.min'_mem (S.image Fin.val) (hSne.image Fin.val))
        with ⟨a, haS, ha_eq⟩
      rcases Finset.mem_image.mp (Finset.max'_mem (S.image Fin.val) (hSne.image Fin.val))
        with ⟨b, hbS, hb_eq⟩
      have ha_in := (Finset.mem_filter.mp haS).2
      have hb_in := (Finset.mem_filter.mp hbS).2
      dsimp only [pIn] at ha_in hb_in
      have hab_le : a.val ≤ b.val := by
        rw [ha_eq, hb_eq]
        exact Finset.min'_le (S.image Fin.val) kMax (Finset.max'_mem (S.image Fin.val) (hSne.image Fin.val))
      have hab_lt : (b.val : ℚ) - (a.val : ℚ) < 2 * (r : ℚ) := by linarith [ha_in.1, hb_in.2]
      have hab_nat : b.val - a.val < 2 * r := by
        have hq : ((b.val - a.val : ℕ) : ℚ) < ((2 * r : ℕ) : ℚ) := by
          rw [Nat.cast_sub hab_le]; push_cast; exact hab_lt
        exact Nat.cast_lt.mp hq
      have hcard_le : S.card ≤ b.val - a.val + 1 := by
        rw [← Finset.card_range (b.val - a.val + 1)]
        refine Finset.card_le_card_of_injOn (fun k => k.val - a.val)
          (fun k hk => by
            rw [Finset.mem_coe] at hk ⊢
            have hge : a.val ≤ k.val := by
              rw [ha_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem Fin.val hk)
            have hle : k.val ≤ b.val := by
              rw [hb_eq]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem Fin.val hk)
            exact Finset.mem_range.mpr (by dsimp; omega))
          (fun k₁ hk₁ k₂ hk₂ heq => by
            rw [Finset.mem_coe] at hk₁ hk₂
            dsimp only at heq
            have hge1 : a.val ≤ k₁.val := by
              rw [ha_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem Fin.val hk₁)
            have hge2 : a.val ≤ k₂.val := by
              rw [ha_eq]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem Fin.val hk₂)
            exact Fin.ext (by omega))
      omega
  have hmass_S : ∑ k ∈ S, rankProb P x k < 1 / 2 := by
    calc ∑ k ∈ S, rankProb P x k
        ≤ ∑ _ ∈ S, ε₂ := Finset.sum_le_sum fun k _ => hmax k
      _ = (S.card : ℚ) * ε₂ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * r : ℕ) : ℚ) * ε₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_card) (le_of_lt hε_pos)
      _ = 2 * (r : ℚ) * ε₂ := by push_cast; ring
      _ < 1 / 2 := hr_2eps
  have hsplit_prob := sum_filter_split (Finset.univ : Finset (Fin (Fintype.card V))) pIn (rankProb P x)
  rw [sum_rankProb_eq_one] at hsplit_prob
  have hmass_out : (1 / 2 : ℚ) < ∑ k ∈ Sout, rankProb P x k := by
    change (1 / 2 : ℚ) < ∑ k ∈ Finset.univ.filter (fun k => ¬ pIn k), rankProb P x k
    linarith
  have hsplit_var := sum_filter_split (Finset.univ : Finset (Fin (Fintype.card V))) pIn
    (fun k => rankProb P x k * ((k.val : ℚ) - μ) ^ 2)
  have hS_nn : 0 ≤ ∑ k ∈ S, rankProb P x k * ((k.val : ℚ) - μ) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (rankProb_nonneg P x k) (sq_nonneg _)
  have hout_ge : (∑ k ∈ Sout, rankProb P x k) * (r : ℚ) ^ 2 ≤
      ∑ k ∈ Sout, rankProb P x k * ((k.val : ℚ) - μ) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hnot : ¬ pIn k := (Finset.mem_filter.mp hk).2
    have hsq : (r : ℚ) ^ 2 ≤ ((k.val : ℚ) - μ) ^ 2 := by
      dsimp [pIn] at hnot
      by_cases h1 : -(r : ℚ) < (k.val : ℚ) - μ
      · have h2 : (r : ℚ) ≤ (k.val : ℚ) - μ := le_of_not_gt fun hlt => hnot ⟨h1, hlt⟩
        nlinarith
      · have h2 : (k.val : ℚ) - μ ≤ -(r : ℚ) := le_of_not_gt h1
        nlinarith
    exact mul_le_mul_of_nonneg_left hsq (rankProb_nonneg P x k)
  have hr_pos : (0 : ℚ) < (r : ℚ) := lt_trans (by positivity) hr_gt_12
  have hsq_gt : (1 / (12 * ε₂)) ^ 2 < (r : ℚ) ^ 2 := by
    nlinarith [hr_gt_12, show (0 : ℚ) < 1 / (12 * ε₂) by positivity]
  have hhalf_lt : (1 / 2 : ℚ) * (1 / (12 * ε₂)) ^ 2 < (∑ k ∈ Sout, rankProb P x k) * (r : ℚ) ^ 2 := by
    have h1 : (1 / 2 : ℚ) * (1 / (12 * ε₂)) ^ 2 < (1 / 2 : ℚ) * (r : ℚ) ^ 2 :=
      mul_lt_mul_of_pos_left hsq_gt (by norm_num)
    have h2 : (1 / 2 : ℚ) * (r : ℚ) ^ 2 < (∑ k ∈ Sout, rankProb P x k) * (r : ℚ) ^ 2 :=
      mul_lt_mul_of_pos_right hmass_out (sq_pos_of_pos hr_pos)
    exact lt_trans h1 h2
  have h288 : (1 / 2 : ℚ) * (1 / (12 * ε₂)) ^ 2 = 1 / (288 * ε₂ ^ 2) := by
    field_simp; ring
  have hvar_eq : rankVar P x =
      (∑ k ∈ S, rankProb P x k * ((k.val : ℚ) - μ) ^ 2) +
      (∑ k ∈ Sout, rankProb P x k * ((k.val : ℚ) - μ) ^ 2) := by
    unfold rankVar
    exact hsplit_var.symm
  linarith

/-- **Factor-of-Two `4 * V_max + 4` Conditioning Averaging Contradiction (Fixes AK25b's Dropped `P(R) ≥ 1/2` Factor)**:
For $0 < \varepsilon_1 \le 1$ and $E \ge 1680 / \varepsilon_1$,
$2(4 \cdot \frac{603}{\varepsilon_1^2} + 4) < \frac{1}{288 (\varepsilon_1 / 1680)^2}$,
so on any finite poset `Q` with nonempty `A'`, $|A_0| \le 2|A'|$, and variance-sum bound
$\frac{1}{2}\sum_{x \in A'} \operatorname{Var}_Q(\sigma(x)) \le |A_0| \cdot \frac{603}{\varepsilon_1^2}$,
strictly more than $|A'| / 2$ vertices of `A'` admit a rank of probability $> 1 / E$. -/
theorem variance_averaging_exists_heavy_mode {V : Type u} [Fintype V] [DecidableEq V]
    (Q : FinPoset V) (A₀ A' : Finset V) {ε₁ : ℚ} {E : ℕ}
    (hε_pos : 0 < ε₁) (hε_le : ε₁ ≤ 1)
    (hE : (1680 : ℚ) / ε₁ ≤ (E : ℚ))
    (hA'_ne : A'.Nonempty) (hcard : A₀.card ≤ 2 * A'.card)
    (hvar : (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ (A₀.card : ℚ) * (603 / ε₁ ^ 2)) :
    2 * (4 * (603 / ε₁ ^ 2) + 4) < 1 / (288 * (ε₁ / 1680) ^ 2) ∧
    2 * (A'.filter (fun x => ∀ k : Fin (Fintype.card V),
        rankProb Q x k ≤ 1 / (E : ℚ))).card < A'.card := by
  have hε2_pos : 0 < ε₁ ^ 2 := sq_pos_of_pos hε_pos
  have hε2_le1 : ε₁ ^ 2 ≤ 1 := by nlinarith
  have hsep : 2 * (4 * (603 / ε₁ ^ 2) + 4) < 1 / (288 * (ε₁ / 1680) ^ 2) := by
    have h4 : (4 : ℚ) ≤ 4 / ε₁ ^ 2 := by
      rw [le_div_iff₀ hε2_pos]; linarith
    have hlhs : 2 * (4 * (603 / ε₁ ^ 2) + 4) ≤ (2 * (4 * 603 + 4) : ℚ) / ε₁ ^ 2 := by
      have hid : (2 * (4 * 603 + 4) : ℚ) / ε₁ ^ 2 = 2 * (4 * (603 / ε₁ ^ 2) + 4 / ε₁ ^ 2) := by ring
      rw [hid]; linarith
    have hnum : (2 * (4 * 603 + 4) : ℚ) < 1680 ^ 2 / 288 := by norm_num
    have hmul : (2 * (4 * 603 + 4) : ℚ) / ε₁ ^ 2 < (1680 ^ 2 / 288 : ℚ) / ε₁ ^ 2 :=
      div_lt_div_of_pos_right hnum hε2_pos
    have hrhs : (1680 ^ 2 / 288 : ℚ) / ε₁ ^ 2 = 1 / (288 * (ε₁ / 1680) ^ 2) := by
      field_simp
    linarith
  refine ⟨hsep, ?_⟩
  let A'' := A'.filter (fun x => ∀ k : Fin (Fintype.card V), rankProb Q x k ≤ 1 / (E : ℚ))
  by_contra hnot
  have hA''_ge : A'.card ≤ 2 * A''.card := by dsimp only [A'']; omega
  have hA'_pos : 0 < A'.card := Finset.card_pos.mpr hA'_ne
  have hA''_ne : A''.Nonempty := Finset.card_pos.mp (by omega)
  have hE_pos : (0 : ℚ) < (E : ℚ) := lt_of_lt_of_le (by positivity) hE
  have hinvE : 1 / (E : ℚ) ≤ ε₁ / 1680 := by
    rw [div_le_div_iff₀ hE_pos (by norm_num : (0 : ℚ) < 1680)]
    have h1 := (div_le_iff₀ hε_pos).mp hE
    rw [mul_comm] at h1
    linarith
  have hε₂_pos : 0 < ε₁ / 1680 := by positivity
  have hε₂_hi : ε₁ / 1680 ≤ 1 / 12 := by linarith
  have hterm : ∀ x ∈ A'', 1 / (288 * (ε₁ / 1680) ^ 2) < rankVar Q x := by
    intro x hx
    have hpx := (Finset.mem_filter.mp hx).2
    exact rankVar_gt_of_max_rankProb_le Q x hε₂_pos hε₂_hi fun k => le_trans (hpx k) hinvE
  have hsum_A'' : (A''.card : ℚ) * (1 / (288 * (ε₁ / 1680) ^ 2)) < ∑ x ∈ A'', rankVar Q x := by
    have hs := Finset.sum_lt_sum_of_nonempty hA''_ne hterm
    rwa [Finset.sum_const, nsmul_eq_mul] at hs
  have hsum_sub : ∑ x ∈ A'', rankVar Q x ≤ ∑ x ∈ A', rankVar Q x :=
    sum_le_sum_of_subset_nonneg (Finset.filter_subset _ A') fun x _ => rankVar_nonneg Q x
  have hA''_pos_q : (0 : ℚ) < (A''.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA''_ne)
  have hA0_le : (A₀.card : ℚ) ≤ 4 * (A''.card : ℚ) := by
    have hnat : A₀.card ≤ 4 * A''.card := by omega
    exact_mod_cast hnat
  have h1 : (A₀.card : ℚ) * (603 / ε₁ ^ 2) ≤ 4 * (A''.card : ℚ) * (603 / ε₁ ^ 2) :=
    mul_le_mul_of_nonneg_right hA0_le (by positivity)
  have h2 : 4 * (A''.card : ℚ) * (603 / ε₁ ^ 2) <
      (1 / 2 : ℚ) * ((A''.card : ℚ) * (2 * (4 * (603 / ε₁ ^ 2) + 4))) := by
    have hid : (1 / 2 : ℚ) * ((A''.card : ℚ) * (2 * (4 * (603 / ε₁ ^ 2) + 4))) =
        4 * (A''.card : ℚ) * (603 / ε₁ ^ 2) + 4 * (A''.card : ℚ) := by ring
    rw [hid]; linarith
  have h3 : (1 / 2 : ℚ) * ((A''.card : ℚ) * (2 * (4 * (603 / ε₁ ^ 2) + 4))) <
      (1 / 2 : ℚ) * ((A''.card : ℚ) * (1 / (288 * (ε₁ / 1680) ^ 2))) := by
    have hm := mul_lt_mul_of_pos_left hsep hA''_pos_q
    linarith
  linarith

private theorem one_add_mul_le_pow_rat {x : ℚ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℚ) * x ≤ (1 + x) ^ n
  | 0 => by simp
  | k + 1 => by
    have ih := one_add_mul_le_pow_rat hx k
    have h1x : 0 ≤ 1 + x := by linarith
    have hm := mul_le_mul_of_nonneg_right ih h1x
    have hkx : 0 ≤ (k : ℚ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    linarith

private theorem one_fourth_le_one_sub_inv_pow :
    ∀ n : ℕ, 2 ≤ n → (1 / 4 : ℚ) ≤ (1 - 1 / (n : ℚ)) ^ n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      let a : ℚ := (k : ℚ)
      have ha2 : 2 ≤ a := by dsimp only [a]; exact_mod_cast hk2
      have ha_pos : 0 < a := by linarith
      have ha1_pos : 0 < a - 1 := by linarith
      have ha_add1_pos : 0 < a + 1 := by linarith
      have ha2_sub1_pos : 0 < a ^ 2 - 1 := by nlinarith
      have hbern := one_add_mul_le_pow_rat (by positivity : (0 : ℚ) ≤ 1 / (a ^ 2 - 1)) k
      have hlin : 1 + 1 / a ≤ 1 + a * (1 / (a ^ 2 - 1)) := by
        have h1 : 1 / a ≤ a / (a ^ 2 - 1) := by
          rw [div_le_div_iff₀ ha_pos ha2_sub1_pos]; nlinarith
        have h2 : a * (1 / (a ^ 2 - 1)) = a / (a ^ 2 - 1) := by ring
        linarith
      have hpow_ge : (a + 1) / a ≤ (a ^ 2 / (a ^ 2 - 1)) ^ k := by
        have hl : (a + 1) / a = 1 + 1 / a := by field_simp
        have hr : a ^ 2 / (a ^ 2 - 1) = 1 + 1 / (a ^ 2 - 1) := by field_simp; ring
        rw [hl, hr]
        exact le_trans hlin hbern
      have hfac_pos : 0 < ((a - 1) / a) ^ k * (a / (a + 1)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hfac_pos)
      have hlhs : (a + 1) / a * (((a - 1) / a) ^ k * (a / (a + 1))) = (1 - 1 / a) ^ k := by
        have h1 : (a - 1) / a = 1 - 1 / a := by field_simp
        rw [h1]; field_simp
      have hrhs : (a ^ 2 / (a ^ 2 - 1)) ^ k * (((a - 1) / a) ^ k * (a / (a + 1))) =
          (1 - 1 / (a + 1)) ^ (k + 1) := by
        have hcomb : (a ^ 2 / (a ^ 2 - 1)) * ((a - 1) / a) = a / (a + 1) := by
          have hne1 : a ^ 2 - 1 ≠ 0 := ne_of_gt ha2_sub1_pos
          have hne2 : a ≠ 0 := ne_of_gt ha_pos
          have hne3 : a + 1 ≠ 0 := ne_of_gt ha_add1_pos
          field_simp; ring
        have hsub : a / (a + 1) = 1 - 1 / (a + 1) := by field_simp; ring
        rw [← mul_assoc, ← mul_pow, hcomb, hsub, ← pow_succ]
      rw [hlhs, hrhs] at hmul
      have hcast : ((k + 1 : ℕ) : ℚ) = a + 1 := by push_cast; rfl
      rw [hcast]
      exact le_trans hih hmul

private theorem rat_pow_le_pow_right {a : ℚ} (ha : 1 ≤ a) {m n : ℕ} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, pow_succ]
    calc a ^ m ≤ a ^ (m + k) := ih
      _ = a ^ (m + k) * 1 := (mul_one _).symm
      _ ≤ a ^ (m + k) * a := mul_le_mul_of_nonneg_left ha (pow_nonneg (by linarith) _)

private theorem rat_pow_le_one {a : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, a ^ n ≤ 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ]
    calc a ^ k * a ≤ 1 * 1 := mul_le_mul (rat_pow_le_one ha0 ha1 k) ha1 ha0 zero_le_one
      _ = 1 := one_mul 1

/-- **Corollary 6(3) / AK25b §4 Quantitative Constants, Doubling-Epoch Cap `t < akTUpper E`, and Monotonicity**:
For every integer $E \ge 1$ (with $B = 8E$):
1. $\frac{4B(4B - 1)}{(4B + 1)^2} > 1 - \frac{1}{B}$ and $(1 - 1/B)^B \ge \frac{1}{4}$;
2. $\frac{4}{B} \le \frac{1}{2E}$ and $\frac{4 s_0}{2^{k_0}} \le \frac{1}{4E}$;
3. $(1 + \frac{1}{4 K_{\mathrm{BL2}} + 5})^{t - 2} < 18000 E \implies t < \texttt{akTUpper } E$;
4. $16 C_{\mathrm{AK}} T_{\mathrm{up}} \le K_{\mathrm{ML}}$ and `akRangeL` is monotone in $E$. -/
theorem ak_constants_quantitative_bounds (E : ℕ) (hE : 1 ≤ E) :
    (1 - 1 / (8 * (E : ℚ)) <
      4 * (8 * (E : ℚ)) * (4 * (8 * (E : ℚ)) - 1) / (4 * (8 * (E : ℚ)) + 1) ^ 2) ∧
    ((1 / 4 : ℚ) ≤ (1 - 1 / (8 * (E : ℚ))) ^ (8 * E)) ∧
    (4 / (8 * (E : ℚ)) ≤ (1 / (E : ℚ)) / 2) ∧
    (4 * (akS0 E : ℚ) / (2 : ℚ) ^ (akK0 E) ≤ (1 / (E : ℚ)) / 4) ∧
    (∀ t : ℕ, (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ (t - 2) < (18000 * E : ℚ) →
      t < akTUpper E) ∧
    (16 * akC E * akTUpper E ≤ akKML E) ∧
    (∀ E' : ℕ, E ≤ E' → akRangeL E ≤ akRangeL E') := by
  have hEq : (1 : ℚ) ≤ (E : ℚ) := Nat.one_le_cast.mpr hE
  have hEpos : (0 : ℚ) < (E : ℚ) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hden1 : (0 : ℚ) < 8 * (E : ℚ) := by linarith
    have hden2 : (0 : ℚ) < (4 * (8 * (E : ℚ)) + 1) ^ 2 := by positivity
    rw [lt_div_iff₀ hden2]
    have hne : (8 * (E : ℚ)) ≠ 0 := ne_of_gt hden1
    have hdiff : 4 * (8 * (E : ℚ)) * (4 * (8 * (E : ℚ)) - 1) -
        (1 - 1 / (8 * (E : ℚ))) * (4 * (8 * (E : ℚ)) + 1) ^ 2 =
        (4 * (8 * (E : ℚ)) ^ 2 + 7 * (8 * (E : ℚ)) + 1) / (8 * (E : ℚ)) := by
      field_simp; ring
    have hpos : (0 : ℚ) < (4 * (8 * (E : ℚ)) ^ 2 + 7 * (8 * (E : ℚ)) + 1) / (8 * (E : ℚ)) := by
      positivity
    linarith
  · have hcast : ((8 * E : ℕ) : ℚ) = 8 * (E : ℚ) := by push_cast; rfl
    rw [← hcast]
    exact one_fourth_le_one_sub_inv_pow (8 * E) (by omega)
  · apply le_of_eq
    field_simp; ring
  · have hpow : 16 * akS0 E * E ≤ 2 ^ (akK0 E) :=
      Nat.le_pow_clog (by decide : 1 < 2) (16 * akS0 E * E)
    have hpow_q : 16 * (akS0 E : ℚ) * (E : ℚ) ≤ (2 : ℚ) ^ (akK0 E) := by exact_mod_cast hpow
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ (akK0 E) := by positivity
    rw [div_div, div_le_div_iff₀ h2pos (by positivity : (0 : ℚ) < (E : ℚ) * 4)]
    have hlhs : 4 * (akS0 E : ℚ) * ((E : ℚ) * 4) = 16 * (akS0 E : ℚ) * (E : ℚ) := by ring
    linarith
  · intro t ht
    by_contra hnot
    have hge : akTUpper E ≤ t := Nat.le_of_not_lt hnot
    let M : ℕ := 4 * akKBL2 E + 5
    let c : ℕ := Nat.clog 2 (18000 * E)
    have hMc_le : M * c ≤ t - 2 := by
      unfold akTUpper at hge
      dsimp [M, c]; omega
    have hM_cast : (M : ℚ) = 4 * (akKBL2 E : ℚ) + 5 := by dsimp [M]; push_cast; ring
    have hM_pos : (0 : ℚ) < (M : ℚ) := by rw [hM_cast]; positivity
    have hbern := one_add_mul_le_pow_rat (by positivity : (0 : ℚ) ≤ 1 / (M : ℚ)) M
    have h2_le : (2 : ℚ) ≤ (1 + 1 / (M : ℚ)) ^ M := by
      have h1 : (M : ℚ) * (1 / (M : ℚ)) = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
      linarith
    have hclog : 18000 * E ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) (18000 * E)
    have hclog_q : (18000 * E : ℚ) ≤ (2 : ℚ) ^ c := by exact_mod_cast hclog
    have hpow_c : (2 : ℚ) ^ c ≤ ((1 + 1 / (M : ℚ)) ^ M) ^ c :=
      pow_le_pow_left₀ (by norm_num) h2_le c
    rw [← pow_mul] at hpow_c
    have hpow_t : (1 + 1 / (M : ℚ)) ^ (M * c) ≤ (1 + 1 / (M : ℚ)) ^ (t - 2) :=
      rat_pow_le_pow_right (by
        have : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
        linarith) hMc_le
    rw [← hM_cast] at ht
    linarith
  · unfold akKML
    have h1 : 16 ≤ 1280 * E := by omega
    have h2 : 16 * akC E ≤ 1280 * E * akC E := Nat.mul_le_mul_right _ h1
    exact Nat.mul_le_mul_right _ h2
  · intro E' hEE'
    have hkbl : akKBL2 E ≤ akKBL2 E' := by
      unfold akKBL2; exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hEE' 2)
    have hs0 : akS0 E ≤ akS0 E' := by unfold akS0; omega
    have hk0 : akK0 E ≤ akK0 E' := by
      unfold akK0
      have harg : 16 * akS0 E * E ≤ 16 * akS0 E' * E' :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hs0) hEE'
      exact Nat.clog_le_of_le_pow (le_trans harg (Nat.le_pow_clog (by decide : 1 < 2) _))
    have hd : akD E ≤ akD E' := Nat.mul_le_mul hs0 hk0
    have hc : akC E ≤ akC E' := by
      unfold akC
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 6000 (by omega)) hd
    have hclog18 : Nat.clog 2 (18000 * E) ≤ Nat.clog 2 (18000 * E') :=
      Nat.clog_le_of_le_pow (le_trans (Nat.mul_le_mul_left 18000 hEE')
        (Nat.le_pow_clog (by decide : 1 < 2) _))
    have ht : akTUpper E ≤ akTUpper E' := by
      unfold akTUpper
      exact Nat.add_le_add_left (Nat.mul_le_mul (by omega) hclog18) 2
    have hkml : akKML E ≤ akKML E' := by
      unfold akKML
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1280 hEE') hc) ht
    unfold akRangeL
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hkml 2)

/-- **Exact Integer Roundings of `E_one_third_at` and `E_BFT_at`**:
For every $K_2 \in \mathbb{N}$,
$E_{1/3}(K_2) = 1680 / (2 \cdot \frac{1}{6})^{K_2}$ exactly and
$E_{\mathrm{BFT}}(K_2) = \lceil 1680 / (2 \cdot \frac{2}{9})^{K_2} \rceil$. -/
theorem E_BFT_at_exact_ceil (K2 : ℕ) :
    (E_one_third_at K2 : ℚ) = 1680 / (2 * (1 / 6 : ℚ)) ^ K2 ∧
    ((E_BFT_at K2 - 1 : ℕ) : ℚ) < 1680 / (2 * (2 / 9 : ℚ)) ^ K2 ∧
    1680 / (2 * (2 / 9 : ℚ)) ^ K2 ≤ (E_BFT_at K2 : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold E_one_third_at
    have h13 : (2 * (1 / 6 : ℚ)) = (3 : ℚ)⁻¹ := by norm_num
    rw [h13, inv_pow, div_inv_eq_mul]
    push_cast; rfl
  · unfold E_BFT_at
    have h4pos : 0 < 4 ^ K2 := pow_pos (by decide) K2
    have h9pos : 1 ≤ 9 ^ K2 := Nat.one_le_pow _ _ (by decide)
    have hE_pos : 1 ≤ (1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2 := by
      apply Nat.div_pos
      · have h49 : 4 ^ K2 ≤ 9 ^ K2 := Nat.pow_le_pow_left (by decide) K2
        omega
      · exact h4pos
    have hmul_hi : 4 ^ K2 * ((1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2) ≤ 1680 * 9 ^ K2 + 4 ^ K2 - 1 :=
      Nat.mul_div_le _ _
    have hlt_nat : 4 ^ K2 * ((1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2 - 1) < 1680 * 9 ^ K2 := by
      have hsub : 4 ^ K2 * ((1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2 - 1) + 4 ^ K2 =
          4 ^ K2 * ((1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hE_pos)
      omega
    have h49 : (2 * (2 / 9 : ℚ)) ^ K2 = (4 : ℚ) ^ K2 / (9 : ℚ) ^ K2 := by
      rw [show (2 * (2 / 9 : ℚ)) = 4 / 9 by norm_num, div_pow]
    rw [h49, div_div_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℚ) < (4 : ℚ) ^ K2)]
    have hq : ((4 ^ K2 * ((1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2 - 1) : ℕ) : ℚ) <
        ((1680 * 9 ^ K2 : ℕ) : ℚ) := Nat.cast_lt.mpr hlt_nat
    push_cast at hq
    rw [mul_comm] at hq
    linarith
  · unfold E_BFT_at
    have h4pos : 0 < 4 ^ K2 := pow_pos (by decide) K2
    have h9pos : 1 ≤ 9 ^ K2 := Nat.one_le_pow _ _ (by decide)
    let N := 1680 * 9 ^ K2 + 4 ^ K2 - 1
    have hmod : 4 ^ K2 * (N / 4 ^ K2) + N % 4 ^ K2 = N := Nat.div_add_mod N (4 ^ K2)
    have hlt_mod : N % 4 ^ K2 < 4 ^ K2 := Nat.mod_lt N h4pos
    have hN : N + 1 = 1680 * 9 ^ K2 + 4 ^ K2 :=
      Nat.sub_add_cancel (by omega : 1 ≤ 1680 * 9 ^ K2 + 4 ^ K2)
    have hge_nat : 1680 * 9 ^ K2 ≤ 4 ^ K2 * (N / 4 ^ K2) := by omega
    have h49 : (2 * (2 / 9 : ℚ)) ^ K2 = (4 : ℚ) ^ K2 / (9 : ℚ) ^ K2 := by
      rw [show (2 * (2 / 9 : ℚ)) = 4 / 9 by norm_num, div_pow]
    rw [h49, div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℚ) < (4 : ℚ) ^ K2)]
    have hq : ((1680 * 9 ^ K2 : ℕ) : ℚ) ≤ ((4 ^ K2 * (N / 4 ^ K2) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hge_nat
    push_cast at hq
    dsimp [N] at hq
    rw [mul_comm ((4 : ℚ) ^ K2)] at hq
    linarith

/-- **Maximal-Pair Reduction**: Every finite poset `P` admits a completely incomparable pair of
subsets `(A₀, B₀)` with `|A₀| ≤ |B₀|` maximizing `|A| * |B|`, whence
$\pi_P(v) \le |A_0| \cdot |B_0| \le |B_0|^2$ for every vertex $v$. -/
theorem exists_max_incompPair {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) :
    ∃ A₀ B₀ : Finset V,
      (∀ a ∈ A₀, ∀ b ∈ B₀, P.incomp a b) ∧
      A₀.card ≤ B₀.card ∧
      (∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, P.incomp a b) →
        A.card * B.card ≤ A₀.card * B₀.card) ∧
      (∀ v : V, incompDeg P v ≤ A₀.card * B₀.card ∧ incompDeg P v ≤ B₀.card ^ 2) := by
  let pairs : Finset (Finset V × Finset V) :=
    ((Finset.univ : Finset V).powerset ×ˢ (Finset.univ : Finset V).powerset).filter
      (fun p => ∀ a ∈ p.1, ∀ b ∈ p.2, P.incomp a b)
  have hemp : ((∅, ∅) : Finset V × Finset V) ∈ pairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _,
      Finset.empty_mem_powerset _⟩, fun a ha => False.elim (Finset.notMem_empty a ha)⟩
  obtain ⟨⟨A₁, B₁⟩, hmem, hmax⟩ := Finset.exists_max_image pairs (fun p => p.1.card * p.2.card) ⟨(∅, ∅), hemp⟩
  have hinc₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, P.incomp a b := (Finset.mem_filter.mp hmem).2
  have hmax_all : ∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, P.incomp a b) →
      A.card * B.card ≤ A₁.card * B₁.card := by
    intro A B hAB
    have hAB_mem : (A, B) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A),
        Finset.mem_powerset.mpr (Finset.subset_univ B)⟩, hAB⟩
    exact hmax (A, B) hAB_mem
  have hdeg : ∀ v : V, incompDeg P v ≤ A₁.card * B₁.card := by
    intro v
    have hv := hmax_all {v} (incompNbhd P v) (fun a ha b hb => by
      rw [Finset.mem_singleton.mp ha]
      exact (Finset.mem_filter.mp hb).2)
    simpa [incompDeg] using hv
  by_cases hle : A₁.card ≤ B₁.card
  · refine ⟨A₁, B₁, hinc₁, hle, hmax_all, fun v => ⟨hdeg v, ?_⟩⟩
    calc incompDeg P v ≤ A₁.card * B₁.card := hdeg v
      _ ≤ B₁.card * B₁.card := Nat.mul_le_mul_right _ hle
      _ = B₁.card ^ 2 := (sq _).symm
  · have hle' : B₁.card ≤ A₁.card := by omega
    have hcomm : B₁.card * A₁.card = A₁.card * B₁.card := mul_comm _ _
    refine ⟨B₁, A₁, fun a ha b hb => P.incomp_symm (hinc₁ b hb a ha), hle',
      fun A B hAB => hcomm.symm ▸ hmax_all A B hAB, fun v => ⟨hcomm.symm ▸ hdeg v, ?_⟩⟩
    calc incompDeg P v ≤ A₁.card * B₁.card := hdeg v
      _ = B₁.card * A₁.card := hcomm.symm
      _ ≤ A₁.card * A₁.card := Nat.mul_le_mul_right _ hle'
      _ = A₁.card ^ 2 := (sq _).symm

/-- **AK25b §4 Slope-Growth Iteration Cap**:
For any integer $E \ge 1$, step count $t \in \mathbb{N}$, and rational slope sequence
$r : \mathbb{N} \to \mathbb{Q}$ satisfying initial lower bound $r_0 \ge 1 / 6000$,
stepwise geometric growth $r_{k + 1} \ge (1 + 1 / (4 K_{\mathrm{BL2}}(E) + 5)) r_k$ for $k + 2 < t$,
and upper bound $r_k < 3 E$ for $k + 1 < t$:
1. $(1 + 1 / (4 K_{\mathrm{BL2}}(E) + 5))^{t - 2} < 18000 E$;
2. $t < \texttt{akTUpper } E$. -/
theorem ak25b_slope_growth_cap (E : ℕ) (hE : 1 ≤ E) (t : ℕ) (r : ℕ → ℚ)
    (hr0 : (1 / 6000 : ℚ) ≤ r 0)
    (hstep : ∀ k : ℕ, k + 2 < t →
      (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) * r k ≤ r (k + 1))
    (hhi : ∀ k : ℕ, k + 1 < t → r k < (3 * E : ℚ)) :
    (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ (t - 2) < (18000 * E : ℚ) ∧
    t < akTUpper E := by
  have hE_q : (1 : ℚ) ≤ (E : ℚ) := Nat.one_le_cast.mpr hE
  have hbase_pos : (0 : ℚ) < 1 + 1 / (4 * (akKBL2 E : ℚ) + 5) := by positivity
  have hpow_lt : (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ (t - 2) < (18000 * E : ℚ) := by
    by_cases ht : t < 2
    · have hsub : t - 2 = 0 := by omega
      rw [hsub, pow_zero]
      linarith
    · have hgrow : ∀ j : ℕ, j + 1 < t →
          (1 / 6000 : ℚ) * (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ j ≤ r j := by
        intro j
        induction j with
        | zero =>
          intro _
          rw [pow_zero, mul_one]
          exact hr0
        | succ k ih =>
          intro hk
          have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (le_of_lt hbase_pos)
          have h2 := hstep k (by omega)
          have hrew : (1 / 6000 : ℚ) * (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ (k + 1) =
              (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) *
                ((1 / 6000 : ℚ) * (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ k) := by
            rw [pow_succ]; ring
          linarith
      have hlast := hgrow (t - 2) (by omega)
      have hlt := hhi (t - 2) (by omega)
      linarith
  exact ⟨hpow_lt, (ak_constants_quantitative_bounds E hE).2.2.2.2.1 t hpow_lt⟩

/-- Hypothesized explicit-constant quantitative range-cap premise motivated by Aires–Kahn
(`arXiv:2510.26134v1`, `AK25b`, §§2–4) for a finite poset `P` of width `≤ K` and balance
`≤ 1 / 2 - ε₀` at quantitative scale `E`. Note the scope boundary (consistent with
`BARRIERS.md`): `arXiv:2510.26134v1` §§3–4 proves asymptotic $O(\cdot)/\Omega(\cdot)$ and
sufficiently-large-constant conditioning results rather than these explicit numerical
constants verbatim, and this structure records only the assumed quantitative consequences
rather than formalizing AK25b's conditioning construction. In particular, field 2
(`unidirectional_conditioning_and_section4`) asks only for an existential finite poset `Q`
on `V` and finsets `(A', B', I_A, I_B)` obeying the listed subset, cardinality,
`Q`-incomparability, variance-sum, and §4 scalar dichotomy properties; it imposes neither
an extension relation from `P` nor an explicit conditioning event `R` (as an informal scope
disclosure in `BARRIERS.md`—not formalized as an equivalence theorem in Lean, which proves
only the forward range deduction in `ak25b_quarter_pair_range_bound` and
`ak25b_quantitative_range_bridge`—in the active regime `0 < ε₀ ≤ 1 / 2`,
`ε₁ := (2 * ε₀) ^ (K ^ 2)`, `E ≥ 1680 / ε₁`, `M := akKML E`, field 2 is logically equivalent
outside Lean to the conjectural maximum-pair cap `|B₀| ≤ 4 * M` on every nonempty oriented
maximum-product pair `(A₀, B₀)`). Structuring the hypothesis into
two fields isolates the pure-kernel conditional deductions (`ak25b_quarter_pair_range_bound`,
`ak25b_slope_growth_cap`) while scoping the §4 dichotomy to the existentially chosen
quintuple `(Q, A', B', I_A, I_B)` rather than universally quantifying over all posets on `V`:
1. (`stanley_and_modal_mass`, motivated by Stanley 1981 + AK25b Thm. 2.6) every `x : V` has
   log-concave rank distribution with modal mass `≥ (2 * ε₀) ^ (K ^ 2)`;
2. (`unidirectional_conditioning_and_section4`, motivated by AK25b Thms. 3.1–3.2 / §4
   eqs. (15), (18)–(21)) every product-maximizing cross-incomparable pair `(A₀, B₀)` with
   `A₀.Nonempty` and `|A₀| ≤ |B₀|` admits an existential finite poset `Q` on `V` (not
   constrained to extend `P` or arise from a conditioning event), subsets `A' ⊆ A₀`,
   `B' ⊆ B₀` obeying `|A₀| ≤ 2 |A'|` and `|B₀| ≤ 2 |B'|`, `Q`-incomparable spans `A' ⊆ I_A`,
   `B' ⊆ I_B` obeying `|I_A| * |I_B| ≤ 4 * |A'| * |B'|`, the variance-sum inequality
   `(1/2) ∑_{x ∈ A'} Var_Q(x) ≤ ∑_{x ∈ A'} Var_P(x)`, and whenever `2 * akKML E < |B'|`,
   both of the following hold: if `80 * E * |I_A| ≤ |I_B|`, then every `x ∈ A'` has all
   `Q`-rank probabilities `≤ 1 / E`; and if `|I_B| < 80 * E * |I_A|`, then there exist only
   two scalar consequences: a natural
   number `t` with `#{x ∈ A' | some Q-rank probability of x exceeds 1 / E} ≤ 2 * akC E * t`,
   and a rational sequence `r` with `r 0 ≥ 1 / 6000`,
   `r (k + 1) ≥ (1 + 1 / (4 * akKBL2 E + 5)) * r k` for `k + 2 < t`, and `r k < 3 * E` for
   `k + 1 < t`.
In AK25b §4 the cited argument derives such consequences from a conditioning event and a
maximal separated covering of heavy modes with stepwise slope growth; neither that
conditioning event nor that covering is defined or verified in Lean 4. The hypothesis
assumes only the existential witness and the cardinality, variance-sum, and sequence bounds
displayed above. -/
structure AK25bQuantitativeHyp {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (K : ℕ) (ε₀ : ℚ) (E : ℕ) : Prop where
  stanley_and_modal_mass :
    posetWidthLe P K →
    posetBalance P ≤ (1 : ℚ) / 2 - ε₀ →
    ∀ x : V, IsLogConcaveSeq (rankProb P x) ∧
      ∃ m : Fin (Fintype.card V), (2 * ε₀) ^ (K ^ 2) ≤ rankProb P x m
  unidirectional_conditioning_and_section4 :
    posetWidthLe P K →
    posetBalance P ≤ (1 : ℚ) / 2 - ε₀ →
    ∀ A₀ B₀ : Finset V,
      A₀.Nonempty →
      (∀ a ∈ A₀, ∀ b ∈ B₀, P.incomp a b) →
      A₀.card ≤ B₀.card →
      (∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, P.incomp a b) →
        A.card * B.card ≤ A₀.card * B₀.card) →
      ∃ (Q : FinPoset V) (A' B' I_A I_B : Finset V),
        A' ⊆ A₀ ∧ B' ⊆ B₀ ∧
        A₀.card ≤ 2 * A'.card ∧ B₀.card ≤ 2 * B'.card ∧
        A' ⊆ I_A ∧ B' ⊆ I_B ∧
        (∀ a ∈ I_A, ∀ b ∈ I_B, Q.incomp a b) ∧
        I_A.card * I_B.card ≤ 4 * (A'.card * B'.card) ∧
        (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ ∑ x ∈ A', rankVar P x ∧
        (2 * akKML E < B'.card →
          (80 * E * I_A.card ≤ I_B.card →
            ∀ x ∈ A', ∀ k : Fin (Fintype.card V), rankProb Q x k ≤ 1 / (E : ℚ)) ∧
          (I_B.card < 80 * E * I_A.card →
            ∃ (t : ℕ) (r : ℕ → ℚ),
              (A'.filter (fun x => ¬ ∀ k : Fin (Fintype.card V),
                rankProb Q x k ≤ 1 / (E : ℚ))).card ≤ 2 * akC E * t ∧
              (1 / 6000 : ℚ) ≤ r 0 ∧
              (∀ k : ℕ, k + 2 < t →
                (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) * r k ≤ r (k + 1)) ∧
              (∀ k : ℕ, k + 1 < t → r k < (3 * E : ℚ))))

/-- **AK25b Quarter-Pair Conditional Deductions (`ak25b_quarter_pair_range_bound`)**:
Cleanly separates the standalone pure-kernel conditional deductions from the enclosing
`AK25bQuantitativeHyp` witness. Given finite posets `P, Q` on `V`, finsets `A₀, B₀, A', B', I_A, I_B`,
calibrated variance parameters `0 < ε₁ ≤ 1` (`ε₁ : ℚ`) and `E : ℕ` with `1680 / ε₁ ≤ E`,
nonemptiness `A₀.Nonempty`, cardinality order `|A₀| ≤ |B₀|`, subset and exact integer half-size
guards `A' ⊆ A₀`, `|A₀| ≤ 2 |A'|`, `|B₀| ≤ 2 |B'|`, span enclosure `B' ⊆ I_B`, `(1/4)`-pair bound
`|I_A| * |I_B| ≤ 4 * |A'| * |B'|`, per-element variance bound `∀ x ∈ A₀, Var_P(x) ≤ 603 / ε₁²`,
variance-sum bound `(1/2) ∑_{x ∈ A'} Var_Q(x) ≤ ∑_{x ∈ A'} Var_P(x)`, and the §4
heavy-mode dichotomy triggered when `2 * akKML E < |B'|`, proves in pure-kernel Lean 4:
`A'.Nonempty`, `B'.Nonempty`, `|I_A| ≤ 4 |A'|`, `|B₀| ≤ 2 |I_B|`, and `|B₀| ≤ 4 * akKML E`.
(In `ak25b_quantitative_range_bridge`, the enclosing `AK25bQuantitativeHyp` witness additionally
supplies `B' ⊆ B₀`, `A' ⊆ I_A`, and `Q`-incomparability between `I_A` and `I_B`, which are not
required as standalone hypotheses of this theorem.) -/
theorem ak25b_quarter_pair_range_bound {V : Type u} [Fintype V] [DecidableEq V]
    (P Q : FinPoset V) (A₀ B₀ A' B' I_A I_B : Finset V) {ε₁ : ℚ} {E : ℕ}
    (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (hE : (1680 : ℚ) / ε₁ ≤ (E : ℚ))
    (hA₀_ne : A₀.Nonempty) (hA₀_le_B₀ : A₀.card ≤ B₀.card)
    (hA'_sub : A' ⊆ A₀)
    (hA_guard : A₀.card ≤ 2 * A'.card) (hB_guard : B₀.card ≤ 2 * B'.card)
    (hIB_sub : B' ⊆ I_B)
    (hqpair : I_A.card * I_B.card ≤ 4 * (A'.card * B'.card))
    (hvar_P : ∀ x ∈ A₀, rankVar P x ≤ 603 / ε₁ ^ 2)
    (hvar_cond : (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ ∑ x ∈ A', rankVar P x)
    (hsec4 : 2 * akKML E < B'.card →
      (80 * E * I_A.card ≤ I_B.card →
        ∀ x ∈ A', ∀ k : Fin (Fintype.card V), rankProb Q x k ≤ 1 / (E : ℚ)) ∧
      (I_B.card < 80 * E * I_A.card →
        ∃ (t : ℕ) (r : ℕ → ℚ),
          (A'.filter (fun x => ¬ ∀ k : Fin (Fintype.card V),
            rankProb Q x k ≤ 1 / (E : ℚ))).card ≤ 2 * akC E * t ∧
          (1 / 6000 : ℚ) ≤ r 0 ∧
          (∀ k : ℕ, k + 2 < t →
            (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) * r k ≤ r (k + 1)) ∧
          (∀ k : ℕ, k + 1 < t → r k < (3 * E : ℚ)))) :
    A'.Nonempty ∧ B'.Nonempty ∧ I_A.card ≤ 4 * A'.card ∧
    B₀.card ≤ 2 * I_B.card ∧ B₀.card ≤ 4 * akKML E := by
  have hA₀_pos : 0 < A₀.card := Finset.card_pos.mpr hA₀_ne
  have hA'_pos : 0 < A'.card := by omega
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp hA'_pos
  have hB'_pos : 0 < B'.card := by omega
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp hB'_pos
  have hB'_le_IB : B'.card ≤ I_B.card := Finset.card_le_card hIB_sub
  have hIA_le : I_A.card ≤ 4 * A'.card := by
    have hmul : I_A.card * B'.card ≤ (4 * A'.card) * B'.card := by
      calc I_A.card * B'.card ≤ I_A.card * I_B.card := Nat.mul_le_mul_left _ hB'_le_IB
        _ ≤ 4 * (A'.card * B'.card) := hqpair
        _ = (4 * A'.card) * B'.card := by ring
    by_contra hnot
    have hlt : (4 * A'.card) * B'.card < I_A.card * B'.card :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_le hnot) hB'_pos
    omega
  have hB₀_le_2IB : B₀.card ≤ 2 * I_B.card := by omega
  refine ⟨hA'_ne, hB'_ne, hIA_le, hB₀_le_2IB, ?_⟩
  have hE_ge1 : 1 ≤ E := by
    have h1680 : (1680 : ℚ) ≤ (E : ℚ) := by
      have h1 : (1680 : ℚ) / 1 ≤ (1680 : ℚ) / ε₁ :=
        div_le_div_of_nonneg_left (by norm_num) hε₁_pos hε₁_le
      linarith only [h1, hE]
    have hnat : 1680 ≤ E := Nat.cast_le.mp h1680
    omega
  by_contra hgt
  have hgt' : 4 * akKML E < B₀.card := Nat.lt_of_not_le hgt
  have hB'_gt : 2 * akKML E < B'.card := by omega
  have hsum_A'_le_A₀ : ∑ x ∈ A', rankVar P x ≤ ∑ x ∈ A₀, rankVar P x :=
    sum_le_sum_of_subset_nonneg hA'_sub fun x _ => rankVar_nonneg P x
  have hsum_A₀ : ∑ x ∈ A₀, rankVar P x ≤ (A₀.card : ℚ) * (603 / ε₁ ^ 2) := by
    calc ∑ x ∈ A₀, rankVar P x
        ≤ ∑ _ ∈ A₀, (603 / ε₁ ^ 2) := Finset.sum_le_sum hvar_P
      _ = (A₀.card : ℚ) * (603 / ε₁ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hheavy := (variance_averaging_exists_heavy_mode Q A₀ A' hε₁_pos hε₁_le hE hA'_ne
    hA_guard (le_trans hvar_cond (le_trans hsum_A'_le_A₀ hsum_A₀))).2
  let Lset := A'.filter (fun x => ∀ k : Fin (Fintype.card V), rankProb Q x k ≤ 1 / (E : ℚ))
  let Hset := A'.filter (fun x => ¬ ∀ k : Fin (Fintype.card V), rankProb Q x k ≤ 1 / (E : ℚ))
  rcases hsec4 hB'_gt with ⟨hcase_bigN, hcase_smallN⟩
  by_cases hN_big : 80 * E * I_A.card ≤ I_B.card
  · have hall_light := hcase_bigN hN_big
    have hL_eq : Lset = A' := by
      ext x
      simp only [Lset, Finset.mem_filter, and_iff_left_iff_imp]
      exact hall_light x
    change 2 * Lset.card < A'.card at hheavy
    rw [hL_eq] at hheavy
    omega
  · have hN_small : I_B.card < 80 * E * I_A.card := Nat.lt_of_not_ge hN_big
    rcases hcase_smallN hN_small with ⟨t, r, hcov_H, hr0, hstep, hhi⟩
    have ht_lt : t < akTUpper E := (ak25b_slope_growth_cap E hE_ge1 t r hr0 hstep hhi).2
    have hdisj_LH : Disjoint Lset Hset := by
      rw [Finset.disjoint_left]
      intro x hxL hxH
      exact (Finset.mem_filter.mp hxH).2 (Finset.mem_filter.mp hxL).2
    have hunion_LH : Lset ∪ Hset = A' := by
      ext x
      simp only [Lset, Hset, Finset.mem_union, Finset.mem_filter]
      tauto
    have hpart : Lset.card + Hset.card = A'.card := by
      rw [← Finset.card_union_of_disjoint hdisj_LH, hunion_LH]
    have hA'_lt_2H : A'.card < 2 * Hset.card := by
      change 2 * Lset.card < A'.card at hheavy
      omega
    have h2H_le : 2 * Hset.card ≤ 2 * (2 * akC E * t) := Nat.mul_le_mul_left 2 hcov_H
    have hA'_lt_4Ct : A'.card < 4 * akC E * t := by
      have hmul : 2 * (2 * akC E * t) = 4 * akC E * t := by ring
      omega
    have hN_gt : 2 * akKML E < I_B.card := lt_of_lt_of_le hB'_gt hB'_le_IB
    have hM_mul : 80 * E * (32 * akC E * akTUpper E) < 80 * E * I_A.card := by
      have hrew : 80 * E * (32 * akC E * akTUpper E) = 2 * akKML E := by
        unfold akKML; ring
      rw [hrew]
      exact lt_trans hN_gt hN_small
    have hM_gt : 32 * akC E * akTUpper E < I_A.card := Nat.lt_of_mul_lt_mul_left hM_mul
    have hA'_gt_mul : 4 * (8 * akC E * akTUpper E) < 4 * A'.card := by
      have hrew : 4 * (8 * akC E * akTUpper E) = 32 * akC E * akTUpper E := by ring
      rw [hrew]
      exact lt_of_lt_of_le hM_gt hIA_le
    have hA'_gt : 8 * akC E * akTUpper E < A'.card := Nat.lt_of_mul_lt_mul_left hA'_gt_mul
    have ht_gt_mul : (4 * akC E) * (2 * akTUpper E) < (4 * akC E) * t := by
      have hrew : (4 * akC E) * (2 * akTUpper E) = 8 * akC E * akTUpper E := by ring
      rw [hrew]
      exact lt_trans hA'_gt hA'_lt_4Ct
    have ht_gt : 2 * akTUpper E < t := Nat.lt_of_mul_lt_mul_left ht_gt_mul
    omega

/-- **Corollary 6(3) Explicit Quantitative AK25b Range Bridge**:
Under the hypothesized quantitative instantiation `AK25bQuantitativeHyp P K ε₀ E` of AK25b
(`arXiv:2510.26134v1`, §§2–4), every finite poset `P` with width `w(P) ≤ K` and balance
`δ(P) ≤ 1 / 2 - ε₀` (`0 < ε₀ ≤ 1 / 2`) satisfies `incompDeg P v ≤ akRangeL E` for every
vertex `v` whenever $E \ge 1680 / (2\varepsilon_0)^{K^2}$. The quarter-pair span bounds,
slope-growth cap `t < akTUpper E` (`ak25b_slope_growth_cap`), and heavy-mode cardinality
contradiction (`ak25b_quarter_pair_range_bound`) are proved in pure-kernel Lean 4. -/
theorem ak25b_quantitative_range_bridge {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (K : ℕ) {ε₀ : ℚ} (E : ℕ)
    (hε₀_pos : 0 < ε₀) (hε₀_hi : ε₀ ≤ (1 : ℚ) / 2)
    (hE : (1680 : ℚ) / (2 * ε₀) ^ (K ^ 2) ≤ (E : ℚ))
    (hw : posetWidthLe P K) (hbal : posetBalance P ≤ (1 : ℚ) / 2 - ε₀)
    (hAK : AK25bQuantitativeHyp P K ε₀ E) :
    ∀ v : V, incompDeg P v ≤ akRangeL E := by
  let ε₁ : ℚ := (2 * ε₀) ^ (K ^ 2)
  have hε₁_pos : 0 < ε₁ := pow_pos (by linarith) _
  have hε₁_le : ε₁ ≤ 1 := rat_pow_le_one (by linarith) (by linarith) _
  by_cases hzero : ∀ v : V, incompDeg P v = 0
  · intro v
    rw [hzero v]
    exact Nat.zero_le _
  · push_neg at hzero
    rcases hzero with ⟨v₀, hv₀_ne⟩
    rcases exists_max_incompPair P with ⟨A₀, B₀, hinc, hle, hmax, hdeg⟩
    have hA₀_ne : A₀.Nonempty := by
      apply Finset.card_pos.mp
      have h0 := (hdeg v₀).1
      have hv0_pos : 0 < incompDeg P v₀ := Nat.pos_of_ne_zero hv₀_ne
      by_contra h0A
      have hA0 : A₀.card = 0 := by omega
      rw [hA0, zero_mul] at h0
      omega
    have hA₀_lc := hAK.stanley_and_modal_mass hw hbal
    have hA₀_var : ∀ x ∈ A₀, rankVar P x ≤ 603 / ε₁ ^ 2 := by
      intro x _
      rcases hA₀_lc x with ⟨hlc, m₀, hm₀⟩
      have hne_fin : (Finset.univ : Finset (Fin (Fintype.card V))).Nonempty :=
        ⟨m₀, Finset.mem_univ m₀⟩
      obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (rankProb P x) hne_fin
      have hm_ge : ε₁ ≤ rankProb P x m := le_trans hm₀ (hm_max m₀ (Finset.mem_univ m₀))
      have hm_mode : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ rankProb P x m :=
        fun k => hm_max k (Finset.mem_univ k)
      rcases rankVar_le_of_logConcave_mode P x m hε₁_pos hm_ge hm_mode hlc with
        ⟨_, _, _, _, _, _, h603⟩
      exact h603
    rcases hAK.unidirectional_conditioning_and_section4 hw hbal A₀ B₀ hA₀_ne hinc hle hmax with
      ⟨Q, A', B', I_A, I_B, hA'_sub, _, hA_guard, hB_guard, _, hIB_sub, _, hqpair, hvar_cond, hsec4⟩
    have hB₀_le : B₀.card ≤ 4 * akKML E :=
      (ak25b_quarter_pair_range_bound P Q A₀ B₀ A' B' I_A I_B hε₁_pos hε₁_le hE
        hA₀_ne hle hA'_sub hA_guard hB_guard hIB_sub hqpair hA₀_var hvar_cond hsec4).2.2.2.2
    intro v
    calc incompDeg P v ≤ B₀.card ^ 2 := (hdeg v).2
      _ ≤ (4 * akKML E) ^ 2 := Nat.pow_le_pow_left hB₀_le 2
      _ = akRangeL E := by unfold akRangeL; ring

end QuantitativeAK25bBridge

end PosetBalance

