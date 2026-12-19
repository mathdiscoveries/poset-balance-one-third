/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.OneNeighborhood
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic

/-!
# Concrete Order-Polytope Deviation, Predecessor Window, Cauchy–Schwarz Conditioning, and Haqi Duality

Eliminates abstract `dev`/`win` parameters and bundled elementary glue from `ACPPOrderPolytopeHyp`
(Aires–Chan–Pak–Panova 2026, `arXiv:2609.30888v2`, §§5.1–5.2 & §6.4):
1. **Concrete definitions over `linearExtensions P`:**
   - `rankDiffVar P x y` ($\mathrm{Var}_{\sigma \in \mathcal{E}(P)}(\sigma(x) - \sigma(y)) \in \mathbb{Q}$);
   - `orderPolytopeVar P x y` ($\mathrm{Var}_{F \sim \mathrm{Unif}(\mathcal{O}(P))}((n + 1)(F_x - F_y)) \in \mathbb{Q}$,
     exact law-of-total-variance formula summing `rankDiffVar` and the Beta order-statistic spacing
     variance $|\sigma(x) - \sigma(y)|(n + 1 - |\sigma(x) - \sigma(y)|) / (n + 2)$);
   - `orderPolytopeDev P x y` ($\sqrt{\mathrm{orderPolytopeVar}\,P\,x\,y} \in \mathbb{R}$);
   - `acppWindow P x` ($a_x = (n + 1)\mathbb{E}[F_x - \max_{y \prec x} F_y]
     = \mathbb{E}[f(x) - \max_{y \prec x} f(y)] \in \mathbb{Q}$, matching ACPP Lemma 5.3).
2. **Unconditional pure-kernel proofs of all elementary and discrete-fiber statements:**
   - `orderPolytopeDev_pos` (`x ≠ y → 0 < orderPolytopeDev P x y`) and `orderPolytopeDev_symm`;
   - `acppWindow_ge_one` (`1 ≤ (acppWindow P x : ℝ)`, ACPP Lemma 5.3 part 1);
   - `acppWindow_div_sqrt3_le_orderPolytopeDev` (`x ≠ y → (acppWindow P x : ℝ) / √3 ≤ orderPolytopeDev P x y`,
     ACPP Lemma 5.3 part 2 / AK25a eq. (24), proved purely combinatorially via exact single-vertex
     deletion fiber-variance polynomial identities and weighted Cauchy–Schwarz);
   - `cond_height_cauchy_schwarz` (conditioning shift bound for every poset extension `Q` of `P`,
     proved for both `√(rankDiffVar P s t)` and `orderPolytopeDev P s t` via finite Cauchy–Schwarz).
3. **Standalone atomic external hypotheses:**
   - `HaqiIdealHyp V` (Haqi 2026, `arXiv:2608.12678`, Theorem 4.1 unweighted ideal inequality,
     quantified over all finite posets `Q` on `V`), together with the pure-kernel duality proof
     `haqi_ideal_gap_bound` of ACPP Lemma 5.5;
   - `ACPPOrderPolytopeHyp P` (4 atomic external order-polytope fields: `log_concave_balance`,
     `log_concave_tail`, `window_antichain_sum`, and height-ordered `shepp_correlation`, each
     referencing its exact ACPP / Lovász–Vempala / Aires–Kahn / Shepp source statement).

Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section ConcreteDefs

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Discrete variance of the rank difference `σ(x) - σ(y)` under a uniformly random
linear extension `σ ∈ linearExtensions P` (exact rational value in `ℚ`). -/
def rankDiffVar (P : FinPoset V) (x y : V) : ℚ :=
  (∑ σ ∈ linearExtensions P,
    ((((σ x).val : ℚ) - ((σ y).val : ℚ)) - (avgRank0 P x - avgRank0 P y)) ^ 2) /
    (extCount P : ℚ)

/-- Exact order-polytope variance `Var_{F ~ Unif(O(P))}((n + 1)(F_x - F_y))` expressed
combinatorially over `linearExtensions P` via the law of total variance and the Beta order-statistic
spacing identity `Var((n + 1)(F_x - F_y) | σ) = k (n + 1 - k) / (n + 2)` where
`k = |σ(x) - σ(y)|` and `n = |V|` (ACPP `arXiv:2609.30888v2`, §5.1). -/
def orderPolytopeVar (P : FinPoset V) (x y : V) : ℚ :=
  rankDiffVar P x y +
    (∑ σ ∈ linearExtensions P,
      |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
        ((Fintype.card V : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) /
        ((Fintype.card V : ℚ) + 2)) /
      (extCount P : ℚ)

/-- Order-polytope standard deviation `dev_P(x, y) := √Var_{F ~ Unif(O(P))}((n + 1)(F_x - F_y))`
(ACPP `arXiv:2609.30888v2`, §5.1). -/
noncomputable def orderPolytopeDev (P : FinPoset V) (x y : V) : ℝ :=
  Real.sqrt (orderPolytopeVar P x y : ℝ)

/-- Predecessor-gap window parameter `a_x = (n + 1) E[F_x - max_{y ≺ x} F_y] = E[f(x) - max_{y ≺ x} f(y)]`
(with empty maximum `0` and 1-indexed rank `f(z) = σ(z) + 1`; equals `win(x) / 2` in Aires–Kahn 2025a
eq. (6) and `a_x` in ACPP `arXiv:2609.30888v2`, §5.2 & Lemma 5.3). -/
def acppWindow (P : FinPoset V) (x : V) : ℚ :=
  (∑ σ ∈ linearExtensions P,
    ((((σ x).val + 1 : ℕ) : ℚ) -
      (((Finset.univ.filter (fun y : V => P.lt y x)).sup (fun y => (σ y).val + 1) : ℕ) : ℚ))) /
    (extCount P : ℚ)

/-- **Atomic external order-polytope inequalities of ACPP (`ACPPOrderPolytopeHyp`)**
(Aires–Chan–Pak–Panova 2026, `arXiv:2609.30888v2`, Lemmas 5.1–5.4), stated directly over the
concrete order-polytope standard deviation `orderPolytopeDev P` and predecessor-gap window
`acppWindow P`. Every elementary/discrete inequality previously bundled in this structure
(`orderPolytopeDev_pos`, `orderPolytopeDev_symm`, `acppWindow_ge_one`,
`acppWindow_div_sqrt3_le_orderPolytopeDev`, `cond_height_cauchy_schwarz`) is proved unconditionally
in pure-kernel Lean 4, and Haqi's ideal theorem is split out into `HaqiIdealHyp`. -/
structure ACPPOrderPolytopeHyp (P : FinPoset V) : Prop where
  /-- ACPP Lem. 5.1 (`arXiv:2509.11549`, Cor. 5.1(a)) + Lem. 5.2 eq. (5.1)
  (Lovász–Vempala 2007, Lems. 5.4 and 5.5(a)). -/
  log_concave_balance :
    ∀ x y : V, x ≠ y →
      Real.exp (-1) - |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| / orderPolytopeDev P x y ≤
        (pairBalance P x y : ℝ)
  /-- ACPP Lem. 5.1 (`arXiv:2509.11549`, Cor. 5.1(a)) + Lem. 5.2 eq. (5.2)
  (Lovász–Vempala 2007, Lem. 5.7). -/
  log_concave_tail :
    ∀ x y : V, avgRank0 P x < avgRank0 P y →
      (pairProb P y x : ℝ) ≤
        Real.exp (1 - ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / orderPolytopeDev P x y)
  /-- ACPP Lem. 5.3 part 3 (`arXiv:2509.11549`, Thm. 2.9): `∑_{x ∈ B} a_x ≥ |B|² / 2` on every
  antichain `B`. -/
  window_antichain_sum :
    ∀ B : Finset V, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y) →
      (B.card : ℝ) ^ 2 / 2 ≤ ∑ x ∈ B, (acppWindow P x : ℝ)
  /-- ACPP Lem. 5.4 (Shepp 1982, Sec. 2 continuous XYZ / FKG correlation inequality), restricted
  to height-ordered triples `h(x) ≤ h(y) ≤ h(z)`. -/
  shepp_correlation :
    ∀ x y z : V, avgRank0 P x ≤ avgRank0 P y → avgRank0 P y ≤ avgRank0 P z →
      orderPolytopeDev P x z ^ 2 ≤ orderPolytopeDev P x y ^ 2 + orderPolytopeDev P y z ^ 2

end ConcreteDefs

/-- **Standalone Haqi Ideal Inequality (`HaqiIdealHyp`)**
(A. Haqi, *On the gap of finite posets*, `arXiv:2608.12678`, Theorem 4.1 unweighted form;
formerly Kahn's ideal conjecture; combined with order duality in ACPP `arXiv:2609.30888v2`,
Lemma 5.5). Quantified over all finite posets `Q` on `V` and all nonempty order ideals `I` of `Q`. -/
def HaqiIdealHyp (V : Type u) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (Q : FinPoset V) (I : Finset V), I.Nonempty →
    (∀ x y : V, y ∈ I → Q.lt x y → x ∈ I) →
    ∃ x ∈ I, (∀ y ∈ I, ¬ Q.lt x y) ∧
      (I.card : ℝ) - ((I.filter (fun u => ∀ v ∈ I, ¬ Q.lt u v)).card : ℝ) ≤ (avgRank0 Q x : ℝ)

section ElementaryProperties

variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ a ∈ s, f a * g a) ^ 2 ≤ (∑ a ∈ s, f a ^ 2) * (∑ a ∈ s, g a ^ 2) := by
  let A : ℝ := ∑ a ∈ s, f a ^ 2
  let B : ℝ := ∑ a ∈ s, f a * g a
  let C : ℝ := ∑ a ∈ s, g a ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  by_cases hA0 : A = 0
  · have hf0 : ∀ a ∈ s, f a = 0 := by
      intro a ha
      have hsq0 : f a ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (f b))).mp hA0 a ha
      exact sq_eq_zero_iff.mp hsq0
    have hB0 : B = 0 := Finset.sum_eq_zero fun a ha => by rw [hf0 a ha, zero_mul]
    show B ^ 2 ≤ A * C
    rw [hA0, hB0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hnn : 0 ≤ ∑ a ∈ s, (B * f a - A * g a) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    have hexp : ∑ a ∈ s, (B * f a - A * g a) ^ 2 = A * (A * C - B ^ 2) := by
      have h1 : ∀ a : α, (B * f a - A * g a) ^ 2 =
          B ^ 2 * f a ^ 2 - 2 * A * B * (f a * g a) + A ^ 2 * g a ^ 2 := fun a => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change B ^ 2 * A - 2 * A * B * B + A ^ 2 * C = A * (A * C - B ^ 2)
      ring
    rw [hexp] at hnn
    have hdiff : 0 ≤ A * C - B ^ 2 := nonneg_of_mul_nonneg_right hnn hA_pos
    show B ^ 2 ≤ A * C
    linarith

theorem rankDiffVar_nonneg (P : FinPoset V) (x y : V) : 0 ≤ rankDiffVar P x y := by
  unfold rankDiffVar
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem rankDiffVar_symm (P : FinPoset V) (x y : V) :
    rankDiffVar P x y = rankDiffVar P y x := by
  unfold rankDiffVar
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem rankDiffVar_le_orderPolytopeVar (P : FinPoset V) (x y : V) :
    rankDiffVar P x y ≤ orderPolytopeVar P x y := by
  unfold orderPolytopeVar
  have hbeta_nn : 0 ≤ (∑ σ ∈ linearExtensions P,
      |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
        ((Fintype.card V : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) /
        ((Fintype.card V : ℚ) + 2)) / (extCount P : ℚ) := by
    refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Nat.cast_nonneg _)
    have hx : ((σ x).val : ℚ) < (Fintype.card V : ℚ) := Nat.cast_lt.mpr (σ x).isLt
    have hy : ((σ y).val : ℚ) < (Fintype.card V : ℚ) := Nat.cast_lt.mpr (σ y).isLt
    have hx0 : (0 : ℚ) ≤ ((σ x).val : ℚ) := Nat.cast_nonneg _
    have hy0 : (0 : ℚ) ≤ ((σ y).val : ℚ) := Nat.cast_nonneg _
    have hd_le : |((σ x).val : ℚ) - ((σ y).val : ℚ)| ≤ (Fintype.card V : ℚ) := by
      rw [abs_le]; constructor <;> linarith
    have hden_pos : (0 : ℚ) < (Fintype.card V : ℚ) + 2 := by positivity
    exact div_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (le_of_lt hden_pos)
  linarith

theorem orderPolytopeVar_nonneg (P : FinPoset V) (x y : V) : 0 ≤ orderPolytopeVar P x y :=
  le_trans (rankDiffVar_nonneg P x y) (rankDiffVar_le_orderPolytopeVar P x y)

theorem orderPolytopeVar_symm (P : FinPoset V) (x y : V) :
    orderPolytopeVar P x y = orderPolytopeVar P y x := by
  unfold orderPolytopeVar
  rw [rankDiffVar_symm P x y]
  congr 2
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [abs_sub_comm]

theorem orderPolytopeDev_symm (P : FinPoset V) (x y : V) :
    orderPolytopeDev P x y = orderPolytopeDev P y x := by
  unfold orderPolytopeDev
  rw [orderPolytopeVar_symm P x y]

theorem orderPolytopeVar_pos (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    0 < orderPolytopeVar P x y := by
  unfold orderPolytopeVar
  have hrd_nn : 0 ≤ rankDiffVar P x y := rankDiffVar_nonneg P x y
  have hext_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hne_ext : (linearExtensions P).Nonempty := Finset.card_pos.mp (extCount_pos P)
  have hsum_pos : 0 < ∑ σ ∈ linearExtensions P,
      |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
        ((Fintype.card V : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) /
        ((Fintype.card V : ℚ) + 2) := by
    refine Finset.sum_pos (fun σ _ => ?_) hne_ext
    have hne_val : (σ x).val ≠ (σ y).val := fun h => hne (σ.injective (Fin.ext h))
    have hlt_x : (σ x).val < Fintype.card V := (σ x).isLt
    have hlt_y : (σ y).val < Fintype.card V := (σ y).isLt
    have hd_ge1 : (1 : ℚ) ≤ |((σ x).val : ℚ) - ((σ y).val : ℚ)| := by
      rcases lt_or_gt_of_ne hne_val with h | h
      · have h1 : (1 : ℚ) ≤ ((σ y).val : ℚ) - ((σ x).val : ℚ) := by
          have : (σ x).val + 1 ≤ (σ y).val := h
          have hc : (((σ x).val + 1 : ℕ) : ℚ) ≤ ((σ y).val : ℚ) := Nat.cast_le.mpr this
          push_cast at hc; linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h1
      · have h1 : (1 : ℚ) ≤ ((σ x).val : ℚ) - ((σ y).val : ℚ) := by
          have : (σ y).val + 1 ≤ (σ x).val := h
          have hc : (((σ y).val + 1 : ℕ) : ℚ) ≤ ((σ x).val : ℚ) := Nat.cast_le.mpr this
          push_cast at hc; linarith
        rw [abs_of_nonneg (by linarith)]; exact h1
    have hd_lt : |((σ x).val : ℚ) - ((σ y).val : ℚ)| < (Fintype.card V : ℚ) := by
      have hx : ((σ x).val : ℚ) < (Fintype.card V : ℚ) := Nat.cast_lt.mpr hlt_x
      have hy : ((σ y).val : ℚ) < (Fintype.card V : ℚ) := Nat.cast_lt.mpr hlt_y
      have hx0 : (0 : ℚ) ≤ ((σ x).val : ℚ) := Nat.cast_nonneg _
      have hy0 : (0 : ℚ) ≤ ((σ y).val : ℚ) := Nat.cast_nonneg _
      rw [abs_lt]; constructor <;> linarith
    have hden_pos : (0 : ℚ) < (Fintype.card V : ℚ) + 2 := by positivity
    exact div_pos (mul_pos (by linarith) (by linarith)) hden_pos
  have hbeta_pos : 0 < (∑ σ ∈ linearExtensions P,
      |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
        ((Fintype.card V : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) /
        ((Fintype.card V : ℚ) + 2)) / (extCount P : ℚ) := div_pos hsum_pos hext_pos
  linarith

/-- Unconditional positivity of `orderPolytopeDev P x y` for every distinct pair `x ≠ y`. -/
theorem orderPolytopeDev_pos (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    0 < orderPolytopeDev P x y := by
  unfold orderPolytopeDev
  exact Real.sqrt_pos.mpr (Rat.cast_pos.mpr (orderPolytopeVar_pos P hne))

/-- Unconditional lower bound `1 ≤ acppWindow P x` (ACPP Lemma 5.3 part 1). -/
theorem acppWindow_ge_one (P : FinPoset V) (x : V) :
    (1 : ℝ) ≤ (acppWindow P x : ℝ) := by
  suffices hq : (1 : ℚ) ≤ acppWindow P x by
    have hr := Rat.cast_mono (K := ℝ) hq
    simpa using hr
  unfold acppWindow
  have hext_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  rw [le_div_iff₀ hext_pos, one_mul]
  have hterm : ∀ σ ∈ linearExtensions P,
      (1 : ℚ) ≤ (((σ x).val + 1 : ℕ) : ℚ) -
        (((Finset.univ.filter (fun y : V => P.lt y x)).sup (fun y => (σ y).val + 1) : ℕ) : ℚ) := by
    intro σ hσ
    have hsup_le : (Finset.univ.filter (fun y : V => P.lt y x)).sup (fun y => (σ y).val + 1) ≤
        (σ x).val := by
      apply Finset.sup_le
      intro y hy
      have hyx : P.lt y x := (Finset.mem_filter.mp hy).2
      exact Fin.lt_def.mp ((mem_linearExtensions.mp hσ) y x hyx)
    have hcast : (((Finset.univ.filter (fun y : V => P.lt y x)).sup (fun y => (σ y).val + 1) : ℕ) : ℚ) ≤
        ((σ x).val : ℚ) := Nat.cast_le.mpr hsup_le
    push_cast
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact hsum

end ElementaryProperties

section CondHeightCauchySchwarz

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Unconditional Conditional-Height Cauchy–Schwarz Bound (`cond_height_cauchy_schwarz`)**:
For every finite poset `P` on `V`, every poset extension `Q` of `P`, and all vertices `s, t ∈ V`,
setting `ρ = extCount Q / extCount P`, proves both the tight discrete rank-difference bound
(with `√(rankDiffVar P s t)`) and the order-polytope bound (with `orderPolytopeDev P s t`)
unconditionally in pure-kernel Lean 4 via finite Cauchy–Schwarz on `linearExtensions Q ⊆ linearExtensions P`. -/
theorem cond_height_cauchy_schwarz (P Q : FinPoset V)
    (hQ_ext : ∀ x y : V, P.lt x y → Q.lt x y) (s t : V) :
    |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
      ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))| ≤
      Real.sqrt (rankDiffVar P s t : ℝ) *
        Real.sqrt ((1 - (extCount Q : ℝ) / (extCount P : ℝ)) /
          ((extCount Q : ℝ) / (extCount P : ℝ))) ∧
    |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
      ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))| ≤
      orderPolytopeDev P s t *
        Real.sqrt ((1 - (extCount Q : ℝ) / (extCount P : ℝ)) /
          ((extCount Q : ℝ) / (extCount P : ℝ))) := by
  have hQ_sub : linearExtensions Q ⊆ linearExtensions P := fun σ hσ =>
    mem_linearExtensions.mpr fun x y hxy => (mem_linearExtensions.mp hσ) x y (hQ_ext x y hxy)
  let E := linearExtensions P
  let A := linearExtensions Q
  have heP_pos : (0 : ℝ) < (extCount P : ℝ) := Nat.cast_pos.mpr (extCount_pos P)
  have heQ_pos : (0 : ℝ) < (extCount Q : ℝ) := Nat.cast_pos.mpr (extCount_pos Q)
  have heQ_le_eP : (extCount Q : ℝ) ≤ (extCount P : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hQ_sub)
  let eP : ℝ := (extCount P : ℝ)
  let eQ : ℝ := (extCount Q : ℝ)
  let ρ : ℝ := eQ / eP
  have hρ_pos : 0 < ρ := div_pos heQ_pos heP_pos
  have hρ_le1 : ρ ≤ 1 := (div_le_one heP_pos).mpr heQ_le_eP
  let Z : (V ≃ Fin (Fintype.card V)) → ℝ := fun σ => ((σ t).val : ℝ) - ((σ s).val : ℝ)
  let μP : ℝ := (avgRank0 P t : ℝ) - (avgRank0 P s : ℝ)
  let μQ : ℝ := (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)
  have hsumP_Z : ∑ σ ∈ E, Z σ = eP * μP := by
    have heP_q : (extCount P : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos P))
    have ht : ∑ σ ∈ E, ((σ t).val : ℝ) = eP * (avgRank0 P t : ℝ) := by
      have hq : (∑ σ ∈ E, ((σ t).val : ℚ)) = (extCount P : ℚ) * avgRank0 P t := by
        unfold avgRank0; field_simp; rfl
      have hr := congrArg (Rat.cast (K := ℝ)) hq
      push_cast at hr
      exact hr
    have hs : ∑ σ ∈ E, ((σ s).val : ℝ) = eP * (avgRank0 P s : ℝ) := by
      have hq : (∑ σ ∈ E, ((σ s).val : ℚ)) = (extCount P : ℚ) * avgRank0 P s := by
        unfold avgRank0; field_simp; rfl
      have hr := congrArg (Rat.cast (K := ℝ)) hq
      push_cast at hr
      exact hr
    change ∑ σ ∈ E, (((σ t).val : ℝ) - ((σ s).val : ℝ)) = eP * ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))
    rw [Finset.sum_sub_distrib, ht, hs]; ring
  have hsumQ_Z : ∑ σ ∈ A, Z σ = eQ * μQ := by
    have heQ_q : (extCount Q : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos Q))
    have ht : ∑ σ ∈ A, ((σ t).val : ℝ) = eQ * (avgRank0 Q t : ℝ) := by
      have hq : (∑ σ ∈ A, ((σ t).val : ℚ)) = (extCount Q : ℚ) * avgRank0 Q t := by
        unfold avgRank0; field_simp; rfl
      have hr := congrArg (Rat.cast (K := ℝ)) hq
      push_cast at hr
      exact hr
    have hs : ∑ σ ∈ A, ((σ s).val : ℝ) = eQ * (avgRank0 Q s : ℝ) := by
      have hq : (∑ σ ∈ A, ((σ s).val : ℚ)) = (extCount Q : ℚ) * avgRank0 Q s := by
        unfold avgRank0; field_simp; rfl
      have hr := congrArg (Rat.cast (K := ℝ)) hq
      push_cast at hr
      exact hr
    change ∑ σ ∈ A, (((σ t).val : ℝ) - ((σ s).val : ℝ)) = eQ * ((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ))
    rw [Finset.sum_sub_distrib, ht, hs]; ring
  let Y : (V ≃ Fin (Fintype.card V)) → ℝ := fun σ => Z σ - μP
  let c : (V ≃ Fin (Fintype.card V)) → ℝ := fun σ => (if σ ∈ A then (1 : ℝ) else 0) - ρ
  have hsum_Y : ∑ σ ∈ E, Y σ = 0 := by
    change ∑ σ ∈ E, (Z σ - μP) = 0
    rw [Finset.sum_sub_distrib, hsumP_Z, Finset.sum_const, nsmul_eq_mul]
    change eP * μP - eP * μP = 0
    ring
  have hsum_ind : ∑ σ ∈ E, (if σ ∈ A then (1 : ℝ) else 0) = eQ := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hQ_sub, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  have hsum_cY : ∑ σ ∈ E, c σ * Y σ = eQ * (μQ - μP) := by
    have hsplit : ∀ σ, c σ * Y σ = (if σ ∈ A then Y σ else 0) - ρ * Y σ := fun σ => by
      dsimp only [c]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Y, mul_zero, sub_zero]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hQ_sub]
    change ∑ σ ∈ A, (Z σ - μP) = eQ * (μQ - μP)
    rw [Finset.sum_sub_distrib, hsumQ_Z, Finset.sum_const, nsmul_eq_mul]
    change eQ * μQ - eQ * μP = eQ * (μQ - μP)
    ring
  have hsum_c2 : ∑ σ ∈ E, c σ ^ 2 = eQ * (1 - ρ) := by
    have hsplit : ∀ σ, c σ ^ 2 = (1 - 2 * ρ) * (if σ ∈ A then (1 : ℝ) else 0) + ρ ^ 2 := fun σ => by
      dsimp only [c]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ind, Finset.sum_const, nsmul_eq_mul]
    have heP_ne : eP ≠ 0 := ne_of_gt heP_pos
    change (1 - 2 * (eQ / eP)) * eQ + eP * (eQ / eP) ^ 2 = eQ * (1 - eQ / eP)
    field_simp
    ring
  have hsum_Y2 : ∑ σ ∈ E, Y σ ^ 2 = eP * (rankDiffVar P s t : ℝ) := by
    have heP_q : (extCount P : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos P))
    have hq : (∑ σ ∈ E,
        ((((σ s).val : ℚ) - ((σ t).val : ℚ)) - (avgRank0 P s - avgRank0 P t)) ^ 2) =
        (extCount P : ℚ) * rankDiffVar P s t := by
      unfold rankDiffVar
      field_simp
      rfl
    have hr := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at hr
    rw [← hr]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [Y, Z, μP]; ring
  have hcs := finset_cauchy_schwarz E c Y
  rw [hsum_cY, hsum_c2, hsum_Y2] at hcs
  have hsq_le : (μQ - μP) ^ 2 ≤ (rankDiffVar P s t : ℝ) * ((1 - ρ) / ρ) := by
    have heQ2_pos : 0 < eQ ^ 2 := sq_pos_of_pos heQ_pos
    have hdiv := div_le_div_of_nonneg_right hcs (le_of_lt heQ2_pos)
    have hlhs : (eQ * (μQ - μP)) ^ 2 / eQ ^ 2 = (μQ - μP) ^ 2 := by
      have hne : eQ ≠ 0 := ne_of_gt heQ_pos
      field_simp
    have hrhs : eQ * (1 - ρ) * (eP * (rankDiffVar P s t : ℝ)) / eQ ^ 2 =
        (rankDiffVar P s t : ℝ) * ((1 - ρ) / ρ) := by
      have hneQ : eQ ≠ 0 := ne_of_gt heQ_pos
      have hneP : eP ≠ 0 := ne_of_gt heP_pos
      dsimp only [ρ]
      field_simp
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  have htight : |μQ - μP| ≤ Real.sqrt (rankDiffVar P s t : ℝ) * Real.sqrt ((1 - ρ) / ρ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Rat.cast_nonneg.mpr (rankDiffVar_nonneg P s t))]
    exact Real.sqrt_le_sqrt hsq_le
  have hdev_ge : Real.sqrt (rankDiffVar P s t : ℝ) ≤ orderPolytopeDev P s t := by
    unfold orderPolytopeDev
    exact Real.sqrt_le_sqrt (Rat.cast_mono (rankDiffVar_le_orderPolytopeVar P s t))
  exact ⟨htight, le_trans htight (mul_le_mul_of_nonneg_right hdev_ge (Real.sqrt_nonneg _))⟩

end CondHeightCauchySchwarz

section WindowToOrderPolytopeDev

variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem sum_range_nat_add_one (L : ℕ) :
    ∑ t ∈ Finset.range L, ((t + 1 : ℕ) : ℚ) = (L : ℚ) * ((L : ℚ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_range_nat_add_one_sq (L : ℕ) :
    ∑ t ∈ Finset.range L, (((t + 1 : ℕ) : ℚ) ^ 2) =
      (L : ℚ) * ((L : ℚ) + 1) * (2 * (L : ℚ) + 1) / 6 := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem sum_sq_sub_ge_mean {α : Type*} (s : Finset α) (f : α → ℚ) (μ : ℚ)
    (hs : s.Nonempty) :
    ∑ a ∈ s, (f a - (∑ b ∈ s, f b) / (s.card : ℚ)) ^ 2 ≤ ∑ a ∈ s, (f a - μ) ^ 2 := by
  let m : ℚ := (∑ b ∈ s, f b) / (s.card : ℚ)
  have hcard_ne : (s.card : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr hs))
  have hzero : ∑ a ∈ s, (f a - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [m]
    field_simp
    ring
  have hid : ∑ a ∈ s, (f a - μ) ^ 2 =
      (∑ a ∈ s, (f a - m) ^ 2) + (s.card : ℚ) * (m - μ) ^ 2 := by
    have hpt : ∀ a, (f a - μ) ^ 2 = (f a - m) ^ 2 + 2 * (m - μ) * (f a - m) + (m - μ) ^ 2 :=
      fun a => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (s.card : ℚ) * (m - μ) ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

private theorem fiber_var_ge_case1 (n L a : ℕ) (hL : 1 ≤ L) (ha : 1 ≤ a) (hbound : a + L ≤ n + 1) :
    (L : ℚ) * (((L : ℚ) + 1) ^ 2 / 12) ≤
      (∑ t ∈ Finset.range L,
        (((a + t : ℕ) : ℚ) - (∑ u ∈ Finset.range L, ((a + u : ℕ) : ℚ)) / (L : ℚ)) ^ 2) +
      (∑ t ∈ Finset.range L,
        ((a + t : ℕ) : ℚ) * ((n : ℚ) + 1 - ((a + t : ℕ) : ℚ)) / ((n : ℚ) + 2)) := by
  have hL_pos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr (by omega)
  have hL_ne : (L : ℚ) ≠ 0 := ne_of_gt hL_pos
  have hn2_pos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
  have hn2_ne : (n : ℚ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have hsum1 : ∑ t ∈ Finset.range L, ((a + t : ℕ) : ℚ) =
      (L : ℚ) * ((a : ℚ) - 1) + (L : ℚ) * ((L : ℚ) + 1) / 2 := by
    have hpt : ∀ t : ℕ, ((a + t : ℕ) : ℚ) = ((a : ℚ) - 1) + ((t + 1 : ℕ) : ℚ) := fun t => by
      push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_range_nat_add_one]
  have hsum2 : ∑ t ∈ Finset.range L, (((a + t : ℕ) : ℚ) ^ 2) =
      (L : ℚ) * ((a : ℚ) - 1) ^ 2 + 2 * ((a : ℚ) - 1) * ((L : ℚ) * ((L : ℚ) + 1) / 2) +
        (L : ℚ) * ((L : ℚ) + 1) * (2 * (L : ℚ) + 1) / 6 := by
    have hpt : ∀ t : ℕ, (((a + t : ℕ) : ℚ) ^ 2) =
        ((a : ℚ) - 1) ^ 2 + 2 * ((a : ℚ) - 1) * ((t + 1 : ℕ) : ℚ) + (((t + 1 : ℕ) : ℚ) ^ 2) :=
      fun t => by push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_nat_add_one, sum_range_nat_add_one_sq]
  have hdisc : ∑ t ∈ Finset.range L,
      (((a + t : ℕ) : ℚ) - (∑ u ∈ Finset.range L, ((a + u : ℕ) : ℚ)) / (L : ℚ)) ^ 2 =
      (L : ℚ) * ((L : ℚ) ^ 2 - 1) / 12 := by
    let m : ℚ := (∑ u ∈ Finset.range L, ((a + u : ℕ) : ℚ)) / (L : ℚ)
    change ∑ t ∈ Finset.range L, (((a + t : ℕ) : ℚ) - m) ^ 2 = _
    have hpt : ∀ t : ℕ, (((a + t : ℕ) : ℚ) - m) ^ 2 =
        (((a + t : ℕ) : ℚ) ^ 2) - 2 * m * ((a + t : ℕ) : ℚ) + m ^ 2 := fun t => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [m]
    rw [hsum2, hsum1]
    field_simp
    ring
  have hbeta : ∑ t ∈ Finset.range L,
      ((a + t : ℕ) : ℚ) * ((n : ℚ) + 1 - ((a + t : ℕ) : ℚ)) / ((n : ℚ) + 2) =
      (((n : ℚ) + 1) * (∑ t ∈ Finset.range L, ((a + t : ℕ) : ℚ)) -
        (∑ t ∈ Finset.range L, (((a + t : ℕ) : ℚ) ^ 2))) / ((n : ℚ) + 2) := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hdisc, hbeta, hsum1, hsum2]
  have hga : (0 : ℚ) ≤ ((a : ℚ) - 1) := by
    have : (1 : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr ha; linarith
  have hgb : (0 : ℚ) ≤ (n : ℚ) + 1 - (a : ℚ) - (L : ℚ) := by
    have : (a : ℚ) + (L : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast hbound
    linarith
  have hgnL : (0 : ℚ) ≤ (n : ℚ) - (L : ℚ) := by linarith
  have hid :
      ((L : ℚ) * ((L : ℚ) ^ 2 - 1) / 12 +
        (((n : ℚ) + 1) * ((L : ℚ) * ((a : ℚ) - 1) + (L : ℚ) * ((L : ℚ) + 1) / 2) -
          ((L : ℚ) * ((a : ℚ) - 1) ^ 2 + 2 * ((a : ℚ) - 1) * ((L : ℚ) * ((L : ℚ) + 1) / 2) +
            (L : ℚ) * ((L : ℚ) + 1) * (2 * (L : ℚ) + 1) / 6)) / ((n : ℚ) + 2)) -
      (L : ℚ) * (((L : ℚ) + 1) ^ 2 / 12) =
      (L : ℚ) * (((L : ℚ) + 1) * ((n : ℚ) - (L : ℚ)) / (3 * ((n : ℚ) + 2)) +
        ((a : ℚ) - 1) * ((n : ℚ) + 1 - (a : ℚ) - (L : ℚ)) / ((n : ℚ) + 2)) := by
    field_simp
    ring
  have hrhs_nn : 0 ≤ (L : ℚ) * (((L : ℚ) + 1) * ((n : ℚ) - (L : ℚ)) / (3 * ((n : ℚ) + 2)) +
      ((a : ℚ) - 1) * ((n : ℚ) + 1 - (a : ℚ) - (L : ℚ)) / ((n : ℚ) + 2)) := by
    refine mul_nonneg (le_of_lt hL_pos) (add_nonneg ?_ ?_)
    · exact div_nonneg (mul_nonneg (by positivity) hgnL) (by positivity)
    · exact div_nonneg (mul_nonneg hga hgb) (le_of_lt hn2_pos)
  linarith

private theorem fiber_var_ge_case3 (n m1 m2 : ℕ) (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hbound : m1 + m2 ≤ n) :
    let L : ℕ := m1 + m2
    let d : ℕ → ℚ := fun t => if t < m1 then -((m1 - t : ℕ) : ℚ) else ((t - m1 + 1 : ℕ) : ℚ)
    (L : ℚ) * (((L : ℚ) + 1) ^ 2 / 12) ≤
      (∑ t ∈ Finset.range L, (d t - (∑ u ∈ Finset.range L, d u) / (L : ℚ)) ^ 2) +
      (∑ t ∈ Finset.range L, |d t| * ((n : ℚ) + 1 - |d t|) / ((n : ℚ) + 2)) := by
  intro L d
  have hL_pos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr (by dsimp only [L]; omega)
  have hL_ne : (L : ℚ) ≠ 0 := ne_of_gt hL_pos
  have hn2_pos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
  have hn2_ne : (n : ℚ) + 2 ≠ 0 := ne_of_gt hn2_pos
  have hsplit : ∀ f : ℕ → ℚ,
      ∑ t ∈ Finset.range L, f t =
        (∑ t ∈ Finset.range m1, f t) + (∑ t ∈ Finset.range m2, f (m1 + t)) :=
    fun f => Finset.sum_range_add f m1 m2
  have hsum_neg : ∑ t ∈ Finset.range m1, d t = -((m1 : ℚ) * ((m1 : ℚ) + 1) / 2) := by
    have h1 : ∑ t ∈ Finset.range m1, d t = ∑ t ∈ Finset.range m1, -((m1 - t : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < m1 := Finset.mem_range.mp ht
      simp [d, hlt]
    rw [h1, Finset.sum_neg_distrib]
    congr 1
    have hrev : ∑ t ∈ Finset.range m1, ((m1 - t : ℕ) : ℚ) =
        ∑ t ∈ Finset.range m1, ((t + 1 : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun t _ => m1 - 1 - t) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
      · intro t₁ ht₁ t₂ ht₂ h
        have h1 := Finset.mem_range.mp ht₁
        have h2 := Finset.mem_range.mp ht₂
        omega
      · intro u hu
        have hu' := Finset.mem_range.mp hu
        exact ⟨m1 - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        congr 1; omega
    rw [hrev, sum_range_nat_add_one]
  have hsum_pos : ∑ t ∈ Finset.range m2, d (m1 + t) = (m2 : ℚ) * ((m2 : ℚ) + 1) / 2 := by
    have h1 : ∑ t ∈ Finset.range m2, d (m1 + t) = ∑ t ∈ Finset.range m2, ((t + 1 : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnot : ¬ (m1 + t < m1) := by omega
      simp [d, hnot]
    rw [h1, sum_range_nat_add_one]
  have hsum_d : ∑ t ∈ Finset.range L, d t =
      (m2 : ℚ) * ((m2 : ℚ) + 1) / 2 - (m1 : ℚ) * ((m1 : ℚ) + 1) / 2 := by
    rw [hsplit d, hsum_neg, hsum_pos]; ring
  have hsum_abs : ∑ t ∈ Finset.range L, |d t| =
      (m1 : ℚ) * ((m1 : ℚ) + 1) / 2 + (m2 : ℚ) * ((m2 : ℚ) + 1) / 2 := by
    rw [hsplit (fun t => |d t|)]
    have h1 : ∑ t ∈ Finset.range m1, |d t| = (m1 : ℚ) * ((m1 : ℚ) + 1) / 2 := by
      have ha : ∑ t ∈ Finset.range m1, |d t| = ∑ t ∈ Finset.range m1, ((m1 - t : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < m1 := Finset.mem_range.mp ht
        simp only [d, hlt, ↓reduceIte, abs_neg]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [ha]
      have hrev : ∑ t ∈ Finset.range m1, ((m1 - t : ℕ) : ℚ) =
          ∑ t ∈ Finset.range m1, ((t + 1 : ℕ) : ℚ) := by
        refine Finset.sum_bij (fun t _ => m1 - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := Finset.mem_range.mp ht₁
          have h2 := Finset.mem_range.mp ht₂
          omega
        · intro u hu
          have hu' := Finset.mem_range.mp hu
          exact ⟨m1 - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          congr 1; omega
      rw [hrev, sum_range_nat_add_one]
    have h2 : ∑ t ∈ Finset.range m2, |d (m1 + t)| = (m2 : ℚ) * ((m2 : ℚ) + 1) / 2 := by
      have hb : ∑ t ∈ Finset.range m2, |d (m1 + t)| = ∑ t ∈ Finset.range m2, ((t + 1 : ℕ) : ℚ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hnot : ¬ (m1 + t < m1) := by omega
        simp only [d, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [hb, sum_range_nat_add_one]
    rw [h1, h2]
  have hsum_d2 : ∑ t ∈ Finset.range L, d t ^ 2 =
      (m1 : ℚ) * ((m1 : ℚ) + 1) * (2 * (m1 : ℚ) + 1) / 6 +
      (m2 : ℚ) * ((m2 : ℚ) + 1) * (2 * (m2 : ℚ) + 1) / 6 := by
    rw [hsplit (fun t => d t ^ 2)]
    have h1 : ∑ t ∈ Finset.range m1, d t ^ 2 =
        (m1 : ℚ) * ((m1 : ℚ) + 1) * (2 * (m1 : ℚ) + 1) / 6 := by
      have ha : ∑ t ∈ Finset.range m1, d t ^ 2 = ∑ t ∈ Finset.range m1, (((m1 - t : ℕ) : ℚ) ^ 2) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < m1 := Finset.mem_range.mp ht
        simp [d, hlt]
      rw [ha]
      have hrev : ∑ t ∈ Finset.range m1, (((m1 - t : ℕ) : ℚ) ^ 2) =
          ∑ t ∈ Finset.range m1, (((t + 1 : ℕ) : ℚ) ^ 2) := by
        refine Finset.sum_bij (fun t _ => m1 - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := Finset.mem_range.mp ht₁
          have h2 := Finset.mem_range.mp ht₂
          omega
        · intro u hu
          have hu' := Finset.mem_range.mp hu
          exact ⟨m1 - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          congr 2; omega
      rw [hrev, sum_range_nat_add_one_sq]
    have h2 : ∑ t ∈ Finset.range m2, d (m1 + t) ^ 2 =
        (m2 : ℚ) * ((m2 : ℚ) + 1) * (2 * (m2 : ℚ) + 1) / 6 := by
      have hb : ∑ t ∈ Finset.range m2, d (m1 + t) ^ 2 =
          ∑ t ∈ Finset.range m2, (((t + 1 : ℕ) : ℚ) ^ 2) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hnot : ¬ (m1 + t < m1) := by omega
        simp [d, hnot]
      rw [hb, sum_range_nat_add_one_sq]
    rw [h1, h2]
  have hdisc : ∑ t ∈ Finset.range L, (d t - (∑ u ∈ Finset.range L, d u) / (L : ℚ)) ^ 2 =
      (∑ t ∈ Finset.range L, d t ^ 2) - (∑ t ∈ Finset.range L, d t) ^ 2 / (L : ℚ) := by
    let m : ℚ := (∑ u ∈ Finset.range L, d u) / (L : ℚ)
    change ∑ t ∈ Finset.range L, (d t - m) ^ 2 = _
    have hpt : ∀ t, (d t - m) ^ 2 = d t ^ 2 - 2 * m * d t + m ^ 2 := fun t => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [m]
    field_simp
    ring
  have hbeta : ∑ t ∈ Finset.range L, |d t| * ((n : ℚ) + 1 - |d t|) / ((n : ℚ) + 2) =
      (((n : ℚ) + 1) * (∑ t ∈ Finset.range L, |d t|) -
        (∑ t ∈ Finset.range L, d t ^ 2)) / ((n : ℚ) + 2) := by
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by
      have hsq : |d t| * |d t| = d t ^ 2 := by rw [← sq, sq_abs]
      linarith [mul_sub |d t| ((n : ℚ) + 1) |d t|]
  rw [hdisc, hbeta, hsum_d2, hsum_d, hsum_abs]
  have hLcast : (L : ℚ) = (m1 : ℚ) + (m2 : ℚ) := by dsimp only [L]; push_cast; rfl
  have hn_ge : (0 : ℚ) ≤ (n : ℚ) - ((m1 : ℚ) + (m2 : ℚ)) := by
    have : (m1 : ℚ) + (m2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hbound
    linarith
  have hm1_pos : (0 : ℚ) < (m1 : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm2_pos : (0 : ℚ) < (m2 : ℚ) := Nat.cast_pos.mpr (by omega)
  have hLm_ne : (m1 : ℚ) + (m2 : ℚ) ≠ 0 := by linarith
  have hid :
      (((m1 : ℚ) * ((m1 : ℚ) + 1) * (2 * (m1 : ℚ) + 1) / 6 +
          (m2 : ℚ) * ((m2 : ℚ) + 1) * (2 * (m2 : ℚ) + 1) / 6) -
        ((m2 : ℚ) * ((m2 : ℚ) + 1) / 2 - (m1 : ℚ) * ((m1 : ℚ) + 1) / 2) ^ 2 / (L : ℚ) +
        (((n : ℚ) + 1) * ((m1 : ℚ) * ((m1 : ℚ) + 1) / 2 + (m2 : ℚ) * ((m2 : ℚ) + 1) / 2) -
          ((m1 : ℚ) * ((m1 : ℚ) + 1) * (2 * (m1 : ℚ) + 1) / 6 +
            (m2 : ℚ) * ((m2 : ℚ) + 1) * (2 * (m2 : ℚ) + 1) / 6)) / ((n : ℚ) + 2)) -
      (L : ℚ) * (((L : ℚ) + 1) ^ 2 / 12) =
      (L : ℚ) * (((L : ℚ) + 1) * ((n : ℚ) - (L : ℚ)) / (3 * ((n : ℚ) + 2)) +
        (m1 : ℚ) * (m2 : ℚ) * (((L : ℚ) + 1) ^ 2 + (n : ℚ) + 1) /
          ((L : ℚ) ^ 2 * ((n : ℚ) + 2))) := by
    rw [hLcast]
    field_simp
    ring
  have hrhs_nn : 0 ≤ (L : ℚ) * (((L : ℚ) + 1) * ((n : ℚ) - (L : ℚ)) / (3 * ((n : ℚ) + 2)) +
      (m1 : ℚ) * (m2 : ℚ) * (((L : ℚ) + 1) ^ 2 + (n : ℚ) + 1) /
        ((L : ℚ) ^ 2 * ((n : ℚ) + 2))) := by
    refine mul_nonneg (le_of_lt hL_pos) (add_nonneg ?_ ?_)
    · rw [hLcast]; exact div_nonneg (mul_nonneg (by positivity) hn_ge) (by positivity)
    · positivity
  linarith

private theorem fiber_var_ge_all (n q r j : ℕ) (hqr : q < r) (hr_le : r ≤ n)
    (hj_ge1 : 1 ≤ j) (hj_le : j + 1 ≤ n) :
    let L : ℕ := r - q
    let dOf : ℕ → ℚ := fun t =>
      if q + t < j then (((q + t : ℕ) : ℚ) - (j : ℚ))
      else (((q + t : ℕ) : ℚ) - ((j - 1 : ℕ) : ℚ))
    (L : ℚ) * (((L : ℚ) + 1) ^ 2 / 12) ≤
      (∑ t ∈ Finset.range L, (dOf t - (∑ u ∈ Finset.range L, dOf u) / (L : ℚ)) ^ 2) +
      (∑ t ∈ Finset.range L, |dOf t| * ((n : ℚ) + 1 - |dOf t|) / ((n : ℚ) + 2)) := by
  intro L dOf
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; omega
  by_cases hjq : j ≤ q
  · let a : ℕ := q - j + 1
    have hd_eq : ∀ t, dOf t = ((a + t : ℕ) : ℚ) := fun t => by
      dsimp only [dOf, a]
      have hnot : ¬ (q + t < j) := by omega
      simp only [hnot, ↓reduceIte]
      have hnat : a + t + (j - 1) = q + t := by omega
      have hcast : ((a + t : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ) = ((q + t : ℕ) : ℚ) := by
        exact_mod_cast hnat
      linarith
    have habs_eq : ∀ t, |dOf t| = ((a + t : ℕ) : ℚ) := fun t => by
      rw [hd_eq t]; exact abs_of_nonneg (Nat.cast_nonneg _)
    simp_rw [habs_eq, hd_eq]
    exact fiber_var_ge_case1 n L a hL_ge1 (by dsimp only [a]; omega) (by dsimp only [a, L]; omega)
  · by_cases hrj : r ≤ j
    · let a : ℕ := j - r + 1
      have hrev1 : ∑ t ∈ Finset.range L,
          (dOf t - (∑ u ∈ Finset.range L, dOf u) / (L : ℚ)) ^ 2 =
          ∑ t ∈ Finset.range L,
            (((a + t : ℕ) : ℚ) - (∑ u ∈ Finset.range L, ((a + u : ℕ) : ℚ)) / (L : ℚ)) ^ 2 := by
        have hd_neg : ∀ t ∈ Finset.range L, dOf t = -((a + (L - 1 - t) : ℕ) : ℚ) := by
          intro t ht
          have ht' := Finset.mem_range.mp ht
          dsimp only [dOf, a]
          have hlt : q + t < j := by dsimp only [L] at ht'; omega
          simp only [hlt, ↓reduceIte]
          have hnat : (a + (L - 1 - t)) + (q + t) = j := by dsimp only [a, L]; omega
          have hcast : ((a + (L - 1 - t) : ℕ) : ℚ) + ((q + t : ℕ) : ℚ) = (j : ℚ) := by
            exact_mod_cast hnat
          linarith
        have hsum_neg : ∑ u ∈ Finset.range L, dOf u = -(∑ u ∈ Finset.range L, ((a + u : ℕ) : ℚ)) := by
          rw [Finset.sum_congr rfl hd_neg, Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_bij (fun t _ => L - 1 - t) ?_ ?_ ?_ ?_
          · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
          · intro t₁ ht₁ t₂ ht₂ h
            have h1 := Finset.mem_range.mp ht₁; have h2 := Finset.mem_range.mp ht₂; omega
          · intro u hu; exact ⟨L - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), by have := Finset.mem_range.mp hu; omega⟩
          · intro _ _; rfl
        rw [hsum_neg]
        refine Finset.sum_bij (fun t _ => L - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := Finset.mem_range.mp ht₁; have h2 := Finset.mem_range.mp ht₂; omega
        · intro u hu; exact ⟨L - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), by have := Finset.mem_range.mp hu; omega⟩
        · intro t ht
          rw [hd_neg t ht]
          ring
      have hrev2 : ∑ t ∈ Finset.range L, |dOf t| * ((n : ℚ) + 1 - |dOf t|) / ((n : ℚ) + 2) =
          ∑ t ∈ Finset.range L, ((a + t : ℕ) : ℚ) * ((n : ℚ) + 1 - ((a + t : ℕ) : ℚ)) / ((n : ℚ) + 2) := by
        refine Finset.sum_bij (fun t _ => L - 1 - t) ?_ ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega)
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := Finset.mem_range.mp ht₁; have h2 := Finset.mem_range.mp ht₂; omega
        · intro u hu; exact ⟨L - 1 - u, Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega), by have := Finset.mem_range.mp hu; omega⟩
        · intro t ht
          have ht' := Finset.mem_range.mp ht
          have hlt : q + t < j := by dsimp only [L] at ht'; omega
          have habs : |dOf t| = ((a + (L - 1 - t) : ℕ) : ℚ) := by
            dsimp only [dOf, a]
            simp only [hlt, ↓reduceIte]
            have hnat : (a + (L - 1 - t)) + (q + t) = j := by dsimp only [a, L]; omega
            have hcast : ((a + (L - 1 - t) : ℕ) : ℚ) + ((q + t : ℕ) : ℚ) = (j : ℚ) := by
              exact_mod_cast hnat
            rw [show ((q + t : ℕ) : ℚ) - (j : ℚ) = -((a + (L - 1 - t) : ℕ) : ℚ) by linarith,
              abs_neg]
            exact abs_of_nonneg (Nat.cast_nonneg _)
          rw [habs]
      rw [hrev1, hrev2]
      exact fiber_var_ge_case1 n L a hL_ge1 (by dsimp only [a]; omega) (by dsimp only [a, L]; omega)
    · let m1 : ℕ := j - q
      let m2 : ℕ := r - j
      have hL_eq : L = m1 + m2 := by dsimp only [L, m1, m2]; omega
      have hd_eq : ∀ t, dOf t = if t < m1 then -((m1 - t : ℕ) : ℚ) else ((t - m1 + 1 : ℕ) : ℚ) := by
        intro t
        dsimp only [dOf, m1]
        by_cases ht : t < j - q
        · have hlt : q + t < j := by omega
          simp only [hlt, ht, ↓reduceIte]
          have hnat : (j - q - t) + (q + t) = j := by omega
          have hcast : ((j - q - t : ℕ) : ℚ) + ((q + t : ℕ) : ℚ) = (j : ℚ) := by
            exact_mod_cast hnat
          linarith
        · have hnot : ¬ (q + t < j) := by omega
          simp only [hnot, ht, ↓reduceIte]
          have hnat : (t - (j - q) + 1) + (j - 1) = q + t := by omega
          have hcast : ((t - (j - q) + 1 : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ) = ((q + t : ℕ) : ℚ) := by
            exact_mod_cast hnat
          linarith
      have hc3 := fiber_var_ge_case3 n m1 m2 (by dsimp only [m1]; omega) (by dsimp only [m2]; omega)
        (by dsimp only [m1, m2]; omega)
      dsimp only at hc3
      rw [hL_eq]
      simp_rw [hd_eq]
      exact hc3

private def slotLo (P : FinPoset V) (x : V)
    (τ : {u : V // u ≠ x} ≃ Fin (Fintype.card {u : V // u ≠ x})) : ℕ :=
  (Finset.univ.filter (fun u : {u : V // u ≠ x} => P.lt u.val x)).sup (fun u => (τ u).val + 1)

private def slotHi (P : FinPoset V) (x : V)
    (τ : {u : V // u ≠ x} ≃ Fin (Fintype.card {u : V // u ≠ x})) : ℕ :=
  (Finset.univ.filter (fun s : Fin (Fintype.card {u : V // u ≠ x} + 1) =>
    ∀ u : {u : V // u ≠ x}, P.lt x u.val → s.val ≤ (τ u).val)).sup (fun s => s.val + 1)

private theorem slotLo_le_card (P : FinPoset V) (x : V)
    (τ : {u : V // u ≠ x} ≃ Fin (Fintype.card {u : V // u ≠ x})) :
    slotLo P x τ ≤ Fintype.card {u : V // u ≠ x} := by
  unfold slotLo
  exact Finset.sup_le fun u _ => (τ u).isLt

private theorem slotHi_le_card_succ (P : FinPoset V) (x : V)
    (τ : {u : V // u ≠ x} ≃ Fin (Fintype.card {u : V // u ≠ x})) :
    slotHi P x τ ≤ Fintype.card {u : V // u ≠ x} + 1 := by
  unfold slotHi
  exact Finset.sup_le fun s _ => s.isLt

private theorem slotLo_lt_slotHi (P : FinPoset V) (x : V)
    {τ : {u : V // u ≠ x} ≃ Fin (Fintype.card {u : V // u ≠ x})}
    (hτ : τ ∈ linearExtensions (P.deleteVertex x)) :
    slotLo P x τ < slotHi P x τ := by
  have hτ_le := mem_linearExtensions.mp hτ
  let s₀ : Fin (Fintype.card {u : V // u ≠ x} + 1) :=
    ⟨slotLo P x τ, Nat.lt_succ_of_le (slotLo_le_card P x τ)⟩
  have hs₀_mem : s₀ ∈ Finset.univ.filter (fun s : Fin (Fintype.card {u : V // u ≠ x} + 1) =>
      ∀ u : {u : V // u ≠ x}, P.lt x u.val → s.val ≤ (τ u).val) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hxv => ?_⟩
    change slotLo P x τ ≤ (τ v).val
    unfold slotLo
    apply Finset.sup_le
    intro u hu
    have hux : P.lt u.val x := (Finset.mem_filter.mp hu).2
    have huv : (P.deleteVertex x).lt u v := P.lt_trans hux hxv
    exact Fin.lt_def.mp (hτ_le u v huv)
  have hle : s₀.val + 1 ≤ slotHi P x τ :=
    Finset.le_sup (f := fun s : Fin (Fintype.card {u : V // u ≠ x} + 1) => s.val + 1) hs₀_mem
  exact hle

private theorem mem_linearExtensions_insertEquivAt_iff (P : FinPoset V) (x : V)
    {τ : {u : V // u ≠ x} ≃ Fin (Fintype.card {u : V // u ≠ x})}
    (hτ : τ ∈ linearExtensions (P.deleteVertex x))
    (s : Fin (Fintype.card {u : V // u ≠ x} + 1)) :
    (insertEquivAt x τ s).trans (finCongr (card_deleteVertex_add_one x)) ∈ linearExtensions P ↔
      slotLo P x τ ≤ s.val ∧ s.val < slotHi P x τ := by
  have hτ_le := mem_linearExtensions.mp hτ
  have hlo_iff : (∀ u : {u : V // u ≠ x}, P.lt u.val x → (τ u).val < s.val) ↔
      slotLo P x τ ≤ s.val := by
    unfold slotLo
    constructor
    · intro h
      exact Finset.sup_le fun u hu => h u (Finset.mem_filter.mp hu).2
    · intro h u hux
      have hu_le : (τ u).val + 1 ≤ slotLo P x τ :=
        Finset.le_sup (f := fun u : {u : V // u ≠ x} => (τ u).val + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux⟩)
      unfold slotLo at hu_le
      omega
  have hhi_iff : (∀ u : {u : V // u ≠ x}, P.lt x u.val → s.val ≤ (τ u).val) ↔
      s.val < slotHi P x τ := by
    unfold slotHi
    constructor
    · intro h
      have hmem : s ∈ Finset.univ.filter (fun s' : Fin (Fintype.card {u : V // u ≠ x} + 1) =>
          ∀ u : {u : V // u ≠ x}, P.lt x u.val → s'.val ≤ (τ u).val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩
      exact Finset.le_sup (f := fun s' : Fin (Fintype.card {u : V // u ≠ x} + 1) => s'.val + 1) hmem
    · intro hlt u hxu
      have hne_filt : (Finset.univ.filter (fun s' : Fin (Fintype.card {u : V // u ≠ x} + 1) =>
          ∀ w : {u : V // u ≠ x}, P.lt x w.val → s'.val ≤ (τ w).val)).Nonempty :=
        ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Nat.zero_le _⟩⟩
      obtain ⟨s', hs'_mem, hs'_max⟩ := Finset.exists_max_image _
        (fun s' : Fin (Fintype.card {u : V // u ≠ x} + 1) => s'.val + 1) hne_filt
      have hsup_le : (Finset.univ.filter (fun s' : Fin (Fintype.card {u : V // u ≠ x} + 1) =>
          ∀ w : {u : V // u ≠ x}, P.lt x w.val → s'.val ≤ (τ w).val)).sup (fun s' => s'.val + 1) ≤
          s'.val + 1 := Finset.sup_le fun a ha => hs'_max a ha
      have hs_le_s' : s.val ≤ s'.val := by omega
      exact le_trans hs_le_s' ((Finset.mem_filter.mp hs'_mem).2 u hxu)
  rw [← hlo_iff, ← hhi_iff, mem_linearExtensions]
  constructor
  · intro hσ
    constructor
    · intro u hux
      have hlt : insertEquivAt x τ s u.val < insertEquivAt x τ s x := hσ u.val x hux
      have h1 : insertEquivAt x τ s u.val = s.succAbove (τ u) := by simp [insertEquivAt, u.property]
      have h2 : insertEquivAt x τ s x = s := by simp [insertEquivAt]
      rw [h1, h2] at hlt
      by_contra hnot
      have hge : s ≤ (τ u).castSucc := by change s.val ≤ (τ u).val; omega
      rw [Fin.succAbove_of_le_castSucc s (τ u) hge] at hlt
      have : (τ u).val + 1 < s.val := hlt
      omega
    · intro u hxu
      have hlt : insertEquivAt x τ s x < insertEquivAt x τ s u.val := hσ x u.val hxu
      have h1 : insertEquivAt x τ s u.val = s.succAbove (τ u) := by simp [insertEquivAt, u.property]
      have h2 : insertEquivAt x τ s x = s := by simp [insertEquivAt]
      rw [h1, h2] at hlt
      by_contra hnot
      have hlt' : (τ u).castSucc < s := by change (τ u).val < s.val; omega
      rw [Fin.succAbove_of_castSucc_lt s (τ u) hlt'] at hlt
      have : s.val < (τ u).val := hlt
      omega
  · rintro ⟨hlo, hhi⟩ a b hab
    change insertEquivAt x τ s a < insertEquivAt x τ s b
    by_cases hax : a = x
    · subst hax
      have hbx : b ≠ a := (P.ne_of_lt hab).symm
      have h1 : insertEquivAt a τ s a = s := by simp [insertEquivAt]
      have h2 : insertEquivAt a τ s b = s.succAbove (τ ⟨b, hbx⟩) := by simp [insertEquivAt, hbx]
      rw [h1, h2]
      have hle : s ≤ (τ ⟨b, hbx⟩).castSucc := hhi ⟨b, hbx⟩ hab
      rw [Fin.succAbove_of_le_castSucc s (τ ⟨b, hbx⟩) hle]
      change s.val < (τ ⟨b, hbx⟩).val + 1
      have : s.val ≤ (τ ⟨b, hbx⟩).val := hle
      omega
    · by_cases hbx : b = x
      · subst hbx
        have h1 : insertEquivAt b τ s a = s.succAbove (τ ⟨a, hax⟩) := by simp [insertEquivAt, hax]
        have h2 : insertEquivAt b τ s b = s := by simp [insertEquivAt]
        rw [h1, h2]
        have hlt' : (τ ⟨a, hax⟩).castSucc < s := hlo ⟨a, hax⟩ hab
        rw [Fin.succAbove_of_castSucc_lt s (τ ⟨a, hax⟩) hlt']
        exact hlt'
      · have h1 : insertEquivAt x τ s a = s.succAbove (τ ⟨a, hax⟩) := by simp [insertEquivAt, hax]
        have h2 : insertEquivAt x τ s b = s.succAbove (τ ⟨b, hbx⟩) := by simp [insertEquivAt, hbx]
        rw [h1, h2]
        exact Fin.succAbove_lt_succAbove_iff.mpr (hτ_le ⟨a, hax⟩ ⟨b, hbx⟩ hab)

/-- **Unconditional Window-to-Deviation Lower Bound (`acppWindow_div_sqrt3_le_orderPolytopeDev`)**:
For every finite poset `P` on `V` and every distinct pair `x ≠ y`, proves ACPP Lemma 5.3 part 2
(Aires–Kahn 2025a, eq. (24)) unconditionally in pure-kernel Lean 4:
`acppWindow P x / √3 ≤ orderPolytopeDev P x y`. -/
theorem acppWindow_div_sqrt3_le_orderPolytopeDev (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    (acppWindow P x : ℝ) / Real.sqrt 3 ≤ orderPolytopeDev P x y := by
  have hm : Fintype.card {u : V // u ≠ x} + 1 = Fintype.card V := card_deleteVertex_add_one x
  let m : ℕ := Fintype.card {u : V // u ≠ x}
  let n : ℕ := Fintype.card V
  have hn_eq : n = m + 1 := hm.symm
  let restFun : (V ≃ Fin n) → ({u : V // u ≠ x} ≃ Fin m) :=
    fun σ => restrictEquivAt x (σ.trans (finCongr hn_eq))
  have hmaps : ∀ σ ∈ linearExtensions P, restFun σ ∈ linearExtensions (P.deleteVertex x) := by
    intro σ hσ
    exact mem_linearExtensions.mpr
      (restrictEquivAt_isLinearExtension P x ⟨σ, mem_linearExtensions.mp hσ⟩)
  let fiberOf : ({u : V // u ≠ x} ≃ Fin m) → Finset (V ≃ Fin n) :=
    fun τ => (linearExtensions P).filter (fun σ => restFun σ = τ)
  have hfiber_sum : ∀ (F : (V ≃ Fin n) → ℚ),
      ∑ σ ∈ linearExtensions P, F σ =
        ∑ τ ∈ linearExtensions (P.deleteVertex x),
          ∑ s ∈ Finset.Ico (slotLo P x τ) (slotHi P x τ),
            F ((insertEquivAt x τ
              (if hs : s < m + 1 then ⟨s, hs⟩ else ⟨0, Nat.zero_lt_succ m⟩)).trans (finCongr hm)) := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    symm
    refine Finset.sum_bij
      (fun s hs =>
        (insertEquivAt x τ
          ⟨s, lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 (slotHi_le_card_succ P x τ)⟩).trans
          (finCongr hm))
      ?_ ?_ ?_ ?_
    · intro s hs
      have hs' := Finset.mem_Ico.mp hs
      have hslt : s < m + 1 := lt_of_lt_of_le hs'.2 (slotHi_le_card_succ P x τ)
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact (mem_linearExtensions_insertEquivAt_iff P x hτ ⟨s, hslt⟩).mpr hs'
      · dsimp only [restFun]
        have htr : ((insertEquivAt x τ ⟨s, hslt⟩).trans (finCongr hm)).trans (finCongr hn_eq) =
            insertEquivAt x τ ⟨s, hslt⟩ := by ext v; simp
        rw [htr, restrictEquivAt_insertEquivAt]
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := congrArg (fun σ => (σ x).val) heq
      simpa [insertEquivAt] using h1
    · intro σ hσ
      have hσP := (Finset.mem_filter.mp hσ).1
      have hσr := (Finset.mem_filter.mp hσ).2
      let σ' : V ≃ Fin (m + 1) := σ.trans (finCongr hn_eq)
      let p : Fin (m + 1) := σ' x
      have hins : insertEquivAt x τ p = σ' := by
        dsimp only [restFun] at hσr
        rw [← hσr]
        exact insertEquivAt_restrictEquivAt x σ'
      have htr : (insertEquivAt x τ p).trans (finCongr hm) = σ := by
        rw [hins]; ext v; simp [σ']
      have hp_mem : slotLo P x τ ≤ p.val ∧ p.val < slotHi P x τ := by
        apply (mem_linearExtensions_insertEquivAt_iff P x hτ p).mp
        rwa [htr]
      refine ⟨p.val, Finset.mem_Ico.mpr hp_mem, ?_⟩
      exact htr
    · intro s hs
      have hslt : s < m + 1 := lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 (slotHi_le_card_succ P x τ)
      simp only [hslt, ↓reduceDIte]
  let LOf : ({u : V // u ≠ x} ≃ Fin m) → ℕ := fun τ => slotHi P x τ - slotLo P x τ
  have hext_eq : (extCount P : ℚ) =
      ∑ τ ∈ linearExtensions (P.deleteVertex x), (LOf τ : ℚ) := by
    have h1 := hfiber_sum (fun _ => (1 : ℚ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at h1
    unfold extCount
    exact h1
  have hwin_sum : (extCount P : ℚ) * acppWindow P x =
      ∑ τ ∈ linearExtensions (P.deleteVertex x),
        (LOf τ : ℚ) * ((LOf τ : ℚ) + 1) / 2 := by
    have hmul : (extCount P : ℚ) * acppWindow P x =
        ∑ σ ∈ linearExtensions P,
          ((((σ x).val + 1 : ℕ) : ℚ) -
            (((Finset.univ.filter (fun z : V => P.lt z x)).sup (fun z => (σ z).val + 1) : ℕ) : ℚ)) := by
      unfold acppWindow
      have hne_ext : (extCount P : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos P))
      field_simp
    rw [hmul, hfiber_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hq_lt_r : slotLo P x τ < slotHi P x τ := slotLo_lt_slotHi P x hτ
    have hstep : ∀ s ∈ Finset.Ico (slotLo P x τ) (slotHi P x τ),
        let σ := (insertEquivAt x τ
          (if hs : s < m + 1 then ⟨s, hs⟩ else ⟨0, Nat.zero_lt_succ m⟩)).trans (finCongr hm)
        (((σ x).val + 1 : ℕ) : ℚ) -
          (((Finset.univ.filter (fun z : V => P.lt z x)).sup (fun z => (σ z).val + 1) : ℕ) : ℚ) =
          (((s - slotLo P x τ) + 1 : ℕ) : ℚ) := by
      intro s hs
      have hs' := Finset.mem_Ico.mp hs
      have hslt : s < m + 1 := lt_of_lt_of_le hs'.2 (slotHi_le_card_succ P x τ)
      simp only [hslt, ↓reduceDIte]
      let p : Fin (m + 1) := ⟨s, hslt⟩
      let σ := (insertEquivAt x τ p).trans (finCongr hm)
      have hσx : (σ x).val = s := by simp [σ, insertEquivAt, p]
      have hsup_eq : (Finset.univ.filter (fun z : V => P.lt z x)).sup (fun z => (σ z).val + 1) =
          slotLo P x τ := by
        apply le_antisymm
        · apply Finset.sup_le
          intro z hz
          have hzx : P.lt z x := (Finset.mem_filter.mp hz).2
          have hzne : z ≠ x := P.ne_of_lt hzx
          have hle_lo : (τ ⟨z, hzne⟩).val + 1 ≤ slotLo P x τ :=
            Finset.le_sup (f := fun u : {u : V // u ≠ x} => (τ u).val + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩)
          have hlt_p : (τ ⟨z, hzne⟩).castSucc < p := by
            change (τ ⟨z, hzne⟩).val < s; omega
          have hσz : (σ z).val = (τ ⟨z, hzne⟩).val := by
            change (insertEquivAt x τ p z).val = (τ ⟨z, hzne⟩).val
            simp only [insertEquivAt, Equiv.coe_fn_mk, hzne, ↓reduceDIte]
            rw [Fin.succAbove_of_castSucc_lt p (τ ⟨z, hzne⟩) hlt_p]
            rfl
          rw [hσz]; exact hle_lo
        · unfold slotLo
          apply Finset.sup_le
          intro u hu
          have hux : P.lt u.val x := (Finset.mem_filter.mp hu).2
          have hle_lo : (τ u).val + 1 ≤ slotLo P x τ :=
            Finset.le_sup (f := fun w : {w : V // w ≠ x} => (τ w).val + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux⟩)
          have hlt_p : (τ u).castSucc < p := by change (τ u).val < s; omega
          have hσu : (σ u.val).val = (τ u).val := by
            change (insertEquivAt x τ p u.val).val = (τ u).val
            simp only [insertEquivAt, Equiv.coe_fn_mk, u.property, ↓reduceDIte]
            rw [Fin.succAbove_of_castSucc_lt p (τ u) hlt_p]
            rfl
          rw [← hσu]
          exact Finset.le_sup (f := fun z : V => (σ z).val + 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u.val, hux⟩)
      rw [hσx, hsup_eq]
      have hle : slotLo P x τ ≤ s := hs'.1
      have hnat : (s - slotLo P x τ) + 1 + slotLo P x τ = s + 1 := by omega
      have hcast : (((s - slotLo P x τ) + 1 : ℕ) : ℚ) + (slotLo P x τ : ℚ) = ((s + 1 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      linarith
    rw [Finset.sum_congr rfl hstep]
    have hshift : ∑ s ∈ Finset.Ico (slotLo P x τ) (slotHi P x τ),
        (((s - slotLo P x τ) + 1 : ℕ) : ℚ) =
        ∑ t ∈ Finset.range (LOf τ), ((t + 1 : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun s _ => s - slotLo P x τ) ?_ ?_ ?_ ?_
      · intro s hs; have := Finset.mem_Ico.mp hs; exact Finset.mem_range.mpr (by dsimp only [LOf]; omega)
      · intro s₁ hs₁ s₂ hs₂ h
        have h1 := Finset.mem_Ico.mp hs₁; have h2 := Finset.mem_Ico.mp hs₂; omega
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        refine ⟨slotLo P x τ + t, Finset.mem_Ico.mpr ⟨by omega, by dsimp only [LOf] at ht'; omega⟩, ?_⟩
        omega
      · intro _ _; rfl
    rw [hshift, sum_range_nat_add_one]
  let μ_xy : ℚ := avgRank0 P x - avgRank0 P y
  have hvar_ge : ∑ τ ∈ linearExtensions (P.deleteVertex x),
      (LOf τ : ℚ) * (((LOf τ : ℚ) + 1) ^ 2 / 12) ≤
      (extCount P : ℚ) * orderPolytopeVar P x y := by
    have hmul : (extCount P : ℚ) * orderPolytopeVar P x y =
        ∑ σ ∈ linearExtensions P,
          (((((σ x).val : ℚ) - ((σ y).val : ℚ)) - μ_xy) ^ 2 +
            |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
              ((n : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) / ((n : ℚ) + 2)) := by
      unfold orderPolytopeVar rankDiffVar
      have hne_ext : (extCount P : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos P))
      rw [Finset.sum_add_distrib]
      dsimp only [μ_xy, n]
      field_simp
    rw [hmul, hfiber_sum]
    refine Finset.sum_le_sum fun τ hτ => ?_
    let q : ℕ := slotLo P x τ
    let r : ℕ := slotHi P x τ
    let L : ℕ := LOf τ
    have hqr : q < r := slotLo_lt_slotHi P x hτ
    have hr_le : r ≤ n := by rw [hn_eq]; exact slotHi_le_card_succ P x τ
    have hL_ge1 : 1 ≤ L := by dsimp only [L, LOf, q, r]; omega
    let yu : {u : V // u ≠ x} := ⟨y, hne.symm⟩
    let j : ℕ := (τ yu).val + 1
    have hj_ge1 : 1 ≤ j := Nat.succ_pos _
    have hj_le_m : j ≤ m := (τ yu).isLt
    let dOf : ℕ → ℚ := fun t =>
      if q + t < j then (((q + t : ℕ) : ℚ) - (j : ℚ))
      else (((q + t : ℕ) : ℚ) - ((j - 1 : ℕ) : ℚ))
    have hreidx : ∑ s ∈ Finset.Ico q r,
        (let σ := (insertEquivAt x τ
            (if hs : s < m + 1 then ⟨s, hs⟩ else ⟨0, Nat.zero_lt_succ m⟩)).trans (finCongr hm)
         ((((σ x).val : ℚ) - ((σ y).val : ℚ)) - μ_xy) ^ 2 +
           |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
             ((n : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) / ((n : ℚ) + 2)) =
        (∑ t ∈ Finset.range L, (dOf t - μ_xy) ^ 2) +
        (∑ t ∈ Finset.range L, |dOf t| * ((n : ℚ) + 1 - |dOf t|) / ((n : ℚ) + 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_bij (fun s _ => s - q) ?_ ?_ ?_ ?_
      · intro s hs; have := Finset.mem_Ico.mp hs; exact Finset.mem_range.mpr (by dsimp only [L, LOf]; omega)
      · intro s₁ hs₁ s₂ hs₂ h; have h1 := Finset.mem_Ico.mp hs₁; have h2 := Finset.mem_Ico.mp hs₂; omega
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        refine ⟨q + t, Finset.mem_Ico.mpr ⟨by omega, by dsimp only [L, LOf] at ht'; omega⟩, by omega⟩
      · intro s hs
        have hs' := Finset.mem_Ico.mp hs
        have hslt : s < m + 1 := lt_of_lt_of_le hs'.2 (slotHi_le_card_succ P x τ)
        have hqs : q + (s - q) = s := Nat.add_sub_of_le hs'.1
        simp only [hslt, ↓reduceDIte]
        let p : Fin (m + 1) := ⟨s, hslt⟩
        let σ := (insertEquivAt x τ p).trans (finCongr hm)
        have hσx : (σ x).val = s := by simp [σ, insertEquivAt, p]
        have hdiff : ((σ x).val : ℚ) - ((σ y).val : ℚ) = dOf (s - q) := by
          rw [hσx]
          dsimp only [dOf]
          rw [hqs]
          have hσy_def : (σ y).val = (p.succAbove (τ yu)).val := by
            change (insertEquivAt x τ p y).val = (p.succAbove (τ yu)).val
            simp [insertEquivAt, hne.symm, yu]
          rw [hσy_def]
          by_cases hlt : s < j
          · have hle : p ≤ (τ yu).castSucc := by change s ≤ (τ yu).val; dsimp only [j] at hlt; omega
            simp only [hlt, ↓reduceIte]
            rw [Fin.succAbove_of_le_castSucc p (τ yu) hle]
            rfl
          · have hgt : (τ yu).castSucc < p := by change (τ yu).val < s; dsimp only [j] at hlt; omega
            simp only [hlt, ↓reduceIte]
            rw [Fin.succAbove_of_castSucc_lt p (τ yu) hgt]
            have hjm : j - 1 = (τ yu).val := by dsimp only [j]; omega
            rw [hjm]; rfl
        rw [hdiff]
    rw [hreidx]
    have hltv := sum_sq_sub_ge_mean (Finset.range L) dOf μ_xy (Finset.nonempty_range_iff.mpr (by omega))
    simp only [Finset.card_range] at hltv
    have hstep := fiber_var_ge_all n q r j hqr hr_le hj_ge1 (by omega)
    exact le_trans hstep (add_le_add hltv le_rfl)
  -- Combine with weighted Cauchy–Schwarz over `τ ∈ linearExtensions (P.deleteVertex x)`
  let S := linearExtensions (P.deleteVertex x)
  have hcs := finset_cauchy_schwarz S
    (fun τ => Real.sqrt (LOf τ : ℝ))
    (fun τ => Real.sqrt (LOf τ : ℝ) * ((LOf τ : ℝ) + 1))
  have hcs_lhs : ∑ τ ∈ S, Real.sqrt (LOf τ : ℝ) * (Real.sqrt (LOf τ : ℝ) * ((LOf τ : ℝ) + 1)) =
      2 * (extCount P : ℝ) * (acppWindow P x : ℝ) := by
    have h1 : ∀ τ ∈ S,
        Real.sqrt (LOf τ : ℝ) * (Real.sqrt (LOf τ : ℝ) * ((LOf τ : ℝ) + 1)) =
          (LOf τ : ℝ) * ((LOf τ : ℝ) + 1) := fun τ _ => by
      rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl h1]
    have hq : ∑ τ ∈ S, (LOf τ : ℚ) * ((LOf τ : ℚ) + 1) = 2 * ((extCount P : ℚ) * acppWindow P x) := by
      rw [hwin_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have hr := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at hr
    linarith
  have hcs_a : ∑ τ ∈ S, (Real.sqrt (LOf τ : ℝ)) ^ 2 = (extCount P : ℝ) := by
    have h1 : ∀ τ ∈ S, (Real.sqrt (LOf τ : ℝ)) ^ 2 = (LOf τ : ℝ) := fun τ _ =>
      Real.sq_sqrt (Nat.cast_nonneg _)
    rw [Finset.sum_congr rfl h1]
    have hr := congrArg (Rat.cast (K := ℝ)) hext_eq.symm
    push_cast at hr
    exact hr
  have hcs_b : ∑ τ ∈ S, (Real.sqrt (LOf τ : ℝ) * ((LOf τ : ℝ) + 1)) ^ 2 ≤
      12 * (extCount P : ℝ) * (orderPolytopeVar P x y : ℝ) := by
    have h1 : ∀ τ ∈ S, (Real.sqrt (LOf τ : ℝ) * ((LOf τ : ℝ) + 1)) ^ 2 =
        (LOf τ : ℝ) * ((LOf τ : ℝ) + 1) ^ 2 := fun τ _ => by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl h1]
    have hq : ∑ τ ∈ S, (LOf τ : ℚ) * ((LOf τ : ℚ) + 1) ^ 2 ≤
        12 * ((extCount P : ℚ) * orderPolytopeVar P x y) := by
      have hmul := mul_le_mul_of_nonneg_left hvar_ge (by norm_num : (0 : ℚ) ≤ 12)
      rw [Finset.mul_sum] at hmul
      have hrew : ∑ τ ∈ S, 12 * ((LOf τ : ℚ) * (((LOf τ : ℚ) + 1) ^ 2 / 12)) =
          ∑ τ ∈ S, (LOf τ : ℚ) * ((LOf τ : ℚ) + 1) ^ 2 :=
        Finset.sum_congr rfl fun τ _ => by ring
      linarith
    have hr := Rat.cast_mono (K := ℝ) hq
    push_cast at hr
    linarith
  rw [hcs_lhs, hcs_a] at hcs
  have heP_pos : (0 : ℝ) < (extCount P : ℝ) := Nat.cast_pos.mpr (extCount_pos P)
  have hcomb : (2 * (extCount P : ℝ) * (acppWindow P x : ℝ)) ^ 2 ≤
      (extCount P : ℝ) * (12 * (extCount P : ℝ) * (orderPolytopeVar P x y : ℝ)) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hcs_b (le_of_lt heP_pos))
  have hsq : ((acppWindow P x : ℝ) / Real.sqrt 3) ^ 2 ≤ (orderPolytopeVar P x y : ℝ) := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hsq3]
    have h4e : 0 < 4 * (extCount P : ℝ) ^ 2 := by positivity
    have hrew1 : (2 * (extCount P : ℝ) * (acppWindow P x : ℝ)) ^ 2 =
        (4 * (extCount P : ℝ) ^ 2) * (acppWindow P x : ℝ) ^ 2 := by ring
    have hrew2 : (extCount P : ℝ) * (12 * (extCount P : ℝ) * (orderPolytopeVar P x y : ℝ)) =
        (4 * (extCount P : ℝ) ^ 2) * (3 * (orderPolytopeVar P x y : ℝ)) := by ring
    rw [hrew1, hrew2] at hcomb
    have hcancel := le_of_mul_le_mul_left hcomb h4e
    linarith
  have hwin_nn : 0 ≤ (acppWindow P x : ℝ) / Real.sqrt 3 := by
    have h1 := acppWindow_ge_one P x
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact div_nonneg (by linarith) (le_of_lt hs3)
  unfold orderPolytopeDev
  rw [← Real.sqrt_sq hwin_nn]
  exact Real.sqrt_le_sqrt hsq

end WindowToOrderPolytopeDev

section HaqiDuality

variable {V : Type u} [Fintype V] [DecidableEq V]

private def finRevEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

private theorem avgRank0_dual_add (Q : FinPoset V) (t : V) :
    avgRank0 Q.dual t + avgRank0 Q t = (Fintype.card V : ℚ) - 1 := by
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨t⟩
  have hext_ne : (extCount Q : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (extCount_pos Q))
  unfold avgRank0
  rw [PosetBalance.extCount_dual Q]
  have hsum_dual : ∑ σ ∈ linearExtensions Q.dual, ((σ t).val : ℚ) =
      ∑ σ ∈ linearExtensions Q, ((Fintype.card V : ℚ) - 1 - ((σ t).val : ℚ)) := by
    refine Finset.sum_bij
      (fun σ _ => σ.trans (finRevEquiv (Fintype.card V)))
      (fun σ hσ => mem_linearExtensions.mpr fun x y hxy => by
        have hlt : σ y < σ x := (mem_linearExtensions.mp hσ) y x hxy
        change Fintype.card V - 1 - (σ x).val < Fintype.card V - 1 - (σ y).val
        have hx := (σ x).isLt; have hy := (σ y).isLt; have : (σ y).val < (σ x).val := hlt; omega)
      (fun σ₁ _ σ₂ _ heq => by
        ext v
        have h := congrArg (fun τ => (τ v).val) heq
        dsimp only [Equiv.trans_apply, finRevEquiv, Equiv.coe_fn_mk] at h
        have h1 := (σ₁ v).isLt; have h2 := (σ₂ v).isLt; omega)
      (fun τ hτ => by
        refine ⟨τ.trans (finRevEquiv (Fintype.card V)), mem_linearExtensions.mpr fun x y hxy => ?_, ?_⟩
        · have hlt : τ y < τ x := (mem_linearExtensions.mp hτ) y x hxy
          change Fintype.card V - 1 - (τ x).val < Fintype.card V - 1 - (τ y).val
          have hx := (τ x).isLt; have hy := (τ y).isLt; have : (τ y).val < (τ x).val := hlt; omega
        · ext v
          change Fintype.card V - 1 - (Fintype.card V - 1 - (τ v).val) = (τ v).val
          have hv := (τ v).isLt; omega)
      (fun σ _ => by
        change ((σ t).val : ℚ) = (Fintype.card V : ℚ) - 1 - ((Fintype.card V - 1 - (σ t).val : ℕ) : ℚ)
        have ht_lt : (σ t).val < Fintype.card V := (σ t).isLt
        have hnat : (σ t).val + (Fintype.card V - 1 - (σ t).val) + 1 = Fintype.card V := by omega
        have hcast : ((σ t).val : ℚ) + ((Fintype.card V - 1 - (σ t).val : ℕ) : ℚ) + 1 =
            (Fintype.card V : ℚ) := by exact_mod_cast hnat
        linarith)
  rw [hsum_dual, ← add_div, ← Finset.sum_add_distrib]
  have hconst : ∑ σ ∈ linearExtensions Q,
      (((Fintype.card V : ℚ) - 1 - ((σ t).val : ℚ)) + ((σ t).val : ℚ)) =
      (extCount Q : ℚ) * ((Fintype.card V : ℚ) - 1) := by
    have hpt : ∀ σ : V ≃ Fin (Fintype.card V),
        ((Fintype.card V : ℚ) - 1 - ((σ t).val : ℚ)) + ((σ t).val : ℚ) = (Fintype.card V : ℚ) - 1 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hconst, mul_div_cancel_left₀ _ hext_ne]

/-- **ACPP Lemma 5.5 Ideal Gap Bound from Haqi's Theorem 4.1 (`haqi_ideal_gap_bound`)**:
Derives the two-sided order-ideal height gap bound (ACPP `arXiv:2609.30888v2`, Lemma 5.5)
purely by order duality in Lean 4 from the standalone atomic `HaqiIdealHyp V`
(Haqi `arXiv:2608.12678`, Theorem 4.1 unweighted form). -/
theorem haqi_ideal_gap_bound (hHaqi : HaqiIdealHyp V) (Q : FinPoset V)
    (I : Finset V) (hI_ne : I.Nonempty) (hJ_ne : (Finset.univ \ I).Nonempty)
    (hI_ideal : ∀ x y : V, y ∈ I → Q.lt x y → x ∈ I) :
    ∃ s ∈ I, ∃ t ∈ Finset.univ \ I,
      (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ) ≤
        ((I.filter (fun x => ∀ y ∈ I, ¬ Q.lt x y)).card : ℝ) +
        (((Finset.univ \ I).filter (fun y => ∀ x ∈ Finset.univ \ I, ¬ Q.lt x y)).card : ℝ) - 1 := by
  let J := Finset.univ \ I
  have hJ_ideal : ∀ x y : V, y ∈ J → Q.dual.lt x y → x ∈ J := by
    intro x y hyJ hxy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxI => ?_⟩
    exact (Finset.mem_sdiff.mp hyJ).2 (hI_ideal y x hxI hxy)
  rcases hHaqi Q I hI_ne hI_ideal with ⟨s, hsI, _, hs_ge⟩
  rcases hHaqi Q.dual J hJ_ne hJ_ideal with ⟨t, htJ, _, ht_ge⟩
  have hdual_eq : (avgRank0 Q.dual t : ℝ) + (avgRank0 Q t : ℝ) = (Fintype.card V : ℝ) - 1 := by
    exact_mod_cast avgRank0_dual_add Q t
  have hcard_sum : (I.card : ℝ) + (J.card : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : I.card + J.card = Fintype.card V := by
      have hsub : I ⊆ Finset.univ := Finset.subset_univ I
      have h := Finset.card_sdiff_add_card_eq_card hsub
      simpa [J, Finset.card_univ, add_comm] using h
    exact_mod_cast hnat
  have hmin_eq : J.filter (fun u => ∀ v ∈ J, ¬ Q.dual.lt u v) =
      J.filter (fun y => ∀ x ∈ J, ¬ Q.lt x y) := by
    ext u; simp [FinPoset.dual_lt]
  rw [hmin_eq] at ht_ge
  refine ⟨s, hsI, t, htJ, ?_⟩
  linarith

end HaqiDuality

end PosetBalance
