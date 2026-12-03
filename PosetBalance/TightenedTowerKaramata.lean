/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.BarrierConstants

import Mathlib.Tactic

/-!
# Tightened Slot Bound Core: Definitions, Integer Karamata, AM-HM, and Caro-Wei

Definitions (`turanChainLen`, `karamataBound`, `chainTupleCount`, `chainGapBound`,
`turanChainBound`, `sDagger`, `rDagger`, `etaDagger`, `Theorem11CaseDagger`,
`K_*_dagger`, `L_*_dagger`), integer Karamata product inequality, AM-HM, Caro-Wei
chain extraction, and shifted chain-gap fiber injection.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section TuranKaramataDefs

/-- Caro–Wei / Turán chain length lower bound $h(D, m) = \lceil D^2 / (D + 2m) \rceil$. -/
def turanChainLen (D m : ℕ) : ℕ :=
  (D * D + D + 2 * m - 1) / (D + 2 * m)

/-- Integer Karamata product bound $K(D, m) = (D + 1 - q)^{D - r} (D - q)^r$ where
$m = q D + r$ with $0 \le r < D$. -/
def karamataBound (D m : ℕ) : ℕ :=
  (D + 1 - m / D) ^ (D - m % D) * (D - m / D) ^ (m % D)

/-- Number of nondecreasing $h$-tuples $x : \mathrm{Fin}\,h \to \mathrm{Fin}(2D)$ with
$s_i \le x_i \le s_i + D$ for a shift vector $s : \mathrm{Fin}\,h \to \mathrm{Fin}\,D$
(shifted by $+(D - 1) - g_0$ from $L_i \in [1 - D, 0]$). -/
def chainTupleCount (D h : ℕ) (s : Fin h → Fin D) : ℕ :=
  (Finset.univ.filter (fun x : Fin h → Fin (2 * D) =>
    (∀ i j : Fin h, i ≤ j → (x i).val ≤ (x j).val) ∧
    (∀ i : Fin h, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))).card

/-- Maximum chain-insertion gap count $M_{\mathrm{ch}}(D, h)$ over all nondecreasing shift
vectors $s : \mathrm{Fin}\,h \to \mathrm{Fin}\,D$. -/
def chainGapBound (D h : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin h → Fin D =>
    ∀ i j : Fin h, i ≤ j → (s i).val ≤ (s j).val)).sup (chainTupleCount D h)

/-- Turán–Chain insertion bound $C_{\mathrm{Tur}}(D, m) = M_{\mathrm{ch}}(D, h(D, m)) (D + 1)^{D - h(D, m)}$. -/
def turanChainBound (D m : ℕ) : ℕ :=
  chainGapBound D (turanChainLen D m) * (D + 1) ^ (D - turanChainLen D m)

/-- Tightened Turán–Karamata–Chain slot bound $S^\dagger(D)$ (Theorem 7(1)). -/
def sDagger (D : ℕ) : ℕ :=
  if D ≤ 2 then
    totalSlotBound D
  else if D = 3 then
    42
  else
    max (D * (D + 2) * (D + 1) ^ (D - 3))
      ((Finset.range (D * (D - 1) / 2 + 1)).sup (fun m =>
        min (karamataBound D m) (turanChainBound D m)))

/-- Tightened one-neighborhood probability floor $r_D^\dagger = 1 / S^\dagger(D) \in \mathbb{Q}$. -/
def rDagger (D : ℕ) : ℚ :=
  1 / (sDagger D : ℚ)

/-- Tightened small-range balance excess $\eta_D^\dagger = \frac{309}{2500 \, S^\dagger(D)} \in \mathbb{Q}$. -/
def etaDagger (D : ℕ) : ℚ :=
  309 / (2500 * (sDagger D : ℚ))

/-- Five-branch BFT/ACPP triple-configuration interface using the tightened floor $r_D^\dagger$. -/
inductive Theorem11CaseDagger (D : ℕ) (δ : ℝ) : Prop where
  | caseA (h : (1 : ℝ) / 3 ≤ δ)
  | caseB (h : (1 : ℝ) / 3 ≤ δ)
  | caseC (h : (67 : ℝ) / 242 ≤ δ)
  | caseD_nonrigid (R S : ℚ) (hR_lo : rDagger D ≤ R) (hR_hi : R ≤ 1)
      (hS_hi : S < 4 / 5) (hquad : caseDQuad R S ≤ 0) (hδ : (S : ℝ) / 2 ≤ δ)
  | caseD_rigid (M : ℚ) (hM : (1 : ℚ) / (D + 1 : ℚ) ≤ M) (hδ : cBFT + (M : ℝ) / 6 ≤ δ)

/-- Tightened large-width thresholds (Theorem 7(2)). -/
def K_one_third_dagger : ℕ := 98470091648
def K_BFT_dagger : ℕ := 1569398780
def K_BFT_dagger_1e5 : ℕ := 1473102812

/-- Tightened quantitative `AK25b` range parameters for $K_{\mathrm{BFT}}^\dagger$ and
$K_{\mathrm{BFT}}^{\dagger, 10^{-5}}$. -/
noncomputable def L_BFT_dagger : ℕ := akRangeL (E_BFT_at (K_BFT_dagger ^ 2))
noncomputable def L_BFT_dagger_1e5 : ℕ := akRangeL (E_BFT_at (K_BFT_dagger_1e5 ^ 2))

end TuranKaramataDefs

section KaramataAndCaroWei

/-- **Integer Karamata Product Inequality**: for any $x : \mathrm{Fin}\,D \to \mathbb{N}$
summing to $D(D + 1) - m$ ($m \le D^2$, $D \ge 1$), $\prod_k x_k \le K(D, m)$. -/
theorem prod_le_karamata_sum (D m : ℕ) (hD : 1 ≤ D) (hm : m ≤ D * D) :
    ∀ x : Fin D → ℕ, (∑ k : Fin D, x k) = D * (D + 1) - m →
      (∏ k : Fin D, x k) ≤ karamataBound D m := by
  -- Strong induction on the sum of squares ∑ k, (x k)^2.
  suffices ∀ (E : ℕ) (x : Fin D → ℕ),
      (∑ k : Fin D, (x k) ^ 2) = E →
      (∑ k : Fin D, x k) = D * (D + 1) - m →
      (∏ k : Fin D, x k) ≤ karamataBound D m by
    intro x hx
    exact this (∑ k : Fin D, (x k) ^ 2) x rfl hx
  intro E
  induction E using Nat.strong_induction_on with
  | h E ih =>
    intro x hE hsum
    by_cases hgap : ∃ i j : Fin D, x i + 2 ≤ x j
    · rcases hgap with ⟨i, j, hij⟩
      have hne : i ≠ j := fun h => by subst h; omega
      let x' : Fin D → ℕ := fun k =>
        if k = i then x i + 1 else if k = j then x j - 1 else x k
      have hsum' : (∑ k : Fin D, x' k) = D * (D + 1) - m := by
        rw [← hsum]
        have hdecomp : ∀ f : Fin D → ℕ,
            ∑ k : Fin D, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
          intro f
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
            ← Finset.add_sum_erase _ f hj_mem]
          ring
        rw [hdecomp x', hdecomp x]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, x' k =
            ∑ k ∈ (Finset.univ.erase i).erase j, x k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          simp [x', hki, hkj]
        rw [hrest]
        have hxi' : x' i = x i + 1 := by simp [x']
        have hxj' : x' j = x j - 1 := by simp [x', hne.symm]
        rw [hxi', hxj']
        omega
      have hsq_lt : (∑ k : Fin D, (x' k) ^ 2) < E := by
        rw [← hE]
        have hdecomp : ∀ f : Fin D → ℕ,
            ∑ k : Fin D, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
          intro f
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
            ← Finset.add_sum_erase _ f hj_mem]
          ring
        rw [hdecomp (fun k => (x' k) ^ 2), hdecomp (fun k => (x k) ^ 2)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (x' k) ^ 2 =
            ∑ k ∈ (Finset.univ.erase i).erase j, (x k) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          simp [x', hki, hkj]
        rw [hrest]
        have hxi' : x' i = x i + 1 := by simp [x']
        have hxj' : x' j = x j - 1 := by simp [x', hne.symm]
        rw [hxi', hxj']
        have hstep : (x i + 1) ^ 2 + (x j - 1) ^ 2 < (x i) ^ 2 + (x j) ^ 2 := by
          have hk : x j - 1 + 1 = x j := by omega
          have h1 : (x j) ^ 2 = (x j - 1) ^ 2 + 2 * (x j - 1) + 1 := by
            conv_lhs => rw [← hk]
            ring
          have h2 : (x i + 1) ^ 2 = (x i) ^ 2 + 2 * x i + 1 := by ring
          omega
        omega
      have hprod_le : (∏ k : Fin D, x k) ≤ ∏ k : Fin D, x' k := by
        have hdecomp : ∀ f : Fin D → ℕ,
            ∏ k : Fin D, f k = f i * f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k := by
          intro f
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
          rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ f hj_mem]
          ring
        rw [hdecomp x, hdecomp x']
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, x' k =
            ∏ k ∈ (Finset.univ.erase i).erase j, x k := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          simp [x', hki, hkj]
        rw [hrest]
        have hxi' : x' i = x i + 1 := by simp [x']
        have hxj' : x' j = x j - 1 := by simp [x', hne.symm]
        rw [hxi', hxj']
        have hpair : x i * x j ≤ (x i + 1) * (x j - 1) := by
          have hj1 : x j = (x j - 1) + 1 := by omega
          nlinarith
        exact Nat.mul_le_mul_right _ hpair
      exact le_trans hprod_le (ih _ hsq_lt x' rfl hsum')
    · -- Balanced case: all entries differ by at most 1.
      push Not at hgap
      have hD_pos : 0 < D := hD
      let S := D * (D + 1) - m
      have hdiv : m / D ≤ D := by
        have := Nat.div_le_div_right hm (c := D)
        rw [Nat.mul_div_cancel _ hD_pos] at this
        exact this
      have hmod : m % D < D := Nat.mod_lt m hD_pos
      have hdm : D * (m / D) + m % D = m := Nat.div_add_mod m D
      have hS_eq : S = D * (D - m / D) + (D - m % D) := by
        dsimp [S]
        have h1 : D * (m / D) ≤ D * D := Nat.mul_le_mul_left D hdiv
        have h2 : m ≤ D * (D + 1) := by nlinarith
        zify [h1, h2, hdiv, le_of_lt hmod] at hdm ⊢
        linarith
      -- Let a = min x. Every x k ∈ {a, a + 1}.
      have huniv : (Finset.univ : Finset (Fin D)).Nonempty :=
        ⟨⟨0, hD_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ x huniv
      let a := x i₀
      have hrange : ∀ k : Fin D, x k = a ∨ x k = a + 1 := by
        intro k
        have h1 : a ≤ x k := hi₀ k (Finset.mem_univ k)
        have h2 : x k < a + 2 := hgap i₀ k
        omega
      let hiSet : Finset (Fin D) := Finset.univ.filter (fun k => x k = a + 1)
      let loSet : Finset (Fin D) := Finset.univ.filter (fun k => x k = a)
      have hdisj : Disjoint hiSet loSet := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        rw [Finset.mem_filter] at h1 h2
        omega
      have hunion : hiSet ∪ loSet = Finset.univ := by
        ext k
        simp only [hiSet, loSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact (hrange k).symm
      have hcard_sum : hiSet.card + loSet.card = D := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hsum_ab : S = D * a + hiSet.card := by
        have : S = ∑ k ∈ hiSet ∪ loSet, x k := by rw [hunion, hsum]
        rw [this, Finset.sum_union hdisj]
        have s1 : ∑ k ∈ hiSet, x k = hiSet.card * (a + 1) := by
          calc ∑ k ∈ hiSet, x k = ∑ _k ∈ hiSet, (a + 1) :=
                Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
            _ = hiSet.card * (a + 1) := by simp
        have s2 : ∑ k ∈ loSet, x k = loSet.card * a := by
          calc ∑ k ∈ loSet, x k = ∑ _k ∈ loSet, a :=
                Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
            _ = loSet.card * a := by simp
        rw [s1, s2]
        nlinarith
      have hprod_eq : (∏ k : Fin D, x k) = (a + 1) ^ hiSet.card * a ^ loSet.card := by
        have : (∏ k : Fin D, x k) = ∏ k ∈ hiSet ∪ loSet, x k := by rw [hunion]
        rw [this, Finset.prod_union hdisj]
        have p1 : ∏ k ∈ hiSet, x k = (a + 1) ^ hiSet.card := by
          calc ∏ k ∈ hiSet, x k = ∏ _k ∈ hiSet, (a + 1) :=
                Finset.prod_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
            _ = (a + 1) ^ hiSet.card := by simp
        have p2 : ∏ k ∈ loSet, x k = a ^ loSet.card := by
          calc ∏ k ∈ loSet, x k = ∏ _k ∈ loSet, a :=
                Finset.prod_congr rfl fun k hk => (Finset.mem_filter.mp hk).2
            _ = a ^ loSet.card := by simp
        rw [p1, p2]
      have hi_lt_D : hiSet.card < D := by
        have hi₀_lo : i₀ ∈ loSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
        have hpos_lo : 0 < loSet.card := Finset.card_pos.mpr ⟨i₀, hi₀_lo⟩
        omega
      -- Compare D * a + hiSet.card = D * (D - m / D) + (D - m % D).
      unfold karamataBound
      rw [hprod_eq]
      by_cases hrem0 : m % D = 0
      · have hS0 : D * a + hiSet.card = D * (D + 1 - m / D) := by
          have h1 : D + 1 - m / D = (D - m / D) + 1 := by omega
          calc D * a + hiSet.card = S := hsum_ab.symm
            _ = D * (D - m / D) + (D - m % D) := hS_eq
            _ = D * (D - m / D) + D := by rw [hrem0, Nat.sub_zero]
            _ = D * ((D - m / D) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = D * (D + 1 - m / D) := by rw [← h1]
        have ha_eq : a = D + 1 - m / D := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmul : D * a + D ≤ D * (D + 1 - m / D) := by
              simpa [Nat.mul_add] using Nat.mul_le_mul_left D (Nat.succ_le_of_lt hlt)
            omega
          · have hmul : D * (D + 1 - m / D) + D ≤ D * a := by
              simpa [Nat.mul_add] using Nat.mul_le_mul_left D (Nat.succ_le_of_lt hgt)
            omega
        have hhi0 : hiSet.card = 0 := by rw [ha_eq] at hS0; omega
        have hloD : loSet.card = D := by omega
        rw [hrem0, hhi0, hloD, ha_eq]
        simp
      · have hS1 : D * a + hiSet.card = D * (D - m / D) + (D - m % D) := hsum_ab.symm.trans hS_eq
        have hrem_pos : 0 < m % D := Nat.pos_of_ne_zero hrem0
        have ha_eq : a = D - m / D := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmul : D * a + D ≤ D * (D - m / D) := by
              simpa [Nat.mul_add] using Nat.mul_le_mul_left D (Nat.succ_le_of_lt hlt)
            omega
          · have hmul : D * (D - m / D) + D ≤ D * a := by
              simpa [Nat.mul_add] using Nat.mul_le_mul_left D (Nat.succ_le_of_lt hgt)
            omega
        have hhi_eq : hiSet.card = D - m % D := by rw [ha_eq] at hS1; omega
        have hlo_eq : loSet.card = m % D := by omega
        have ha1_eq : a + 1 = D + 1 - m / D := by omega
        rw [ha1_eq, ha_eq, hhi_eq, hlo_eq]

/-- Direct corollary of `prod_le_karamata_sum`: for $f : \mathrm{Fin}\,D \to \mathbb{N}$
with $f_k \le D + 1$ and $\sum f_k = m \le D^2$, $\prod_k (D + 1 - f_k) \le K(D, m)$. -/
theorem prod_le_karamata (D m : ℕ) (hD : 1 ≤ D) (hm : m ≤ D * D)
    (f : Fin D → ℕ) (hf : ∀ k, f k ≤ D + 1) (hsum : (∑ k : Fin D, f k) = m) :
    (∏ k : Fin D, (D + 1 - f k)) ≤ karamataBound D m := by
  refine prod_le_karamata_sum D m hD hm (fun k => D + 1 - f k) ?_
  have h1 : (∑ k : Fin D, (D + 1 - f k)) + ∑ k : Fin D, f k = ∑ _k : Fin D, (D + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hf k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

/-- Pure-`ℚ` Cauchy–Schwarz / AM–HM inequality:
$D^2 \le (\sum_{v} a_v) (\sum_{v} a_v^{-1})$ for positive $a : \mathrm{Fin}\,D \to \mathbb{Q}$. -/
theorem sq_card_le_sum_mul_sum_inv {D : ℕ} (a : Fin D → ℚ) (ha : ∀ v, 0 < a v) :
    (D : ℚ) ^ 2 ≤ (∑ v : Fin D, a v) * (∑ v : Fin D, (a v)⁻¹) := by
  have hnn : (0 : ℚ) ≤ ∑ u : Fin D, ∑ v : Fin D, (a u - a v) ^ 2 / (a u * a v) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    have hpos : 0 < a u * a v := mul_pos (ha u) (ha v)
    exact div_nonneg (sq_nonneg _) (le_of_lt hpos)
  have hid : (∑ u : Fin D, ∑ v : Fin D, (a u - a v) ^ 2 / (a u * a v)) =
      2 * (∑ u : Fin D, a u) * (∑ v : Fin D, (a v)⁻¹) - 2 * (D : ℚ) ^ 2 := by
    have hterm : ∀ u v : Fin D,
        (a u - a v) ^ 2 / (a u * a v) = a u * (a v)⁻¹ + a v * (a u)⁻¹ - 2 := by
      intro u v
      have hu : a u ≠ 0 := ne_of_gt (ha u)
      have hv : a v ≠ 0 := ne_of_gt (ha v)
      field_simp
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ u : Fin D, ∑ v : Fin D, a u * (a v)⁻¹) =
        (∑ u : Fin D, a u) * (∑ v : Fin D, (a v)⁻¹) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : (∑ u : Fin D, ∑ v : Fin D, a v * (a u)⁻¹) =
        (∑ u : Fin D, a u) * (∑ v : Fin D, (a v)⁻¹) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h3 : (∑ _u : Fin D, ∑ _v : Fin D, (2 : ℚ)) = 2 * (D : ℚ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [h1, h2, h3]
    ring
  linarith

/-- **Caro–Wei Chain Extraction**: every finite poset $Q$ on $\mathrm{Fin}\,D$ ($D \ge 1$) with
$2 m$ ordered incomparable pairs contains a subset $C \subseteq \mathrm{Fin}\,D$ of pairwise
comparable elements (a chain) of size $|C| \ge \texttt{turanChainLen } D\, m$. -/
theorem exists_chain_of_caro_wei {D : ℕ} (hD : 1 ≤ D) (Q : FinPoset (Fin D)) (m : ℕ)
    (hm : ((Finset.univ : Finset (Fin D × Fin D)).filter (fun p => Q.incomp p.1 p.2)).card = 2 * m) :
    ∃ C : Finset (Fin D),
      (∀ a ∈ C, ∀ b ∈ C, ¬ Q.incomp a b) ∧
      turanChainLen D m ≤ C.card := by
  let chains : Finset (Finset (Fin D)) :=
    Finset.univ.filter (fun C => ∀ a ∈ C, ∀ b ∈ C, ¬ Q.incomp a b)
  have hne_chains : chains.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨Cmax, hCmax_mem, hCmax_ge⟩ := Finset.exists_max_image chains Finset.card hne_chains
  let α := Cmax.card
  -- For each permutation π : Equiv.Perm (Fin D), let I(π) = {v | ∀ u ∥ v, π v < π u}.
  let indepSet (π : Equiv.Perm (Fin D)) : Finset (Fin D) :=
    Finset.univ.filter (fun v => ∀ u : Fin D, Q.incomp u v → π v < π u)
  have hindep_chain : ∀ π : Equiv.Perm (Fin D), indepSet π ∈ chains := by
    intro π
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha b hb hab => ?_⟩
    have h1 : π a < π b := (Finset.mem_filter.mp ha).2 b (Q.incomp_symm hab)
    have h2 : π b < π a := (Finset.mem_filter.mp hb).2 a hab
    exact lt_asymm h1 h2
  have hindep_le_α : ∀ π : Equiv.Perm (Fin D), (indepSet π).card ≤ α :=
    fun π => hCmax_ge (indepSet π) (hindep_chain π)
  -- For each v, (incompDeg Q v + 1) * |{π | v ∈ indepSet π}| = |Perm (Fin D)|.
  have hcount_v : ∀ v : Fin D,
      (incompDeg Q v + 1) *
        ((Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π)).card =
      Fintype.card (Equiv.Perm (Fin D)) := by
    intro v
    let Sv : Finset (Fin D) := insert v (incompNbhd Q v)
    have hv_not_nbhd : v ∉ incompNbhd Q v := by
      simp [incompNbhd, FinPoset.incomp]
    have hcard_Sv : Sv.card = incompDeg Q v + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_nbhd]
      rfl
    let firstAt (w : Fin D) : Finset (Equiv.Perm (Fin D)) :=
      Finset.univ.filter (fun π => ∀ u ∈ Sv, u ≠ w → π w < π u)
    have hfirst_v : firstAt v =
        (Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π) := by
      ext π
      simp only [firstAt, indepSet, Sv, incompNbhd, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert]
      constructor
      · intro h u huv
        exact h u (Or.inr (Q.incomp_symm huv)) huv.1
      · intro h u hu hune
        rcases hu with rfl | hinc
        · exact False.elim (hune rfl)
        · exact h u (Q.incomp_symm hinc)
    have hcard_eq : ∀ w ∈ Sv, (firstAt w).card = (firstAt v).card := by
      intro w hw
      refine Finset.card_bij
        (fun π _ => (Equiv.swap v w).trans π)
        (fun π hπ => by
          dsimp only [firstAt] at hπ ⊢
          rw [Finset.mem_filter] at hπ ⊢
          refine ⟨Finset.mem_univ _, fun u hu huv => ?_⟩
          have hsw_v : ((Equiv.swap v w).trans π) v = π w := by simp
          rw [hsw_v]
          by_cases huw : u = w
          · subst huw
            have hsw_u : ((Equiv.swap v u).trans π) u = π v := by simp
            rw [hsw_u]
            exact hπ.2 v (Finset.mem_insert_self v _) huv.symm
          · have hsw_u : ((Equiv.swap v w).trans π) u = π u := by
              simp [Equiv.swap_apply_of_ne_of_ne huv huw]
            rw [hsw_u]
            exact hπ.2 u hu huw)
        (fun π₁ _ π₂ _ heq => by
          apply Equiv.ext
          intro x
          have hx := congrArg (fun ρ => ρ ((Equiv.swap v w) x)) heq
          simpa using hx)
        (fun ρ hρ => by
          refine ⟨(Equiv.swap v w).trans ρ, ?_, ?_⟩
          · dsimp only [firstAt] at hρ ⊢
            rw [Finset.mem_filter] at hρ ⊢
            refine ⟨Finset.mem_univ _, fun u hu huw => ?_⟩
            have hsw_w : ((Equiv.swap v w).trans ρ) w = ρ v := by simp
            rw [hsw_w]
            by_cases huv : u = v
            · subst huv
              have hsw_u : ((Equiv.swap u w).trans ρ) u = ρ w := by simp
              rw [hsw_u]
              exact hρ.2 w hw huw.symm
            · have hsw_u : ((Equiv.swap v w).trans ρ) u = ρ u := by
                simp [Equiv.swap_apply_of_ne_of_ne huv huw]
              rw [hsw_u]
              exact hρ.2 u hu huv
          · ext x; simp)
    have hdisj : Set.PairwiseDisjoint (Sv : Set (Fin D)) firstAt := by
      intro w₁ hw₁ w₂ hw₂ hne
      change Disjoint (firstAt w₁) (firstAt w₂)
      rw [Finset.disjoint_left]
      intro π h1 h2
      dsimp only [firstAt] at h1 h2
      rw [Finset.mem_filter] at h1 h2
      have h12 : π w₁ < π w₂ := h1.2 w₂ hw₂ hne.symm
      have h21 : π w₂ < π w₁ := h2.2 w₁ hw₁ hne
      exact lt_asymm h12 h21
    have hbiU : Sv.biUnion firstAt = Finset.univ := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      obtain ⟨w, hw, hwmin⟩ := Finset.exists_min_image Sv π ⟨v, Finset.mem_insert_self v _⟩
      refine ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu huw => ?_⟩⟩
      exact lt_of_le_of_ne (hwmin u hu) (fun heq => huw (π.injective heq).symm)
    have hsum_cards : ∑ w ∈ Sv, (firstAt w).card = Fintype.card (Equiv.Perm (Fin D)) := by
      rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_univ]
    rw [← hcard_Sv, ← hfirst_v]
    calc Sv.card * (firstAt v).card
        = ∑ _w ∈ Sv, (firstAt v).card := by simp
      _ = ∑ w ∈ Sv, (firstAt w).card := Finset.sum_congr rfl fun w hw => (hcard_eq w hw).symm
      _ = Fintype.card (Equiv.Perm (Fin D)) := hsum_cards
  -- Double-count ∑ π, (indepSet π).card = ∑ v, |{π | v ∈ indepSet π}|.
  let Pcard : ℚ := (Fintype.card (Equiv.Perm (Fin D)) : ℚ)
  have hPpos : 0 < Pcard := by
    dsimp [Pcard]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hdouble :
      (∑ v : Fin D,
        (((Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π)).card : ℚ)) ≤
      Pcard * (α : ℚ) := by
    have hnat :
        (∑ v : Fin D,
          ((Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π)).card) =
        ∑ π : Equiv.Perm (Fin D), (indepSet π).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hle_nat :
        (∑ π : Equiv.Perm (Fin D), (indepSet π).card) ≤
        Fintype.card (Equiv.Perm (Fin D)) * α := by
      calc ∑ π : Equiv.Perm (Fin D), (indepSet π).card
          ≤ ∑ _π : Equiv.Perm (Fin D), α := Finset.sum_le_sum fun π _ => hindep_le_α π
        _ = Fintype.card (Equiv.Perm (Fin D)) * α := by simp
    have hq : ((∑ v : Fin D,
        ((Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π)).card : ℕ) : ℚ) ≤
        ((Fintype.card (Equiv.Perm (Fin D)) * α : ℕ) : ℚ) :=
      Nat.cast_le.mpr (hnat ▸ hle_nat)
    push_cast at hq
    exact hq
  have hcaro_wei : (∑ v : Fin D, ((incompDeg Q v + 1 : ℚ))⁻¹) ≤ (α : ℚ) := by
    have hterm : ∀ v : Fin D,
        ((incompDeg Q v + 1 : ℚ))⁻¹ =
        (((Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π)).card : ℚ) /
          Pcard := by
      intro v
      have hv_nat := hcount_v v
      have hv_q : ((incompDeg Q v + 1 : ℚ)) *
          (((Finset.univ : Finset (Equiv.Perm (Fin D))).filter (fun π => v ∈ indepSet π)).card : ℚ) =
          Pcard := by
        dsimp [Pcard]
        exact_mod_cast hv_nat
      have hdp : (incompDeg Q v + 1 : ℚ) ≠ 0 := by positivity
      have hpp : Pcard ≠ 0 := ne_of_gt hPpos
      field_simp
      linarith
    simp_rw [hterm, ← Finset.sum_div]
    rw [div_le_iff₀ hPpos]
    linarith
  -- Sum of degrees = 2m, so ∑ v, (incompDeg Q v + 1) = D + 2m.
  have hdeg_sum : (∑ v : Fin D, (incompDeg Q v + 1)) = D + 2 * m := by
    have hdeg_eq : (∑ v : Fin D, incompDeg Q v) = 2 * m := by
      rw [← hm]
      unfold incompDeg incompNbhd
      have hprod : (Finset.univ : Finset (Fin D × Fin D)) = Finset.univ ×ˢ Finset.univ := rfl
      rw [hprod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_add_distrib, hdeg_eq]
    simp [add_comm]
  have hcs := sq_card_le_sum_mul_sum_inv (fun v : Fin D => (incompDeg Q v + 1 : ℚ))
    (fun v => by positivity)
  have hdeg_sum_q : (∑ v : Fin D, (incompDeg Q v + 1 : ℚ)) = (D + 2 * m : ℚ) := by
    have : ((∑ v : Fin D, (incompDeg Q v + 1) : ℕ) : ℚ) = ((D + 2 * m : ℕ) : ℚ) :=
      congrArg Nat.cast hdeg_sum
    push_cast at this
    exact this
  rw [hdeg_sum_q] at hcs
  have hmul_q : (D : ℚ) ^ 2 ≤ (D + 2 * m : ℚ) * (α : ℚ) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hcaro_wei (by positivity))
  have hmul_nat : D * D ≤ (D + 2 * m) * α := by
    have hq2 : ((D * D : ℕ) : ℚ) ≤ (((D + 2 * m) * α : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hq2
  refine ⟨Cmax, (Finset.mem_filter.mp hCmax_mem).2, ?_⟩
  unfold turanChainLen
  refine Nat.le_of_not_lt fun hlt => ?_
  have hmul_q : (D + 2 * m) * (α + 1) ≤
      (D + 2 * m) * ((D * D + D + 2 * m - 1) / (D + 2 * m)) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
  have hle_num : (D + 2 * m) * ((D * D + D + 2 * m - 1) / (D + 2 * m)) ≤
      D * D + D + 2 * m - 1 :=
    Nat.mul_div_le _ _
  rw [Nat.mul_add, Nat.mul_one] at hmul_q
  omega

/-- Sequential peeling of a subset $T \subseteq V$ in a chosen bijection $\mathrm{ord} : \mathrm{Fin}\,k \simeq T$
yields $e(P) \le (\prod_{i < k} (\pi_P(\mathrm{ord}\,i) + 1 - |\{j < i \mid \mathrm{ord}\,j \parallel_P \mathrm{ord}\,i\}|)) \, e(P[V \setminus T])$. -/
theorem extCount_le_prod_peel_subposet_compl {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D k : ℕ) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    (T : Finset V) (ord : Fin k ≃ {v : V // v ∈ T}) :
    extCount P ≤
      (∏ i : Fin k, (D + 1 -
        (Finset.univ.filter (fun j : Fin k => j < i ∧ P.incomp (ord j).val (ord i).val)).card)) *
      extCount (P.subposet (fun x => x ∉ T)) := by
  -- Induction on k.
  induction k generalizing V with
  | zero =>
    have hTe : T = ∅ := by
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      exact Fin.elim0 (ord.symm ⟨v, hv⟩)
    subst hTe
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    let eAll : {x : V // x ∉ (∅ : Finset V)} ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, Finset.notMem_empty v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcongr : (P.subposet (fun x => x ∉ (∅ : Finset V))).equivCongr eAll = P := by
      cases P; rfl
    rw [← extCount_equivCongr eAll (P.subposet (fun x => x ∉ (∅ : Finset V))), hcongr]
  | succ m ih =>
    -- Peel the last vertex vLast := (ord ⟨m, _⟩).val FIRST? No: peel ord 0 first?
    -- Wait: peeling `ord (Fin.last m)` FIRST deletes vertices with `j < last` AFTER it,
    -- which doesn't decrease `incompDeg` of `last`! Instead peel `ord 0`?
    -- No: if we peel `ord 0` first, `ord 0` is deleted from all later vertices `j > 0`,
    -- reducing EVERY `ord i` (`i > 0`)'s incompDeg by 1 whenever `P.incomp (ord 0) (ord i)`!
    -- Even better: induct by peeling `ord (Fin.last m)` LAST via the dual direction:
    -- Let `T' := T.erase (ord (Fin.last m)).val`, peel `T'` FIRST using `ih`?
    -- No: peeling `T'` first means `ord (Fin.last m)` is still in `P[V \ T']`,
    -- and ALL `ord j` (`j < last`) have ALREADY been deleted from `P[V \ T']`,
    -- so `incompDeg (P[V \ T']) (ord last) ≤ D - |{j < last | ord j ∥ ord last}|`!
    let vL : V := (ord (Fin.last m)).val
    have hvL : vL ∈ T := (ord (Fin.last m)).property
    let T' : Finset V := T.erase vL
    let ord' : Fin m ≃ {v : V // v ∈ T'} :=
      { toFun := fun i =>
          ⟨(ord i.castSucc).val, Finset.mem_erase.mpr
            ⟨fun h => (Fin.castSucc_lt_last i).ne (ord.injective (Subtype.ext h)),
             (ord i.castSucc).property⟩⟩
        invFun := fun u =>
          (ord.symm ⟨u.val, Finset.mem_of_mem_erase u.property⟩).castPred (fun h =>
            (Finset.mem_erase.mp u.property).1 (by
              have : ord (ord.symm ⟨u.val, Finset.mem_of_mem_erase u.property⟩) =
                  ⟨u.val, Finset.mem_of_mem_erase u.property⟩ := Equiv.apply_symm_apply ord _
              rw [h] at this
              exact (congrArg Subtype.val this).symm))
        left_inv := fun i => by
          apply Fin.castSucc_injective m
          dsimp
          rw [Fin.castSucc_castPred]
          apply ord.injective
          apply Subtype.ext
          exact congrArg Subtype.val (Equiv.apply_symm_apply ord _)
        right_inv := fun u => by
          apply Subtype.ext
          dsimp
          rw [Fin.castSucc_castPred]
          exact congrArg Subtype.val (Equiv.apply_symm_apply ord ⟨u.val, Finset.mem_of_mem_erase u.property⟩) }
    have hih := ih P hdeg T' ord'
    -- Now in R := P.subposet (· ∉ T'), delete vL!
    let R := P.subposet (fun x => x ∉ T')
    have hvL_not_T' : vL ∉ T' := Finset.notMem_erase vL T
    let vLR : {x : V // x ∉ T'} := ⟨vL, hvL_not_T'⟩
    -- Bound incompDeg R vLR + |{j < last | ord j ∥ vL}| ≤ incompDeg P vL ≤ D.
    let delInc : Finset V :=
      (Finset.univ.filter (fun j : Fin m => P.incomp (ord j.castSucc).val vL)).image
        (fun j => (ord j.castSucc).val)
    have hdel_card : delInc.card =
        (Finset.univ.filter (fun j : Fin (m + 1) =>
          j < Fin.last m ∧ P.incomp (ord j).val (ord (Fin.last m)).val)).card := by
      have hinj : Function.Injective (fun j : Fin m => (ord j.castSucc).val) :=
        fun a b h => Fin.castSucc_injective m (ord.injective (Subtype.ext h))
      rw [Finset.card_image_of_injective _ hinj]
      refine Finset.card_bij
        (fun j _ => j.castSucc)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j,
          (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Fin.castSucc_injective m h)
        (fun j hj => by
          rcases Finset.mem_filter.mp hj with ⟨_, hlt, hinc⟩
          refine ⟨j.castPred hlt.ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.castSucc_castPred j hlt.ne⟩
          simpa [Fin.castSucc_castPred] using hinc)
    have hdisj_inc : Disjoint ((incompNbhd R vLR).image Subtype.val) delInc := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨j, _, hj_eq⟩
      apply u.property
      rw [← hj_eq]
      exact Finset.mem_erase.mpr
        ⟨fun h => (Fin.castSucc_lt_last j).ne (ord.injective (Subtype.ext h)),
         (ord j.castSucc).property⟩
    have hsub_inc : (incompNbhd R vLR).image Subtype.val ∪ delInc ⊆ incompNbhd P vL := by
      intro z hz
      rw [incompNbhd, Finset.mem_filter]
      refine ⟨Finset.mem_univ z, ?_⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_image.mp hz1 with ⟨u, hu, rfl⟩
        rw [incompNbhd, Finset.mem_filter] at hu
        exact ⟨fun h => hu.2.1 (Subtype.ext h), hu.2.2.1, hu.2.2.2⟩
      · rcases Finset.mem_image.mp hz2 with ⟨j, hj, rfl⟩
        exact P.incomp_symm (Finset.mem_filter.mp hj).2
    have hdeg_R_le : incompDeg R vLR +
        (Finset.univ.filter (fun j : Fin (m + 1) =>
          j < Fin.last m ∧ P.incomp (ord j).val (ord (Fin.last m)).val)).card ≤ D := by
      have hcard_u := Finset.card_le_card hsub_inc
      rw [Finset.card_union_of_disjoint hdisj_inc,
        Finset.card_image_of_injective _ Subtype.val_injective, hdel_card] at hcard_u
      exact le_trans hcard_u (hdeg vL)
    -- Relate R.deleteVertex vLR ≃ P.subposet (· ∉ T).
    let eSub : {u : {x : V // x ∉ T'} // u ≠ vLR} ≃ {x : V // x ∉ T} :=
      { toFun := fun u => ⟨u.val.val, fun hxT => by
          by_cases hxv : u.val.val = vL
          · exact u.property (Subtype.ext hxv)
          · exact u.val.property (Finset.mem_erase.mpr ⟨hxv, hxT⟩)⟩
        invFun := fun x => ⟨⟨x.val, fun h => x.property (Finset.mem_of_mem_erase h)⟩,
          fun h => x.property (congrArg Subtype.val h ▸ hvL)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcongr : (R.deleteVertex vLR).equivCongr eSub = P.subposet (fun x => x ∉ T) := by
      cases P; rfl
    have hext_eq : extCount (R.deleteVertex vLR) = extCount (P.subposet (fun x => x ∉ T)) := by
      rw [← hcongr, extCount_equivCongr]
    have hstep : extCount R ≤
        (D + 1 - (Finset.univ.filter (fun j : Fin (m + 1) =>
          j < Fin.last m ∧ P.incomp (ord j).val (ord (Fin.last m)).val)).card) *
        extCount (P.subposet (fun x => x ∉ T)) := by
      calc extCount R
          ≤ (incompDeg R vLR + 1) * extCount (R.deleteVertex vLR) :=
            extCount_le_incompDeg_succ_mul_deleteVertex R vLR
        _ ≤ (D + 1 - (Finset.univ.filter (fun j : Fin (m + 1) =>
              j < Fin.last m ∧ P.incomp (ord j).val (ord (Fin.last m)).val)).card) *
            extCount (P.subposet (fun x => x ∉ T)) := by
            rw [hext_eq]
            exact Nat.mul_le_mul_right _ (by omega)
    -- Match the prefix product on Fin m with Fin.prod_univ_castSucc!
    have hprod_eq :
        (∏ i : Fin (m + 1), (D + 1 -
          (Finset.univ.filter (fun j : Fin (m + 1) => j < i ∧ P.incomp (ord j).val (ord i).val)).card)) =
        (∏ i : Fin m, (D + 1 -
          (Finset.univ.filter (fun j : Fin m => j < i ∧ P.incomp (ord' j).val (ord' i).val)).card)) *
        (D + 1 - (Finset.univ.filter (fun j : Fin (m + 1) =>
          j < Fin.last m ∧ P.incomp (ord j).val (ord (Fin.last m)).val)).card) := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      refine Finset.card_bij
        (fun j hj => j.castPred (lt_trans (Finset.mem_filter.mp hj).2.1 (Fin.castSucc_lt_last i)).ne)
        (fun j hj => by
          rcases Finset.mem_filter.mp hj with ⟨_, hji, hinc⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact Fin.castSucc_lt_castSucc_iff.mp (by simpa [Fin.castSucc_castPred] using hji)
          · change P.incomp (ord ((j.castPred _).castSucc)).val (ord i.castSucc).val
            simpa [Fin.castSucc_castPred] using hinc)
        (fun a ha b hb heq => by
          have := congrArg Fin.castSucc heq
          simpa [Fin.castSucc_castPred] using this)
        (fun j hj => by
          rcases Finset.mem_filter.mp hj with ⟨_, hji, hinc⟩
          refine ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.mpr hji, hinc⟩, ?_⟩
          ext; rfl)
    calc extCount P
        ≤ (∏ i : Fin m, (D + 1 -
            (Finset.univ.filter (fun j : Fin m => j < i ∧ P.incomp (ord' j).val (ord' i).val)).card)) *
          extCount R := hih
      _ ≤ (∏ i : Fin m, (D + 1 -
            (Finset.univ.filter (fun j : Fin m => j < i ∧ P.incomp (ord' j).val (ord' i).val)).card)) *
          ((D + 1 - (Finset.univ.filter (fun j : Fin (m + 1) =>
            j < Fin.last m ∧ P.incomp (ord j).val (ord (Fin.last m)).val)).card) *
          extCount (P.subposet (fun x => x ∉ T))) := Nat.mul_le_mul_left _ hstep
      _ = (∏ i : Fin (m + 1), (D + 1 -
            (Finset.univ.filter (fun j : Fin (m + 1) => j < i ∧ P.incomp (ord j).val (ord i).val)).card)) *
          extCount (P.subposet (fun x => x ∉ T)) := by
          rw [hprod_eq, mul_assoc]

/-- **Karamata Full-Size Fiber Bound**: whenever $|T| = D$ ($D \ge 1$) with $2m$ ordered
incomparable pairs inside $T$, $e(P) \le K(D, m) \, e(P[V \setminus T])$. -/
theorem extCount_le_karamata_mul_compl {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D m : ℕ) (hD : 1 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    (T : Finset V) (hcard : T.card = D)
    (hm : ((T ×ˢ T).filter (fun p => P.incomp p.1 p.2)).card = 2 * m) :
    extCount P ≤ karamataBound D m * extCount (P.subposet (fun x => x ∉ T)) := by
  have hcard_coe : Fintype.card {v : V // v ∈ T} = D := by rw [Fintype.card_coe, hcard]
  let ord : Fin D ≃ {v : V // v ∈ T} := (Fintype.equivFinOfCardEq hcard_coe).symm
  let f : Fin D → ℕ := fun i =>
    (Finset.univ.filter (fun j : Fin D => j < i ∧ P.incomp (ord j).val (ord i).val)).card
  have hf_le : ∀ i : Fin D, f i ≤ D + 1 := fun i =>
    le_trans (Finset.card_le_univ _) (by simp)
  have hsum_f : (∑ i : Fin D, f i) = m := by
    let ltPairs : Finset (Fin D × Fin D) :=
      Finset.univ.filter (fun p => p.1 < p.2 ∧ P.incomp (ord p.1).val (ord p.2).val)
    let gtPairs : Finset (Fin D × Fin D) :=
      Finset.univ.filter (fun p => p.2 < p.1 ∧ P.incomp (ord p.1).val (ord p.2).val)
    have hsum_eq_lt : (∑ i : Fin D, f i) = ltPairs.card := by
      dsimp [f, ltPairs]
      have hprod : (Finset.univ : Finset (Fin D × Fin D)) = Finset.univ ×ˢ Finset.univ := rfl
      rw [hprod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hgt_eq_lt : gtPairs.card = ltPairs.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinc⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, P.incomp_symm hinc⟩)
        (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨_, hlt, hinc⟩
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, P.incomp_symm hinc⟩,
            rfl⟩)
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hunion_card : (ltPairs ∪ gtPairs).card = 2 * m := by
      rw [← hm]
      refine Finset.card_bij (fun p _ => ((ord p.1).val, (ord p.2).val))
        (fun p hp => by
          have hinc : P.incomp (ord p.1).val (ord p.2).val := by
            rcases Finset.mem_union.mp hp with h1 | h2
            · exact (Finset.mem_filter.mp h1).2.2
            · exact (Finset.mem_filter.mp h2).2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(ord p.1).property, (ord p.2).property⟩, hinc⟩)
        (fun a _ b _ h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (ord.injective (Subtype.ext h1)) (ord.injective (Subtype.ext h2)))
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqT, hinc⟩
          rcases Finset.mem_product.mp hqT with ⟨hq1, hq2⟩
          let i := ord.symm ⟨q.1, hq1⟩
          let j := ord.symm ⟨q.2, hq2⟩
          have hne : i ≠ j := fun h => hinc.1 (by
            have := congrArg (fun k => (ord k).val) h
            simpa [i, j] using this)
          refine ⟨(i, j), ?_, by simp [i, j]⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa [i, j] using hinc⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by simpa [i, j] using hinc⟩))
    rw [Finset.card_union_of_disjoint hdisj, hgt_eq_lt] at hunion_card
    omega
  have hm_le : m ≤ D * D := by
    have hle2 : 2 * m ≤ (T ×ˢ T).card := by rw [← hm]; exact Finset.card_filter_le _ _
    rw [Finset.card_product, hcard] at hle2
    omega
  calc extCount P
      ≤ (∏ i : Fin D, (D + 1 - f i)) * extCount (P.subposet (fun x => x ∉ T)) :=
        extCount_le_prod_peel_subposet_compl P D D hdeg T ord
    _ ≤ karamataBound D m * extCount (P.subposet (fun x => x ∉ T)) :=
        Nat.mul_le_mul_right _ (prod_le_karamata D m hD hm_le f hf_le hsum_f)

/-- Restriction of a linear extension of `R` to a subposet `R.subposet p`. -/
noncomputable def restrictLinearExtSub {W : Type u} [Fintype W] [DecidableEq W]
    (R : FinPoset W) (p : W → Prop) [DecidablePred p] (σ : LinearExtension R) :
    LinearExtension (R.subposet p) :=
  let subSet : Finset (Fin (Fintype.card W)) :=
    Finset.univ.filter (fun k => p (σ.val.symm k))
  have hcard : subSet.card = Fintype.card {w : W // p w} := by
    refine Finset.card_bij (fun k hk => ⟨σ.val.symm k, by
        dsimp only [subSet] at hk
        exact (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => σ.val.symm.injective (congrArg Subtype.val h))
      (fun u _ => ⟨σ.val u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using u.property⟩,
        by apply Subtype.ext; simp⟩)
  let eOrd : Fin (Fintype.card {w : W // p w}) ≃o subSet :=
    (Finset.orderIsoOfFin subSet hcard).trans (OrderIso.refl _)
  let f : {w : W // p w} ≃ Fin (Fintype.card {w : W // p w}) :=
    { toFun := fun u => eOrd.symm ⟨σ.val u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using u.property⟩⟩
      invFun := fun k => ⟨σ.val.symm (eOrd k).val, (Finset.mem_filter.mp (eOrd k).property).2⟩
      left_inv := fun u => by apply Subtype.ext; simp
      right_inv := fun k => by apply eOrd.injective; apply Subtype.ext; simp }
  ⟨f, fun a b hab => by
    have hlt : σ.val a.val < σ.val b.val := σ.property a.val b.val hab
    exact (eOrd.symm.lt_iff_lt).mpr hlt⟩

/-- Key order-preserving property of `restrictLinearExtSub`:
`(restrictLinearExtSub R p σ).val a < (restrictLinearExtSub R p σ).val b ↔ σ.val a.val < σ.val b.val`. -/
theorem restrictLinearExtSub_lt_iff {W : Type u} [Fintype W] [DecidableEq W]
    (R : FinPoset W) (p : W → Prop) [DecidablePred p] (σ : LinearExtension R)
    (a b : {w : W // p w}) :
    (restrictLinearExtSub R p σ).val a < (restrictLinearExtSub R p σ).val b ↔
      σ.val a.val < σ.val b.val := by
  unfold restrictLinearExtSub
  simp only [OrderIso.trans_refl, Equiv.coe_fn_mk, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

/-- Exact gap rank of `v : W` relative to `R₀ = R.subposet p`:
number of `u ∈ R₀` preceding `v` in `σ`. -/
def subGap {W : Type u} [Fintype W] [DecidableEq W]
    {R : FinPoset W} {p : W → Prop} [DecidablePred p]
    (σ : LinearExtension R) (v : W) : ℕ :=
  (Finset.univ.filter (fun u : {w : W // p w} => σ.val u.val < σ.val v)).card

theorem subGap_le_iff {W : Type u} [Fintype W] [DecidableEq W]
    {R : FinPoset W} {p : W → Prop} [DecidablePred p]
    (σ : LinearExtension R) {v : W} (hv : ¬ p v) (u : {w : W // p w}) :
    subGap (p := p) σ v ≤ ((restrictLinearExtSub R p σ).val u).val ↔ σ.val v < σ.val u.val := by
  let σ₀ := restrictLinearExtSub R p σ
  have hcard_u : (Finset.univ.filter (fun w : {w : W // p w} => σ.val w.val < σ.val u.val)).card =
      (σ₀.val u).val := by
    rw [← card_before_eq_val σ₀.val u]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (restrictLinearExtSub_lt_iff R p σ w u).symm
  rw [← hcard_u, subGap]
  have hne : v ≠ u.val := fun h => hv (h ▸ u.property)
  constructor
  · intro hle
    by_contra hnot
    have huv : σ.val u.val < σ.val v :=
      lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hne (σ.val.injective h.symm))
    have hss : Finset.univ.filter (fun w : {w : W // p w} => σ.val w.val < σ.val u.val) ⊂
        Finset.univ.filter (fun w : {w : W // p w} => σ.val w.val < σ.val v) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_trans (Finset.mem_filter.mp hw).2 huv⟩, fun heq => ?_⟩
      have hu_mem : u ∈ Finset.univ.filter (fun w : {w : W // p w} => σ.val w.val < σ.val v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      rw [← heq, Finset.mem_filter] at hu_mem
      exact lt_irrefl _ hu_mem.2
    exact not_lt_of_ge hle (Finset.card_lt_card hss)
  · intro hvu
    apply Finset.card_le_card
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hw).2 hvu⟩

/-- **Chain-Insertion Shifted Gap Fiber Bound**:
If $c : \mathrm{Fin}\,h \to W$ is a strict chain in $R$ with $\pi_R(c_i) \le D$ ($D \ge 1$) and
$u_\star \notin \mathrm{range}(c)$ is incomparable to all $c_i$ and comparable to every other
element of $U := W \setminus \mathrm{range}(c)$, then
$e(R) \le M_{\mathrm{ch}}(D, h) \, e(R[U])$. -/
theorem extCount_le_chainGapBound_mul_compl {W : Type u} [Fintype W] [DecidableEq W]
    (R : FinPoset W) (D h : ℕ) (hD : 1 ≤ D)
    (c : Fin h → W) (hc_mono : ∀ i j : Fin h, i < j → R.lt (c i) (c j))
    (hdeg : ∀ i : Fin h, incompDeg R (c i) ≤ D)
    (uStar : W) (huStar_not : ∀ i : Fin h, uStar ≠ c i)
    (huStar_inc : ∀ i : Fin h, R.incomp uStar (c i))
    (huStar_comp : ∀ u : W, (∀ i : Fin h, u ≠ c i) → u ≠ uStar → ¬ R.incomp uStar u) :
    extCount R ≤ chainGapBound D h * extCount (R.subposet (fun z => ∀ i : Fin h, z ≠ c i)) := by
  let p : W → Prop := fun z => ∀ i : Fin h, z ≠ c i
  let R₀ := R.subposet p
  have hc_inj : Function.Injective c := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact R.lt_irrefl _ (hij ▸ hc_mono i j hlt)
    · exact R.lt_irrefl _ (hij ▸ hc_mono j i hgt)
  -- For each σ₀ ∈ LinearExtension R₀, count the fiber {σ | restrictLinearExtSub σ = σ₀}.
  have hfiber : ∀ σ₀ : LinearExtension R₀,
      ((Finset.univ : Finset (LinearExtension R)).filter
        (fun σ => restrictLinearExtSub R p σ = σ₀)).card ≤ chainGapBound D h := by
    intro σ₀
    let g₀ : ℕ := (σ₀.val ⟨uStar, huStar_not⟩).val
    let lo (v : W) : ℕ :=
      (Finset.univ.filter (fun u : {w : W // p w} => R.lt u.val v)).sup (fun u => (σ₀.val u).val + 1)
    let hiSet (v : W) : Finset ℕ :=
      (Finset.univ.filter (fun u : {w : W // p w} => R.lt v u.val)).image (fun u => (σ₀.val u).val)
    let hiVal (v : W) : ℕ :=
      if hne : (hiSet v).Nonempty then (hiSet v).min' hne else Fintype.card {w : W // p w}
    -- Key properties of lo (c i) and hiVal (c i):
    have hlo_le_g0 : ∀ i : Fin h, lo (c i) ≤ g₀ := by
      intro i
      refine Finset.sup_le fun u hu => ?_
      have hlt_u : R.lt u.val (c i) := (Finset.mem_filter.mp hu).2
      have hne_u : u.val ≠ uStar := fun h => (huStar_inc i).2.1 (h ▸ hlt_u)
      have hcomp := huStar_comp u.val u.property hne_u
      rcases R.lt_or_gt_or_incomp_of_ne hne_u with hlt | hgt | hinc
      · exact Nat.succ_le_of_lt (σ₀.property u ⟨uStar, huStar_not⟩ hlt)
      · exact False.elim ((huStar_inc i).2.1 (R.lt_trans hgt hlt_u))
      · exact False.elim (hcomp (R.incomp_symm hinc))
    have hg0_lt_hi : ∀ i : Fin h, g₀ + 1 ≤ hiVal (c i) := by
      intro i
      dsimp [hiVal]
      split_ifs with hne
      · have hmem := Finset.min'_mem (hiSet (c i)) hne
        rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
        rw [← heq]
        have hlt_u : R.lt (c i) u.val := (Finset.mem_filter.mp hu).2
        have hne_u : u.val ≠ uStar := fun h => (huStar_inc i).2.2 (h ▸ hlt_u)
        have hcomp := huStar_comp u.val u.property hne_u
        rcases R.lt_or_gt_or_incomp_of_ne hne_u with hlt | hgt | hinc
        · exact False.elim ((huStar_inc i).2.2 (R.lt_trans hlt_u hlt))
        · exact Nat.succ_le_of_lt (σ₀.property ⟨uStar, huStar_not⟩ u hgt)
        · exact False.elim (hcomp (R.incomp_symm hinc))
      · exact (σ₀.val ⟨uStar, huStar_not⟩).isLt
    have hhi_le_lo_add_D : ∀ i : Fin h, hiVal (c i) ≤ lo (c i) + D := by
      intro i
      have hle_card : hiVal (c i) ≤ Fintype.card {w : W // p w} := by
        dsimp [hiVal]
        split_ifs with hne
        · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet (c i)) hne) with ⟨u, _, heq⟩
          rw [← heq]
          exact le_of_lt (σ₀.val u).isLt
        · exact le_refl _
      -- Every k with lo (c i) ≤ k < hiVal (c i) gives u = σ₀.symm k with R.incomp (c i) u.val!
      let midIdx : Finset ℕ := Finset.Ico (lo (c i)) (hiVal (c i))
      have hcard_mid : midIdx.card ≤ D := by
        calc midIdx.card
            ≤ (incompNbhd R (c i)).card := by
              refine Finset.card_le_card_of_injOn
                (fun k => if hk : k < Fintype.card {w : W // p w} then (σ₀.val.symm ⟨k, hk⟩).val else c i)
                (fun k hk => by
                  rw [Finset.mem_coe, Finset.mem_Ico] at hk
                  have hk_lt : k < Fintype.card {w : W // p w} := lt_of_lt_of_le hk.2 hle_card
                  simp only [hk_lt, ↓reduceDIte, Finset.mem_coe, incompNbhd, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  let u := σ₀.val.symm ⟨k, hk_lt⟩
                  have hu_rank : (σ₀.val u).val = k := by simp [u]
                  have hne_cu : c i ≠ u.val := (u.property i).symm
                  have hnot_uc : ¬ R.lt u.val (c i) := by
                    intro hlt
                    have hsup : (σ₀.val u).val + 1 ≤ lo (c i) :=
                      Finset.le_sup (f := fun w : {w : W // p w} => (σ₀.val w).val + 1)
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
                    omega
                  have hnot_cu : ¬ R.lt (c i) u.val := by
                    intro hlt
                    have hmem : k ∈ hiSet (c i) :=
                      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩, hu_rank⟩
                    have hne_s : (hiSet (c i)).Nonempty := ⟨k, hmem⟩
                    have hmin_le : hiVal (c i) ≤ k := by
                      dsimp [hiVal]
                      simp only [hne_s, ↓reduceDIte]
                      exact Finset.min'_le _ k hmem
                    omega
                  exact ⟨hne_cu, hnot_cu, hnot_uc⟩)
                (fun k₁ hk₁ k₂ hk₂ heq => by
                  rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
                  have h1 : k₁ < Fintype.card {w : W // p w} := lt_of_lt_of_le hk₁.2 hle_card
                  have h2 : k₂ < Fintype.card {w : W // p w} := lt_of_lt_of_le hk₂.2 hle_card
                  simp only [h1, h2, ↓reduceDIte] at heq
                  have hsub : σ₀.val.symm ⟨k₁, h1⟩ = σ₀.val.symm ⟨k₂, h2⟩ := Subtype.ext heq
                  exact congrArg Fin.val (σ₀.val.symm.injective hsub))
          _ ≤ D := hdeg i
      rw [Nat.card_Ico] at hcard_mid
      omega
    have hlo_mono : ∀ i j : Fin h, i ≤ j → lo (c i) ≤ lo (c j) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_refl _
      · refine Finset.sup_le fun u hu => ?_
        exact Finset.le_sup (f := fun w : {w : W // p w} => (σ₀.val w).val + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, R.lt_trans (Finset.mem_filter.mp hu).2 (hc_mono i j hlt)⟩)
    -- Define the shift vector s : Fin h → Fin D by s i = lo (c i) + (D - 1) - g₀.
    let s : Fin h → Fin D := fun i =>
      ⟨lo (c i) + (D - 1) - g₀, by
        have h1 := hlo_le_g0 i
        omega⟩
    have hs_mono : ∀ i j : Fin h, i ≤ j → (s i).val ≤ (s j).val := by
      intro i j hij
      have h1 := hlo_mono i j hij
      dsimp [s]
      omega
    have hs_le_bound : chainTupleCount D h s ≤ chainGapBound D h :=
      Finset.le_sup (f := chainTupleCount D h) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_mono⟩)
    -- Map each σ in the fiber to x : Fin h → Fin (2 * D) with x i = subGap σ (c i) + (D - 1) - g₀.
    have hgap_bounds : ∀ σ : LinearExtension R, restrictLinearExtSub R p σ = σ₀ →
        ∀ i : Fin h, lo (c i) ≤ subGap (p := p) σ (c i) ∧ subGap (p := p) σ (c i) ≤ hiVal (c i) := by
      intro σ hσ i
      have hnotp : ¬ p (c i) := fun hp => hp i rfl
      constructor
      · refine Finset.sup_le fun u hu => ?_
        have hlt_u : R.lt u.val (c i) := (Finset.mem_filter.mp hu).2
        have hσ_u : σ.val u.val < σ.val (c i) := σ.property u.val (c i) hlt_u
        have hnot_le : ¬ subGap (p := p) σ (c i) ≤ (σ₀.val u).val := by
          rw [← hσ, subGap_le_iff σ hnotp u]
          exact not_lt_of_gt hσ_u
        omega
      · dsimp [hiVal]
        split_ifs with hne
        · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet (c i)) hne) with ⟨u, hu, heq⟩
          rw [← heq]
          have hlt_u : R.lt (c i) u.val := (Finset.mem_filter.mp hu).2
          have hσ_u : σ.val (c i) < σ.val u.val := σ.property (c i) u.val hlt_u
          rw [← hσ]
          exact (subGap_le_iff σ hnotp u).mpr hσ_u
        · exact Finset.card_le_univ _
    let targetSet : Finset (Fin h → Fin (2 * D)) :=
      Finset.univ.filter (fun x : Fin h → Fin (2 * D) =>
        (∀ i j : Fin h, i ≤ j → (x i).val ≤ (x j).val) ∧
        (∀ i : Fin h, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))
    have hcard_le_target :
        ((Finset.univ : Finset (LinearExtension R)).filter
          (fun σ => restrictLinearExtSub R p σ = σ₀)).card ≤ targetSet.card := by
      refine Finset.card_le_card_of_injOn
        (fun σ i =>
          if hlt : subGap (p := p) σ (c i) + (D - 1) - g₀ < 2 * D then
            ⟨subGap (p := p) σ (c i) + (D - 1) - g₀, hlt⟩
          else ⟨0, by omega⟩)
        (fun σ hσ => by
          rw [Finset.mem_coe, Finset.mem_filter] at hσ
          have hσ_eq : restrictLinearExtSub R p σ = σ₀ := hσ.2
          have hlt_all : ∀ i : Fin h, subGap (p := p) σ (c i) + (D - 1) - g₀ < 2 * D := by
            intro i
            have hb := hgap_bounds σ hσ_eq i
            have h1 := hlo_le_g0 i
            have h2 := hg0_lt_hi i
            have h3 := hhi_le_lo_add_D i
            omega
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro i j hij
            simp only [hlt_all i, hlt_all j, ↓reduceDIte]
            have hg_mono : subGap (p := p) σ (c i) ≤ subGap (p := p) σ (c j) := by
              rcases eq_or_lt_of_le hij with rfl | hlt
              · exact le_refl _
              · apply Finset.card_le_card
                intro u hu
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  lt_trans (Finset.mem_filter.mp hu).2 (σ.property (c i) (c j) (hc_mono i j hlt))⟩
            omega
          · intro i
            simp only [hlt_all i, ↓reduceDIte, s]
            have hb := hgap_bounds σ hσ_eq i
            have h1 := hlo_le_g0 i
            have h2 := hg0_lt_hi i
            have h3 := hhi_le_lo_add_D i
            omega)
        (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
          have hgap_eq : ∀ i : Fin h, subGap (p := p) σ₁ (c i) = subGap (p := p) σ₂ (c i) := by
            intro i
            have hb1 := hgap_bounds σ₁ hσ₁.2 i
            have hb2 := hgap_bounds σ₂ hσ₂.2 i
            have h1 := hlo_le_g0 i
            have h2 := hg0_lt_hi i
            have h3 := hhi_le_lo_add_D i
            have hlt1 : subGap (p := p) σ₁ (c i) + (D - 1) - g₀ < 2 * D := by omega
            have hlt2 : subGap (p := p) σ₂ (c i) + (D - 1) - g₀ < 2 * D := by omega
            have hi := congrArg (fun f => (f i).val) heq
            simp only [hlt1, hlt2, ↓reduceDIte] at hi
            omega
          -- Reconstruct (σ₁.val w).val = (σ₂.val w).val for every w : W!
          apply Subtype.ext
          apply Equiv.ext
          intro w
          apply Fin.ext
          rw [← card_before_eq_val σ₁.val w, ← card_before_eq_val σ₂.val w]
          -- Partition {z : W | σ z < σ w} into {z | p z} and {c i | σ (c i) < σ w}!
          have hpart : ∀ σ : LinearExtension R,
              (Finset.univ.filter (fun z : W => σ.val z < σ.val w)).card =
              (Finset.univ.filter (fun u : {z : W // p z} => σ.val u.val < σ.val w)).card +
              (Finset.univ.filter (fun i : Fin h => σ.val (c i) < σ.val w)).card := by
            intro σ
            let A := Finset.univ.filter (fun z : W => p z ∧ σ.val z < σ.val w)
            let B := Finset.univ.filter (fun z : W => ¬ p z ∧ σ.val z < σ.val w)
            have hdisjAB : Disjoint A B := by
              rw [Finset.disjoint_left]; intro z h1 h2
              exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
            have hunionAB : A ∪ B = Finset.univ.filter (fun z : W => σ.val z < σ.val w) := by
              ext z; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              tauto
            rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB]
            congr 1
            · refine Finset.card_bij
                (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
                (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u hu => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
                  (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            · refine Finset.card_bij
                (fun z hz => Classical.choose (not_forall.mp (Finset.mem_filter.mp hz).2.1))
                (fun z hz => by
                  have hspec := Classical.choose_spec (not_forall.mp (Finset.mem_filter.mp hz).2.1)
                  have hzc : z = c (Classical.choose (not_forall.mp (Finset.mem_filter.mp hz).2.1)) :=
                    not_ne_iff.mp hspec
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc ▸ (Finset.mem_filter.mp hz).2.2⟩)
                (fun a ha b hb hab => by
                  have ha_eq : a = c (Classical.choose (not_forall.mp (Finset.mem_filter.mp ha).2.1)) :=
                    not_ne_iff.mp (Classical.choose_spec (not_forall.mp (Finset.mem_filter.mp ha).2.1))
                  have hb_eq : b = c (Classical.choose (not_forall.mp (Finset.mem_filter.mp hb).2.1)) :=
                    not_ne_iff.mp (Classical.choose_spec (not_forall.mp (Finset.mem_filter.mp hb).2.1))
                  rw [ha_eq, hb_eq, hab])
                (fun i hi => by
                  have hnp : ¬ p (c i) := fun hp => hp i rfl
                  refine ⟨c i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnp,
                    (Finset.mem_filter.mp hi).2⟩, ?_⟩
                  have hspec := Classical.choose_spec (not_forall.mp hnp)
                  exact hc_inj (not_ne_iff.mp hspec).symm)
          rw [hpart σ₁, hpart σ₂]
          by_cases hpw : p w
          · let wu : {z : W // p z} := ⟨w, hpw⟩
            have hleft :
                (Finset.univ.filter (fun u : {z : W // p z} => σ₁.val u.val < σ₁.val wu.val)).card =
                (Finset.univ.filter (fun u : {z : W // p z} => σ₂.val u.val < σ₂.val wu.val)).card := by
              congr 1; ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                ← restrictLinearExtSub_lt_iff R p σ₁ u wu,
                ← restrictLinearExtSub_lt_iff R p σ₂ u wu, hσ₁.2, hσ₂.2]
            have hright :
                (Finset.univ.filter (fun i : Fin h => σ₁.val (c i) < σ₁.val wu.val)).card =
                (Finset.univ.filter (fun i : Fin h => σ₂.val (c i) < σ₂.val wu.val)).card := by
              congr 1; ext i
              have hnp : ¬ p (c i) := fun hp => hp i rfl
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                ← subGap_le_iff σ₁ hnp wu, ← subGap_le_iff σ₂ hnp wu, hσ₁.2, hσ₂.2, hgap_eq i]
            exact congrArg₂ (· + ·) hleft hright
          · obtain ⟨j, hj⟩ := not_forall.mp hpw
            have hwj : w = c j := not_ne_iff.mp hj
            subst hwj
            have hleft :
                (Finset.univ.filter (fun u : {z : W // p z} => σ₁.val u.val < σ₁.val (c j))).card =
                (Finset.univ.filter (fun u : {z : W // p z} => σ₂.val u.val < σ₂.val (c j))).card :=
              hgap_eq j
            have hright :
                (Finset.univ.filter (fun i : Fin h => σ₁.val (c i) < σ₁.val (c j))).card =
                (Finset.univ.filter (fun i : Fin h => σ₂.val (c i) < σ₂.val (c j))).card := by
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hc_ord : ∀ σ : LinearExtension R, σ.val (c i) < σ.val (c j) ↔ i < j := by
                intro σ
                constructor
                · intro hlt
                  by_contra hnot
                  rcases eq_or_lt_of_le (le_of_not_gt hnot) with rfl | hji
                  · exact lt_irrefl _ hlt
                  · exact lt_asymm hlt (σ.property (c j) (c i) (hc_mono j i hji))
                · intro hij; exact σ.property (c i) (c j) (hc_mono i j hij)
              rw [hc_ord σ₁, hc_ord σ₂]
            exact congrArg₂ (· + ·) hleft hright)
    exact le_trans hcard_le_target hs_le_bound
  -- Sum the fiber bound over all σ₀ ∈ LinearExtension R₀!
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount, mul_comm]
  have hsum_fibers :
      Fintype.card (LinearExtension R) =
      ∑ σ₀ : LinearExtension R₀,
        ((Finset.univ : Finset (LinearExtension R)).filter
          (fun σ => restrictLinearExtSub R p σ = σ₀)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext σ; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum_fibers]
  calc ∑ σ₀ : LinearExtension R₀,
        ((Finset.univ : Finset (LinearExtension R)).filter
          (fun σ => restrictLinearExtSub R p σ = σ₀)).card
      ≤ ∑ _σ₀ : LinearExtension R₀, chainGapBound D h :=
        Finset.sum_le_sum fun σ₀ _ => hfiber σ₀
    _ = Fintype.card (LinearExtension R₀) * chainGapBound D h := by simp

end KaramataAndCaroWei

end PosetBalance
