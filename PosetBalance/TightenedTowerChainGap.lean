/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.TightenedTowerKaramata

import Mathlib.Tactic

/-!
# Tightened Slot Bound: Shifted Chain-Gap Evaluations and Monotonicity

Boundary shifting for `chainTupleCount`, closed-form `chainGapBound D 3`, fast double-sum
`chain4Count`, and monotonicity `chainGapBound_mul_pow_anti`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section ChainGapBoundsAndSDagger

/-- Shifting $s_0$ down to $0$ and $s_{h - 1}$ up to $D - 1$ never decreases
`chainTupleCount D h s` (for $D \ge 1, h \ge 2$). -/
theorem chainTupleCount_le_shift_zero_top {D h : ℕ} (hD : 1 ≤ D) (hh : 2 ≤ h)
    (s : Fin h → Fin D) (hs : ∀ i j : Fin h, i ≤ j → (s i).val ≤ (s j).val) :
    chainTupleCount D h s ≤
      chainTupleCount D h (fun i =>
        if i.val = 0 then ⟨0, hD⟩
        else if i.val = h - 1 then ⟨D - 1, by omega⟩
        else s i) := by
  let s1 : Fin h → Fin D := fun i => if i.val = 0 then ⟨0, hD⟩ else s i
  let s2 : Fin h → Fin D := fun i => if i.val = h - 1 then ⟨D - 1, by omega⟩ else s1 i
  have hs2_eq : s2 = (fun i =>
      if i.val = 0 then ⟨0, hD⟩
      else if i.val = h - 1 then ⟨D - 1, by omega⟩
      else s i) := by
    funext i
    dsimp [s2, s1]
    split_ifs with hlast h0 <;> try rfl
    omega
  rw [← hs2_eq]
  -- Step 1: chainTupleCount D h s ≤ chainTupleCount D h s1.
  have hstep1 : chainTupleCount D h s ≤ chainTupleCount D h s1 := by
    unfold chainTupleCount
    refine Finset.card_le_card_of_injOn
      (fun x i =>
        if hi : i.val = 0 then
          if hgt : D < (x i).val then ⟨(x i).val - (D + 1), by omega⟩ else x i
        else x i)
      (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        rcases hx.2 with ⟨hx_mono, hx_bd⟩
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i j hij
          by_cases hi : i.val = 0
          · by_cases hj : j.val = 0
            · have heq : i = j := Fin.ext (hi.trans hj.symm)
              subst heq; exact le_refl _
            · simp only [hi, hj, ↓reduceDIte]
              split_ifs with hgt
              · have := hx_mono i j hij; dsimp; omega
              · exact hx_mono i j hij
          · have hj : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
            simp only [hi, hj, ↓reduceDIte]
            exact hx_mono i j hij
        · intro i
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceDIte, s1, ↓reduceIte]
            have hbi := hx_bd i
            have hsi : (s i).val < D := (s i).isLt
            split_ifs with hgt
            · dsimp; omega
            · omega
          · simp only [hi, ↓reduceDIte, s1, ↓reduceIte]
            exact hx_bd i)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        funext i
        have hi := congrArg (fun f => (f i).val) heq
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte] at hi
          have hb1 := hx₁.2.2 i
          have hb2 := hx₂.2.2 i
          have hsi : (s i).val < D := (s i).isLt
          by_cases hg1 : D < (x₁ i).val <;> by_cases hg2 : D < (x₂ i).val
          · simp only [hg1, hg2, ↓reduceDIte] at hi; exact Fin.ext (by omega)
          · simp only [hg1, hg2, ↓reduceDIte] at hi; omega
          · simp only [hg1, hg2, ↓reduceDIte] at hi; omega
          · simp only [hg1, hg2, ↓reduceDIte] at hi; exact Fin.ext hi
        · simp only [h0, ↓reduceDIte] at hi
          exact Fin.ext hi)
  -- Step 2: chainTupleCount D h s1 ≤ chainTupleCount D h s2.
  have hstep2 : chainTupleCount D h s1 ≤ chainTupleCount D h s2 := by
    unfold chainTupleCount
    refine Finset.card_le_card_of_injOn
      (fun x i =>
        if hi : i.val = h - 1 then
          if hlt : (x i).val < D - 1 then ⟨(x i).val + (D + 1), by omega⟩ else x i
        else x i)
      (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        rcases hx.2 with ⟨hx_mono, hx_bd⟩
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i j hij
          by_cases hj : j.val = h - 1
          · by_cases hi : i.val = h - 1
            · have heq : i = j := Fin.ext (hi.trans hj.symm)
              subst heq; exact le_refl _
            · simp only [hi, hj, ↓reduceDIte]
              split_ifs with hlt
              · have := hx_mono i j hij; dsimp; omega
              · exact hx_mono i j hij
          · have hi : i.val ≠ h - 1 := by
              have h1 : i.val ≤ j.val := hij
              have h2 : j.val < h := j.isLt
              omega
            simp only [hi, hj, ↓reduceDIte]
            exact hx_mono i j hij
        · intro i
          by_cases hi : i.val = h - 1
          · simp only [hi, ↓reduceDIte, s2, ↓reduceIte]
            have hbi := hx_bd i
            have hsi : (s1 i).val < D := (s1 i).isLt
            split_ifs with hlt
            · dsimp; omega
            · omega
          · simp only [hi, ↓reduceDIte, s2, ↓reduceIte]
            exact hx_bd i)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
        funext i
        have hi := congrArg (fun f => (f i).val) heq
        by_cases hl : i.val = h - 1
        · simp only [hl, ↓reduceDIte] at hi
          have hb1 := hx₁.2.2 i
          have hb2 := hx₂.2.2 i
          have hsi : (s1 i).val < D := (s1 i).isLt
          by_cases hg1 : (x₁ i).val < D - 1 <;> by_cases hg2 : (x₂ i).val < D - 1
          · simp only [hg1, hg2, ↓reduceDIte] at hi; exact Fin.ext (by omega)
          · simp only [hg1, hg2, ↓reduceDIte] at hi; omega
          · simp only [hg1, hg2, ↓reduceDIte] at hi; omega
          · simp only [hg1, hg2, ↓reduceDIte] at hi; exact Fin.ext hi
        · simp only [hl, ↓reduceDIte] at hi
          exact Fin.ext hi)
  exact le_trans hstep1 hstep2

/-- **Monotonicity of `chainGapBound` in $h$**: dropping the last $h_2 - h_1$ coordinates
gives $M_{\mathrm{ch}}(D, h_2) \le M_{\mathrm{ch}}(D, h_1) (D + 1)^{h_2 - h_1}$. -/
theorem chainGapBound_le_mul_pow {D h₁ h₂ : ℕ} (hD : 1 ≤ D) (hle : h₁ ≤ h₂) :
    chainGapBound D h₂ ≤ chainGapBound D h₁ * (D + 1) ^ (h₂ - h₁) := by
  refine Finset.sup_le fun s hs => ?_
  have hs_mono : ∀ i j : Fin h₂, i ≤ j → (s i).val ≤ (s j).val := (Finset.mem_filter.mp hs).2
  let s₁ : Fin h₁ → Fin D := fun i => s ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have hs₁_mono : ∀ i j : Fin h₁, i ≤ j → (s₁ i).val ≤ (s₁ j).val :=
    fun i j hij => hs_mono _ _ hij
  have hs₁_le : chainTupleCount D h₁ s₁ ≤ chainGapBound D h₁ :=
    Finset.le_sup (f := chainTupleCount D h₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ s₁, hs₁_mono⟩)
  -- Inject valid h₂-tuples into (valid h₁-tuples) × (Fin (h₂ - h₁) → Fin (D + 1)).
  let T₁ := Finset.univ.filter (fun x : Fin h₁ → Fin (2 * D) =>
    (∀ i j : Fin h₁, i ≤ j → (x i).val ≤ (x j).val) ∧
    (∀ i : Fin h₁, (s₁ i).val ≤ (x i).val ∧ (x i).val ≤ (s₁ i).val + D))
  let T₂ := Finset.univ.filter (fun x : Fin h₂ → Fin (2 * D) =>
    (∀ i j : Fin h₂, i ≤ j → (x i).val ≤ (x j).val) ∧
    (∀ i : Fin h₂, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))
  have hcard_le : T₂.card ≤ T₁.card * (D + 1) ^ (h₂ - h₁) := by
    have hrhs : T₁.card * (D + 1) ^ (h₂ - h₁) =
        Fintype.card ({x : Fin h₁ → Fin (2 * D) // x ∈ T₁} × (Fin (h₂ - h₁) → Fin (D + 1))) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hrhs, ← Fintype.card_coe T₂]
    refine Fintype.card_le_of_injective
      (fun x =>
        let x₁ : Fin h₁ → Fin (2 * D) := fun i => x.val ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
        let x₂ : Fin (h₂ - h₁) → Fin (D + 1) := fun j =>
          let idx : Fin h₂ := ⟨h₁ + j.val, by omega⟩
          ⟨(x.val idx).val - (s idx).val, by
            have hb := (Finset.mem_filter.mp x.property).2.2 idx
            omega⟩
        (⟨x₁, by
          rcases (Finset.mem_filter.mp x.property).2 with ⟨hm, hb⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i j hij => hm _ _ hij, fun i => hb ⟨i.val, lt_of_lt_of_le i.isLt hle⟩⟩⟩, x₂))
      (fun a b heq => by
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        apply Subtype.ext
        funext i
        by_cases hi : i.val < h₁
        · have := congrArg (fun u => u.val ⟨i.val, hi⟩) h1
          exact this
        · let j : Fin (h₂ - h₁) := ⟨i.val - h₁, by omega⟩
          have hj_eq : (⟨h₁ + j.val, by omega⟩ : Fin h₂) = i := Fin.ext (by dsimp [j]; omega)
          have h2j := congrArg (fun f => (f j).val) h2
          dsimp [j] at h2j
          have hba := (Finset.mem_filter.mp a.property).2.2 i
          have hbb := (Finset.mem_filter.mp b.property).2.2 i
          have hidx1 : (a.val ⟨h₁ + (i.val - h₁), by omega⟩).val = (a.val i).val := by rw [hj_eq]
          have hidx2 : (b.val ⟨h₁ + (i.val - h₁), by omega⟩).val = (b.val i).val := by rw [hj_eq]
          have hsidx : (s ⟨h₁ + (i.val - h₁), by omega⟩).val = (s i).val := by rw [hj_eq]
          rw [hidx1, hidx2, hsidx] at h2j
          exact Fin.ext (by omega))
  exact le_trans hcard_le (Nat.mul_le_mul_right _ hs₁_le)

theorem chainGapBound_mul_pow_anti {D h₁ h₂ : ℕ} (hD : 1 ≤ D) (hle : h₁ ≤ h₂) (h2D : h₂ ≤ D) :
    chainGapBound D h₂ * (D + 1) ^ (D - h₂) ≤ chainGapBound D h₁ * (D + 1) ^ (D - h₁) := by
  calc chainGapBound D h₂ * (D + 1) ^ (D - h₂)
      ≤ (chainGapBound D h₁ * (D + 1) ^ (h₂ - h₁)) * (D + 1) ^ (D - h₂) :=
        Nat.mul_le_mul_right _ (chainGapBound_le_mul_pow hD hle)
    _ = chainGapBound D h₁ * ((D + 1) ^ (h₂ - h₁) * (D + 1) ^ (D - h₂)) := by ring
    _ = chainGapBound D h₁ * (D + 1) ^ (D - h₁) := by
        rw [← pow_add]
        congr 2; omega

/-- Closed-form $h = 2$ chain gap bound: $M_{\mathrm{ch}}(D, 2) \le D(D + 2)$. -/
theorem chainGapBound_two_le (D : ℕ) (hD : 1 ≤ D) :
    chainGapBound D 2 ≤ D * (D + 2) := by
  refine Finset.sup_le fun s _ => ?_
  unfold chainTupleCount
  let bad : Fin 2 → Fin (2 * D) :=
    fun i => if i.val = 0 then ⟨(s 0).val + D, by have := (s 0).isLt; omega⟩
             else ⟨(s 1).val, by have := (s 1).isLt; omega⟩
  let box : Finset (Fin 2 → Fin (2 * D)) :=
    Finset.univ.filter (fun x => ∀ i : Fin 2, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D)
  have hbad_mem : bad ∈ box := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    fin_cases i <;> simp [bad]
  have hsub : (Finset.univ.filter (fun x : Fin 2 → Fin (2 * D) =>
      (∀ i j : Fin 2, i ≤ j → (x i).val ≤ (x j).val) ∧
      (∀ i : Fin 2, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))) ⊆ box.erase bad := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hm, hb⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    intro hxeq
    have h01 := hm 0 1 (by decide)
    rw [hxeq] at h01
    have hs1 : (s 1).val < D := (s 1).isLt
    simp [bad] at h01
    omega
  have hbox_card : box.card ≤ (D + 1) * (D + 1) := by
    have hrhs : (D + 1) * (D + 1) = Fintype.card (Fin (D + 1) × Fin (D + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [hrhs, ← Fintype.card_coe box]
    refine Fintype.card_le_of_injective
      (fun x =>
        (⟨(x.val 0).val - (s 0).val, by have := (Finset.mem_filter.mp x.property).2 0; omega⟩,
         ⟨(x.val 1).val - (s 1).val, by have := (Finset.mem_filter.mp x.property).2 1; omega⟩))
      (fun a b heq => by
        rcases Prod.mk.inj heq with ⟨h0, h1⟩
        apply Subtype.ext; funext i
        fin_cases i
        · have ha := (Finset.mem_filter.mp a.property).2 0
          have hb := (Finset.mem_filter.mp b.property).2 0
          have hv : (a.val 0).val - (s 0).val = (b.val 0).val - (s 0).val := congrArg Fin.val h0
          exact Fin.ext (by change (a.val 0).val = (b.val 0).val; omega)
        · have ha := (Finset.mem_filter.mp a.property).2 1
          have hb := (Finset.mem_filter.mp b.property).2 1
          have hv : (a.val 1).val - (s 1).val = (b.val 1).val - (s 1).val := congrArg Fin.val h1
          exact Fin.ext (by change (a.val 1).val = (b.val 1).val; omega))
  calc (Finset.univ.filter (fun x : Fin 2 → Fin (2 * D) =>
        (∀ i j : Fin 2, i ≤ j → (x i).val ≤ (x j).val) ∧
        (∀ i : Fin 2, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))).card
      ≤ (box.erase bad).card := Finset.card_le_card hsub
    _ = box.card - 1 := Finset.card_erase_of_mem hbad_mem
    _ ≤ (D + 1) * (D + 1) - 1 := Nat.sub_le_sub_right hbox_card 1
    _ = D * (D + 2) := by
        have : (D + 1) * (D + 1) = D * (D + 2) + 1 := by ring
        omega

/-- Exact closed form for `chainTupleCount D 3` with boundary shifts `(0, s₁, D - 1)`. -/
theorem chainTupleCount_three_boundary (D s₁ : ℕ) (hD : 1 ≤ D) (hs₁ : s₁ < D) :
    2 * chainTupleCount D 3 (fun i =>
      if i.val = 0 then ⟨0, hD⟩
      else if i.val = 2 then ⟨D - 1, by omega⟩
      else ⟨s₁, hs₁⟩) =
    (D + 1) * (D ^ 2 + 3 * D + 2 * s₁ * (D - 1 - s₁)) := by
  let s : Fin 3 → Fin D := fun i =>
    if i.val = 0 then ⟨0, hD⟩
    else if i.val = 2 then ⟨D - 1, by omega⟩
    else ⟨s₁, hs₁⟩
  -- Decompose chainTupleCount D 3 s by the middle value x₁ ∈ Icc s₁ (s₁ + D).
  have hsum_x1 : chainTupleCount D 3 s =
      ∑ x₁ ∈ Finset.Icc s₁ (s₁ + D),
        min (D + 1) (x₁ + 1) * min (D + 1) (2 * D - x₁) := by
    unfold chainTupleCount
    let S3 := Finset.univ.filter (fun x : Fin 3 → Fin (2 * D) =>
      (∀ i j : Fin 3, i ≤ j → (x i).val ≤ (x j).val) ∧
      (∀ i : Fin 3, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))
    have hfib : S3.card = ∑ x₁ ∈ Finset.Icc s₁ (s₁ + D),
        (S3.filter (fun x => (x 1).val = x₁)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · intro hx
          have hb1 := (Finset.mem_filter.mp hx).2.2 1
          exact ⟨(x 1).val, by simpa [s] using hb1, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
    rcases Finset.mem_Icc.mp hx₁ with ⟨hx1_lo, hx1_hi⟩
    have hx1_lt : x₁ < 2 * D := by omega
    let A := Finset.Icc 0 (min D x₁)
    let B := Finset.Icc (max (D - 1) x₁) (2 * D - 1)
    have hA : A.card = min (D + 1) (x₁ + 1) := by rw [Nat.card_Icc]; omega
    have hB : B.card = min (D + 1) (2 * D - x₁) := by rw [Nat.card_Icc]; omega
    rw [← hA, ← hB, ← Finset.card_product]
    refine Finset.card_bij
      (fun x _ => ((x 0).val, (x 2).val))
      (fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxS, hx1_eq⟩
        rcases (Finset.mem_filter.mp hxS).2 with ⟨hm, hb⟩
        have hb0 := hb 0
        have hb2 := hb 2
        have h01 := hm 0 1 (by decide)
        have h12 := hm 1 2 (by decide)
        simp only [s, Fin.val_zero, ↓reduceIte, Fin.val_two, OfNat.ofNat_ne_zero] at hb0 hb2
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega)
      (fun x hx y hy heq => by
        rcases Prod.mk.inj heq with ⟨h0, h2⟩
        have h1 : (x 1).val = (y 1).val :=
          (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
        funext i
        fin_cases i
        · exact Fin.ext h0
        · exact Fin.ext h1
        · exact Fin.ext h2)
      (fun p hp => by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        let x : Fin 3 → Fin (2 * D) := fun i =>
          if i.val = 0 then ⟨p.1, by omega⟩
          else if i.val = 1 then ⟨x₁, hx1_lt⟩
          else ⟨p.2, by omega⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> omega
        · intro i
          fin_cases i <;> simp [x, s] <;> omega)
  rw [hsum_x1]
  -- Split Icc s₁ (s₁ + D) into Icc s₁ (D - 1) and Icc D (s₁ + D).
  have hdisj : Disjoint (Finset.Icc s₁ (D - 1)) (Finset.Icc D (s₁ + D)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc s₁ (D - 1) ∪ Finset.Icc D (s₁ + D) = Finset.Icc s₁ (s₁ + D) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj]
  have h1 : ∑ x₁ ∈ Finset.Icc s₁ (D - 1), min (D + 1) (x₁ + 1) * min (D + 1) (2 * D - x₁) =
      (D + 1) * ∑ x₁ ∈ Finset.Icc s₁ (D - 1), (x₁ + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
    rcases Finset.mem_Icc.mp hx₁ with ⟨_, hhi⟩
    have hm1 : min (D + 1) (x₁ + 1) = x₁ + 1 := min_eq_right (by omega)
    have hm2 : min (D + 1) (2 * D - x₁) = D + 1 := min_eq_left (by omega)
    rw [hm1, hm2, mul_comm]
  have h2 : ∑ x₁ ∈ Finset.Icc D (s₁ + D), min (D + 1) (x₁ + 1) * min (D + 1) (2 * D - x₁) =
      (D + 1) * ∑ x₁ ∈ Finset.Icc D (s₁ + D), (2 * D - x₁) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
    rcases Finset.mem_Icc.mp hx₁ with ⟨hlo, hhi⟩
    have hm1 : min (D + 1) (x₁ + 1) = D + 1 := min_eq_left (by omega)
    have hm2 : min (D + 1) (2 * D - x₁) = 2 * D - x₁ := min_eq_right (by omega)
    rw [hm1, hm2]
  -- Evaluate the two arithmetic progressions by induction on n.
  have harith1 : 2 * ∑ x₁ ∈ Finset.Icc s₁ (D - 1), (x₁ + 1) = D * (D + 1) - s₁ * (s₁ + 1) := by
    have hgen : ∀ a b : ℕ, a ≤ b → 2 * ∑ k ∈ Finset.Icc a b, (k + 1) = (b + 1) * (b + 2) - a * (a + 1) := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp
      | succ b ih =>
        by_cases hle : a ≤ b
        · have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
          rw [hins, Finset.sum_insert hnot, Nat.mul_add, ih hle]
          have : a * (a + 1) ≤ (b + 1) * (b + 2) := by nlinarith
          have hpoly : 2 * (b + 1 + 1) + (b + 1) * (b + 2) = (b + 1 + 1) * (b + 1 + 2) := by ring
          omega
        · have ha : a = b + 1 := by omega
          subst ha; simp; ring_nf; omega
    have := hgen s₁ (D - 1) (by omega)
    have hD1 : D - 1 + 1 = D := by omega
    have hD2 : D - 1 + 2 = D + 1 := by omega
    rw [hD1, hD2] at this
    exact this
  have harith2 : 2 * ∑ x₁ ∈ Finset.Icc D (s₁ + D), (2 * D - x₁) =
      D * (D + 1) - (D - 1 - s₁) * (D - s₁) := by
    have hbij : ∑ x₁ ∈ Finset.Icc D (s₁ + D), (2 * D - x₁) =
        ∑ k ∈ Finset.Icc (D - 1 - s₁) (D - 1), (k + 1) := by
      refine Finset.sum_bij (fun x₁ _ => 2 * D - 1 - x₁)
        (fun x₁ hx₁ => by rw [Finset.mem_Icc] at hx₁ ⊢; omega)
        (fun a ha b hb heq => by rw [Finset.mem_Icc] at ha hb; omega)
        (fun k hk => by
          rw [Finset.mem_Icc] at hk
          exact ⟨2 * D - 1 - k, Finset.mem_Icc.mpr (by omega), by omega⟩)
        (fun x₁ hx₁ => by rw [Finset.mem_Icc] at hx₁; omega)
    rw [hbij]
    have hgen : ∀ a b : ℕ, a ≤ b → 2 * ∑ k ∈ Finset.Icc a b, (k + 1) = (b + 1) * (b + 2) - a * (a + 1) := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; simp
      | succ b ih =>
        by_cases hle : a ≤ b
        · have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
          rw [hins, Finset.sum_insert hnot, Nat.mul_add, ih hle]
          have : a * (a + 1) ≤ (b + 1) * (b + 2) := by nlinarith
          have hpoly : 2 * (b + 1 + 1) + (b + 1) * (b + 2) = (b + 1 + 1) * (b + 1 + 2) := by ring
          omega
        · have ha : a = b + 1 := by omega
          subst ha; simp; ring_nf; omega
    have := hgen (D - 1 - s₁) (D - 1) (by omega)
    have hD1 : D - 1 + 1 = D := by omega
    have hD2 : D - 1 + 2 = D + 1 := by omega
    have hsD : D - 1 - s₁ + 1 = D - s₁ := by omega
    rw [hD1, hD2, hsD] at this
    exact this
  rw [h1, h2]
  have hcombine :
      2 * ((D + 1) * ∑ x₁ ∈ Finset.Icc s₁ (D - 1), (x₁ + 1) +
           (D + 1) * ∑ x₁ ∈ Finset.Icc D (s₁ + D), (2 * D - x₁)) =
      (D + 1) * (2 * ∑ x₁ ∈ Finset.Icc s₁ (D - 1), (x₁ + 1) +
                 2 * ∑ x₁ ∈ Finset.Icc D (s₁ + D), (2 * D - x₁)) := by ring
  rw [hcombine, harith1, harith2]
  congr 1
  have hle1 : s₁ * (s₁ + 1) ≤ D * (D + 1) := by nlinarith
  have hle2 : (D - 1 - s₁) * (D - s₁) ≤ D * (D + 1) := by
    have : D - 1 - s₁ ≤ D := by omega
    have : D - s₁ ≤ D + 1 := by omega
    nlinarith
  have hsub1 : D - 1 - s₁ + s₁ = D - 1 := by omega
  have hsub2 : D - s₁ + s₁ = D := by omega
  zify [hle1, hle2, show s₁ ≤ D - 1 by omega, show s₁ ≤ D by omega, hD]
  ring

/-- **Exact Closed Form for $M_{\mathrm{ch}}(D, 3)$**:
$M_{\mathrm{ch}}(D, 3) = \frac{D + 1}{2}\bigl(D^2 + 3D + 2 \lfloor\frac{D - 1}{2}\rfloor \lfloor\frac{D}{2}\rfloor\bigr)$. -/
theorem chainGapBound_three (D : ℕ) (hD : 1 ≤ D) :
    chainGapBound D 3 =
      (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2)) / 2 := by
  have hmax_s1 : ∀ s₁ : ℕ, s₁ < D → s₁ * (D - 1 - s₁) ≤ ((D - 1) / 2) * (D / 2) := by
    intro s₁ hs₁
    set p := (D - 1) / 2
    set q := D / 2
    have hpq : p + q = D - 1 := by omega
    have hp_le_q : p ≤ q := by omega
    have hq_le : q ≤ p + 1 := by omega
    by_cases hle : s₁ ≤ p
    · have h1 : D - 1 - s₁ = q + (p - s₁) := by omega
      have h2 : s₁ + (p - s₁) = p := by omega
      have h3 : s₁ * (p - s₁) ≤ q * (p - s₁) := Nat.mul_le_mul_right _ (by omega)
      calc s₁ * (D - 1 - s₁) = s₁ * (q + (p - s₁)) := by rw [h1]
        _ = s₁ * q + s₁ * (p - s₁) := Nat.mul_add _ _ _
        _ ≤ s₁ * q + q * (p - s₁) := Nat.add_le_add_left h3 _
        _ = (s₁ + (p - s₁)) * q := by ring
        _ = p * q := by rw [h2]
    · have hsq : q ≤ s₁ := by omega
      have h1 : s₁ = q + (s₁ - q) := by omega
      have h2 : (D - 1 - s₁) + (s₁ - q) = p := by omega
      have h3 : (s₁ - q) * (D - 1 - s₁) ≤ (s₁ - q) * q := Nat.mul_le_mul_left _ (by omega)
      calc s₁ * (D - 1 - s₁) = (q + (s₁ - q)) * (D - 1 - s₁) := by rw [← h1]
        _ = q * (D - 1 - s₁) + (s₁ - q) * (D - 1 - s₁) := Nat.add_mul _ _ _
        _ ≤ q * (D - 1 - s₁) + (s₁ - q) * q := Nat.add_le_add_left h3 _
        _ = ((D - 1 - s₁) + (s₁ - q)) * q := by ring
        _ = p * q := by rw [h2]
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    have hs_mono := (Finset.mem_filter.mp hs).2
    have hshift := chainTupleCount_le_shift_zero_top hD (by decide : 2 ≤ 3) s hs_mono
    have hfun : (fun i : Fin 3 =>
        if i.val = 0 then ⟨0, hD⟩
        else if i.val = 3 - 1 then ⟨D - 1, by omega⟩
        else s i) =
      (fun i : Fin 3 =>
        if i.val = 0 then ⟨0, hD⟩
        else if i.val = 2 then ⟨D - 1, by omega⟩
        else ⟨(s 1).val, (s 1).isLt⟩) := by
      funext i; fin_cases i <;> rfl
    rw [hfun] at hshift
    have h2 := chainTupleCount_three_boundary D (s 1).val hD (s 1).isLt
    have hm := hmax_s1 (s 1).val (s 1).isLt
    have h2le : 2 * chainTupleCount D 3 s ≤
        (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2)) := by
      calc 2 * chainTupleCount D 3 s
          ≤ 2 * chainTupleCount D 3 _ := Nat.mul_le_mul_left 2 hshift
        _ = (D + 1) * (D ^ 2 + 3 * D + 2 * (s 1).val * (D - 1 - (s 1).val)) := h2
        _ ≤ (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2)) := by
            apply Nat.mul_le_mul_left
            rw [mul_assoc 2, mul_assoc 2]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hm) _
    omega
  · let sStar : Fin 3 → Fin D := fun i =>
      if i.val = 0 then ⟨0, hD⟩
      else if i.val = 2 then ⟨D - 1, by omega⟩
      else ⟨(D - 1) / 2, by omega⟩
    have hsStar_mono : ∀ i j : Fin 3, i ≤ j → (sStar i).val ≤ (sStar j).val := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [sStar] at hij ⊢ <;> omega
    have hle : chainTupleCount D 3 sStar ≤ chainGapBound D 3 :=
      Finset.le_sup (f := chainTupleCount D 3)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ sStar, hsStar_mono⟩)
    have h2 : 2 * chainTupleCount D 3 sStar =
        (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D - 1 - (D - 1) / 2)) :=
      chainTupleCount_three_boundary D ((D - 1) / 2) hD (by omega)
    have hsub : D - 1 - (D - 1) / 2 = D / 2 := by omega
    rw [hsub] at h2
    have hval : chainTupleCount D 3 sStar =
        (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2)) / 2 := by omega
    exact hval ▸ hle

/-- Strict inequality $M_{\mathrm{ch}}(D, 3) < D(D + 2)(D + 1)$ for all $D \ge 3$. -/
theorem chainGapBound_three_lt (D : ℕ) (hD : 3 ≤ D) :
    chainGapBound D 3 < D * (D + 2) * (D + 1) := by
  rw [chainGapBound_three D (by omega)]
  have h4 : 2 * (2 * ((D - 1) / 2) * (D / 2)) ≤ (D - 1) * D := by
    calc 2 * (2 * ((D - 1) / 2) * (D / 2))
        = (2 * ((D - 1) / 2)) * (2 * (D / 2)) := by ring
      _ ≤ (D - 1) * D := Nat.mul_le_mul (by omega) (by omega)
  have hnum : (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2)) <
      2 * (D * (D + 2) * (D + 1)) := by
    have h1 : D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2) < 2 * (D * (D + 2)) := by
      have h2a : (D - 1) * D ≤ D * D := Nat.mul_le_mul_right D (Nat.sub_le D 1)
      have h2b : 2 * (2 * ((D - 1) / 2) * (D / 2)) ≤ D * D := le_trans h4 h2a
      have h2c : D ^ 2 = D * D := sq D
      have h2d : 2 * (D * (D + 2)) = 2 * (D * D) + 4 * D := by ring
      omega
    have h2 : (D + 1) * (D ^ 2 + 3 * D + 2 * ((D - 1) / 2) * (D / 2)) <
        (D + 1) * (2 * (D * (D + 2))) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h3 : (D + 1) * (2 * (D * (D + 2))) = 2 * (D * (D + 2) * (D + 1)) := by ring
    exact h3 ▸ h2
  omega

/-- Fast closed double-sum evaluator for $h = 4$ with boundary shifts `(0, s₁, s₂, D - 1)`. -/
def chain4Count (D s₁ s₂ : ℕ) : ℕ :=
  ∑ x₁ ∈ Finset.Icc s₁ (s₁ + D),
    min (D + 1) (x₁ + 1) *
      ∑ x₂ ∈ Finset.Icc (max s₂ x₁) (s₂ + D), min (D + 1) (2 * D - x₂)

theorem chainTupleCount_four_boundary (D s₁ s₂ : ℕ) (hD : 1 ≤ D)
    (hs₁ : s₁ < D) (hs₂ : s₂ < D) (h12 : s₁ ≤ s₂) :
    chainTupleCount D 4 (fun i =>
      if i.val = 0 then ⟨0, hD⟩
      else if i.val = 3 then ⟨D - 1, by omega⟩
      else if i.val = 1 then ⟨s₁, hs₁⟩
      else ⟨s₂, hs₂⟩) = chain4Count D s₁ s₂ := by
  let s : Fin 4 → Fin D := fun i =>
    if i.val = 0 then ⟨0, hD⟩
    else if i.val = 3 then ⟨D - 1, by omega⟩
    else if i.val = 1 then ⟨s₁, hs₁⟩
    else ⟨s₂, hs₂⟩
  unfold chainTupleCount chain4Count
  let S4 := Finset.univ.filter (fun x : Fin 4 → Fin (2 * D) =>
    (∀ i j : Fin 4, i ≤ j → (x i).val ≤ (x j).val) ∧
    (∀ i : Fin 4, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))
  have hfib1 : S4.card = ∑ x₁ ∈ Finset.Icc s₁ (s₁ + D),
      (S4.filter (fun x => (x 1).val = x₁)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hx
        have hb1 := (Finset.mem_filter.mp hx).2.2 1
        exact ⟨(x 1).val, by simpa [s] using hb1, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib1]
  refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
  rcases Finset.mem_Icc.mp hx₁ with ⟨hx1_lo, hx1_hi⟩
  have hfib2 : (S4.filter (fun x => (x 1).val = x₁)).card =
      ∑ x₂ ∈ Finset.Icc (max s₂ x₁) (s₂ + D),
        ((S4.filter (fun x => (x 1).val = x₁)).filter (fun x => (x 2).val = x₂)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hx1_eq⟩
        have hb2 := (Finset.mem_filter.mp hxS).2.2 2
        have h12_x := (Finset.mem_filter.mp hxS).2.1 1 2 (by decide)
        refine ⟨(x 2).val, ?_, ⟨hxS, hx1_eq⟩, rfl⟩
        have hb2' : s₂ ≤ (x 2).val ∧ (x 2).val ≤ s₂ + D := by
          simpa [s] using hb2
        omega
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfib2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
  rcases Finset.mem_Icc.mp hx₂ with ⟨hx2_lo, hx2_hi⟩
  let A := Finset.Icc 0 (min D x₁)
  let B := Finset.Icc (max (D - 1) x₂) (2 * D - 1)
  have hA : A.card = min (D + 1) (x₁ + 1) := by rw [Nat.card_Icc]; omega
  have hB : B.card = min (D + 1) (2 * D - x₂) := by rw [Nat.card_Icc]; omega
  rw [← hA, ← hB, ← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => ((x 0).val, (x 3).val))
    (fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hx1, hx2_eq⟩
      rcases Finset.mem_filter.mp hx1 with ⟨hxS, hx1_eq⟩
      rcases (Finset.mem_filter.mp hxS).2 with ⟨hm, hb⟩
      have hb0 := hb 0; have hb3 := hb 3
      have h01 := hm 0 1 (by decide); have h23 := hm 2 3 (by decide)
      simp only [s, Fin.val_zero, ↓reduceIte] at hb0
      have hb3' : D - 1 ≤ (x 3).val ∧ (x 3).val ≤ D - 1 + D := by
        simpa [s] using hb3
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega)
    (fun x hx y hy heq => by
      rcases Prod.mk.inj heq with ⟨h0, h3⟩
      have h2 : (x 2).val = (y 2).val :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      have h1 : (x 1).val = (y 1).val :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.symm
      funext i
      fin_cases i
      · exact Fin.ext h0
      · exact Fin.ext h1
      · exact Fin.ext h2
      · exact Fin.ext h3)
    (fun p hp => by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      let x : Fin 4 → Fin (2 * D) := fun i =>
        if i.val = 0 then ⟨p.1, by omega⟩
        else if i.val = 1 then ⟨x₁, by omega⟩
        else if i.val = 2 then ⟨x₂, by omega⟩
        else ⟨p.2, by omega⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩, rfl⟩, rfl⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> omega
      · intro i
        fin_cases i <;> simp [x, s] <;> omega)

/-- Upper bound `chainGapBound D 4 ≤ B` from checking `chain4Count D s₁ s₂ ≤ B` over `0 ≤ s₁ ≤ s₂ < D`. -/
theorem chainGapBound_four_le_of_check {D B : ℕ} (hD : 1 ≤ D)
    (hchk : ∀ s₁ : Fin D, ∀ s₂ : Fin D, s₁.val ≤ s₂.val → chain4Count D s₁.val s₂.val ≤ B) :
    chainGapBound D 4 ≤ B := by
  refine Finset.sup_le fun s hs => ?_
  have hs_mono := (Finset.mem_filter.mp hs).2
  have hshift := chainTupleCount_le_shift_zero_top hD (by decide : 2 ≤ 4) s hs_mono
  have hfun : (fun i : Fin 4 =>
      if i.val = 0 then ⟨0, hD⟩
      else if i.val = 4 - 1 then ⟨D - 1, by omega⟩
      else s i) =
    (fun i : Fin 4 =>
      if i.val = 0 then ⟨0, hD⟩
      else if i.val = 3 then ⟨D - 1, by omega⟩
      else if i.val = 1 then ⟨(s 1).val, (s 1).isLt⟩
      else ⟨(s 2).val, (s 2).isLt⟩) := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hshift
  have h12 : (s 1).val ≤ (s 2).val := hs_mono 1 2 (by decide)
  rw [chainTupleCount_four_boundary D (s 1).val (s 2).val hD (s 1).isLt (s 2).isLt h12] at hshift
  exact le_trans hshift (hchk (s 1) (s 2) h12)

/-- Lower bound `chain4Count D s₁ s₂ ≤ chainGapBound D 4` for any witness `s₁ ≤ s₂ < D`. -/
theorem chain4Count_le_chainGapBound_four {D s₁ s₂ : ℕ} (hD : 1 ≤ D)
    (hs₁ : s₁ < D) (hs₂ : s₂ < D) (h12 : s₁ ≤ s₂) :
    chain4Count D s₁ s₂ ≤ chainGapBound D 4 := by
  let s : Fin 4 → Fin D := fun i =>
    if i.val = 0 then ⟨0, hD⟩
    else if i.val = 3 then ⟨D - 1, by omega⟩
    else if i.val = 1 then ⟨s₁, hs₁⟩
    else ⟨s₂, hs₂⟩
  have hs_mono : ∀ i j : Fin 4, i ≤ j → (s i).val ≤ (s j).val := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢ <;> omega
  have hle : chainTupleCount D 4 s ≤ chainGapBound D 4 :=
    Finset.le_sup (f := chainTupleCount D 4)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_mono⟩)
  rwa [chainTupleCount_four_boundary D s₁ s₂ hD hs₁ hs₂ h12] at hle


end ChainGapBoundsAndSDagger

end PosetBalance
