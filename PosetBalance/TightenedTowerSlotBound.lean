/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.TightenedTowerChainGap

import Mathlib.Tactic

/-!
# Tightened Slot Bound: Finite-Poset Turán–Karamata–Chain Fiber Theorem

Proves the $D = 3$ $A_2 \oplus \mathbf{1}$ fiber bound `extCount_le_42_of_A2_ordSum_one`,
the two-chain pivot fiber bound, and the full finite-poset theorem `turan_karamata_chain_slot_bound`
for all $D \ge 3$.
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section TightenedSlotBoundSection

/-- Exact `D = 3, m = 1` fiber bound over the 5 valid shift triples `(s_a, s_b, s_z)`:
maximum fiber cardinality for $A_2 \oplus \mathbf{1}$ is $42$ (pure combinatorial count, zero `Finset.univ` reduction). -/
private theorem d3_m1_shift_card_le_42 :
    ∀ sa sb sz : Fin 3,
      1 ≤ sa.val → 1 ≤ sb.val → sa.val ≤ sz.val → sb.val ≤ sz.val →
      ((Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6 × Bool)).filter (fun p =>
        sa.val ≤ p.1.val ∧ p.1.val ≤ sa.val + 2 ∧
        sb.val ≤ p.2.1.val ∧ p.2.1.val ≤ sb.val + 2 ∧
        sz.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ sz.val + 3 ∧
        p.1.val ≤ p.2.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧
        (p.1.val < p.2.1.val → p.2.2.2 = true) ∧
        (p.2.1.val < p.1.val → p.2.2.2 = false))).card ≤ 42 := by
  intro sa sb sz hsa hsb hsz_a hsz_b
  let S := (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6 × Bool)).filter (fun p =>
    sa.val ≤ p.1.val ∧ p.1.val ≤ sa.val + 2 ∧
    sb.val ≤ p.2.1.val ∧ p.2.1.val ≤ sb.val + 2 ∧
    sz.val ≤ p.2.2.1.val ∧ p.2.2.1.val ≤ sz.val + 3 ∧
    p.1.val ≤ p.2.2.1.val ∧ p.2.1.val ≤ p.2.2.1.val ∧
    (p.1.val < p.2.1.val → p.2.2.2 = true) ∧
    (p.2.1.val < p.1.val → p.2.2.2 = false))
  have hpart : S.card = ∑ pz ∈ Finset.range 6, (S.filter (fun p => p.2.2.1.val = pz)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun hp => ⟨p.2.2.1.val, p.2.2.1.isLt, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib : ∀ pz ∈ Finset.range 6,
      (S.filter (fun p => p.2.2.1.val = pz)).card ≤
        if sz.val ≤ pz ∧ pz ≤ sz.val + 3 then
          (min (sa.val + 2) pz + 1 - sa.val) * (min (sb.val + 2) pz + 1 - sb.val) +
            (min (sa.val + 2) pz + 1 - sa.val)
        else 0 := by
    intro pz _
    split_ifs with hge
    · let F := S.filter (fun p => p.2.2.1.val = pz)
      let A := Finset.Icc sa.val (min (sa.val + 2) pz)
      let B := Finset.Icc sb.val (min (sb.val + 2) pz)
      have hsplit : F.card =
          (F.filter (fun p => p.1 = p.2.1 ∧ p.2.2.2 = true)).card +
          (F.filter (fun p => ¬ (p.1 = p.2.1 ∧ p.2.2.2 = true))).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : p.1 = p.2.1 ∧ p.2.2.2 = true <;> simp [h]
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hdiag : (F.filter (fun p => p.1 = p.2.1 ∧ p.2.2.2 = true)).card ≤ A.card := by
        refine Finset.card_le_card_of_injOn (fun p => p.1.val) ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpF, _⟩
          rcases Finset.mem_filter.mp hpF with ⟨hpS, hpz⟩
          rcases (Finset.mem_filter.mp hpS).2 with ⟨ha1, ha2, _, _, _, _, haz, _, _, _⟩
          dsimp only [A]; rw [Finset.mem_coe, Finset.mem_Icc]
          exact ⟨ha1, le_min ha2 (hpz ▸ haz)⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨hpF1, heq1, hb1⟩
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨hpF2, heq2, hb2⟩
          have hz1 := (Finset.mem_filter.mp hpF1).2
          have hz2 := (Finset.mem_filter.mp hpF2).2
          have h1 : p₁.1 = p₂.1 := Fin.ext heq
          have h2 : p₁.2.1 = p₂.2.1 := heq1.symm.trans (h1.trans heq2)
          have h3 : p₁.2.2.1 = p₂.2.2.1 := Fin.ext (hz1.trans hz2.symm)
          have h4 : p₁.2.2.2 = p₂.2.2.2 := hb1.trans hb2.symm
          exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
      have hmain : (F.filter (fun p => ¬ (p.1 = p.2.1 ∧ p.2.2.2 = true))).card ≤ (A ×ˢ B).card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.1.val)) ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp) with ⟨hpF, _⟩
          rcases Finset.mem_filter.mp hpF with ⟨hpS, hpz⟩
          rcases (Finset.mem_filter.mp hpS).2 with ⟨ha1, ha2, hb1, hb2, _, _, haz, hbz, _, _⟩
          dsimp only [A, B]; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨⟨ha1, le_min ha2 (hpz ▸ haz)⟩, ⟨hb1, le_min hb2 (hpz ▸ hbz)⟩⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₁) with ⟨hpF1, hnot1⟩
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hp₂) with ⟨hpF2, hnot2⟩
          rcases Finset.mem_filter.mp hpF1 with ⟨hpS1, hz1⟩
          rcases Finset.mem_filter.mp hpF2 with ⟨hpS2, hz2⟩
          rcases (Finset.mem_filter.mp hpS1).2 with ⟨_, _, _, _, _, _, _, _, hlt1, hgt1⟩
          rcases (Finset.mem_filter.mp hpS2).2 with ⟨_, _, _, _, _, _, _, _, hlt2, hgt2⟩
          have h1 : p₁.1 = p₂.1 := Fin.ext (congrArg Prod.fst heq)
          have h2 : p₁.2.1 = p₂.2.1 := Fin.ext (congrArg Prod.snd heq)
          have h3 : p₁.2.2.1 = p₂.2.2.1 := Fin.ext (hz1.trans hz2.symm)
          have h4 : p₁.2.2.2 = p₂.2.2.2 := by
            rcases lt_trichotomy p₁.1.val p₁.2.1.val with hlt | hpeq | hgt
            · have hb1 := hlt1 hlt
              have hb2 := hlt2 (by rw [← congrArg Fin.val h1, ← congrArg Fin.val h2]; exact hlt)
              exact hb1.trans hb2.symm
            · have he1 : p₁.1 = p₁.2.1 := Fin.ext hpeq
              have he2 : p₂.1 = p₂.2.1 := h1.symm.trans (he1.trans h2)
              have hb1 : p₁.2.2.2 = false := by
                cases h : p₁.2.2.2 with
                | false => rfl
                | true => exact False.elim (hnot1 ⟨he1, h⟩)
              have hb2 : p₂.2.2.2 = false := by
                cases h : p₂.2.2.2 with
                | false => rfl
                | true => exact False.elim (hnot2 ⟨he2, h⟩)
              exact hb1.trans hb2.symm
            · have hb1 := hgt1 hgt
              have hb2 := hgt2 (by rw [← congrArg Fin.val h1, ← congrArg Fin.val h2]; exact hgt)
              exact hb1.trans hb2.symm
          exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
      dsimp only [A, B] at hmain hdiag
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hmain
      rw [Nat.card_Icc] at hdiag
      rw [add_comm] at hsplit
      exact le_trans hsplit.le (Nat.add_le_add hmain hdiag)
    · have hempty : S.filter (fun p => p.2.2.1.val = pz) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hpS hpz
        rcases (Finset.mem_filter.mp hpS).2 with ⟨_, _, _, _, hsz_lo, hsz_hi, _, _, _, _⟩
        omega
      rw [hempty, Finset.card_empty]
  have hsum_le : S.card ≤ ∑ pz ∈ Finset.range 6,
      (if sz.val ≤ pz ∧ pz ≤ sz.val + 3 then
        (min (sa.val + 2) pz + 1 - sa.val) * (min (sb.val + 2) pz + 1 - sb.val) +
          (min (sa.val + 2) pz + 1 - sa.val)
      else 0) := by
    rw [hpart]
    exact Finset.sum_le_sum hfib
  have hval_le : ∑ pz ∈ Finset.range 6,
      (if sz.val ≤ pz ∧ pz ≤ sz.val + 3 then
        (min (sa.val + 2) pz + 1 - sa.val) * (min (sb.val + 2) pz + 1 - sb.val) +
          (min (sa.val + 2) pz + 1 - sa.val)
      else 0) ≤ 42 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
    have ha_cases : sa.val = 1 ∨ sa.val = 2 := by have := sa.isLt; omega
    have hb_cases : sb.val = 1 ∨ sb.val = 2 := by have := sb.isLt; omega
    have hz_cases : sz.val = 1 ∨ sz.val = 2 := by have := sz.isLt; omega
    rcases ha_cases with ha | ha <;> rcases hb_cases with hb | hb <;> rcases hz_cases with hz | hz <;>
      simp only [ha, hb, hz] at hsz_a hsz_b ⊢ <;> first | omega | decide
  exact le_trans hsum_le hval_le

/-- Split the rank count `{v | σ v < σ w}` across `V \ T` and `T`. -/
private theorem card_filter_lt_split {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (T : Finset V) (σ : LinearExtension P) (w : V) :
    (Finset.univ.filter (fun v : V => σ.val v < σ.val w)).card =
      (Finset.univ.filter (fun u : {v : V // v ∉ T} => σ.val u.val < σ.val w)).card +
      (T.filter (fun v : V => σ.val v < σ.val w)).card := by
  let A := Finset.univ.filter (fun v : V => v ∉ T ∧ σ.val v < σ.val w)
  let B := Finset.univ.filter (fun v : V => v ∈ T ∧ σ.val v < σ.val w)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hunionAB : A ∪ B = Finset.univ.filter (fun v : V => σ.val v < σ.val w) := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ T <;> simp [hv]
  rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB]
  congr 1
  · refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩)
      (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u hu => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
        (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  · congr 1; ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Injectivity helper for `extCount_le_42_of_A2_ordSum_one`:
restriction to `V \ T`, the three gaps of `T = {a, b, z}` with `a < z`, `b < z`,
and the relative order of `(a, b)` uniquely determine `σ ∈ LinearExtension P`. -/
private theorem linearExtension_eq_of_A2_ordSum_one_gaps {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (T : Finset V) (a b z : V) (hT : T = {a, b, z})
    (haz : P.lt a z) (hbz : P.lt b z)
    (σ₁ σ₂ : LinearExtension P)
    (hres : restrictLinearExtSub P (fun v => v ∉ T) σ₁ =
      restrictLinearExtSub P (fun v => v ∉ T) σ₂)
    (h1 : subGap (p := fun v => v ∉ T) σ₁ a = subGap (p := fun v => v ∉ T) σ₂ a)
    (h2 : subGap (p := fun v => v ∉ T) σ₁ b = subGap (p := fun v => v ∉ T) σ₂ b)
    (h3 : subGap (p := fun v => v ∉ T) σ₁ z = subGap (p := fun v => v ∉ T) σ₂ z)
    (hord_ab : σ₁.val a < σ₁.val b ↔ σ₂.val a < σ₂.val b)
    (hord_ba : σ₁.val b < σ₁.val a ↔ σ₂.val b < σ₂.val a) :
    σ₁ = σ₂ := by
  apply Subtype.ext
  apply Equiv.ext
  intro w
  apply Fin.ext
  rw [← card_before_eq_val σ₁.val w, ← card_before_eq_val σ₂.val w,
    card_filter_lt_split P T σ₁ w, card_filter_lt_split P T σ₂ w]
  by_cases hpw : w ∉ T
  · let wu : {v : V // v ∉ T} := ⟨w, hpw⟩
    have hleft :
        (Finset.univ.filter (fun u : {v : V // v ∉ T} => σ₁.val u.val < σ₁.val wu.val)).card =
        (Finset.univ.filter (fun u : {v : V // v ∉ T} => σ₂.val u.val < σ₂.val wu.val)).card := by
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        ← restrictLinearExtSub_lt_iff P (fun v => v ∉ T) σ₁ u wu,
        ← restrictLinearExtSub_lt_iff P (fun v => v ∉ T) σ₂ u wu, hres]
    have hright :
        (T.filter (fun v : V => σ₁.val v < σ₁.val wu.val)).card =
        (T.filter (fun v : V => σ₂.val v < σ₂.val wu.val)).card := by
      congr 1; ext v
      simp only [Finset.mem_filter]
      refine and_congr_right fun hvT => ?_
      have hnp : ¬ (v ∉ T) := fun h => h hvT
      rw [← subGap_le_iff (p := fun v => v ∉ T) σ₁ hnp wu,
        ← subGap_le_iff (p := fun v => v ∉ T) σ₂ hnp wu, hres]
      rw [hT] at hvT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with hv | hv | hv
      · rw [hv, h1]
      · rw [hv, h2]
      · rw [hv, h3]
    exact congrArg₂ (· + ·) hleft hright
  · have hwT : w ∈ T := not_not.mp hpw
    rw [hT] at hwT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwT
    have hright_eq : ∀ u ∈ T, (σ₁.val u < σ₁.val w ↔ σ₂.val u < σ₂.val w) := by
      intro u huT
      rw [hT] at huT
      simp only [Finset.mem_insert, Finset.mem_singleton] at huT
      rcases hwT with hw | hw | hw <;> rcases huT with hu | hu | hu <;> rw [hw, hu]
      · simp
      · exact hord_ba
      · exact iff_of_false (not_lt_of_gt (σ₁.property a z haz)) (not_lt_of_gt (σ₂.property a z haz))
      · exact hord_ab
      · simp
      · exact iff_of_false (not_lt_of_gt (σ₁.property b z hbz)) (not_lt_of_gt (σ₂.property b z hbz))
      · exact iff_of_true (σ₁.property a z haz) (σ₂.property a z haz)
      · exact iff_of_true (σ₁.property b z hbz) (σ₂.property b z hbz)
      · simp
    have hright : (T.filter (fun v : V => σ₁.val v < σ₁.val w)).card =
        (T.filter (fun v : V => σ₂.val v < σ₂.val w)).card := by
      congr 1; ext v; simp only [Finset.mem_filter]
      exact and_congr_right (hright_eq v)
    have hleft :
        (Finset.univ.filter (fun u : {v : V // v ∉ T} => σ₁.val u.val < σ₁.val w)).card =
        (Finset.univ.filter (fun u : {v : V // v ∉ T} => σ₂.val u.val < σ₂.val w)).card := by
      rcases hwT with hw | hw | hw
      · rw [hw]; exact h1
      · rw [hw]; exact h2
      · rw [hw]; exact h3
    exact congrArg₂ (· + ·) hleft hright

/-- At $D = 3$ with $|T| = 3$, $T = \{a, b, z\}$, $a \parallel_P b$, $a <_P z$, $b <_P z$,
and pivot $u_\star \in U$ incomparable to $T$ and comparable to all of $U \setminus \{u_\star\}$,
$e(P) \le 42 \, e(P[U])$. -/
theorem extCount_le_42_of_A2_ordSum_one {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (hdeg : ∀ v : V, incompDeg P v ≤ 3)
    (T : Finset V) (a b z : V) (hT : T = {a, b, z})
    (hab : P.incomp a b) (haz : P.lt a z) (hbz : P.lt b z)
    (uStar : V) (huStar_not : uStar ∉ T)
    (huStar_inc : ∀ t ∈ T, P.incomp uStar t)
    (huStar_comp : ∀ u : V, u ∉ T → u ≠ uStar → ¬ P.incomp uStar u) :
    extCount P ≤ 42 * extCount (P.subposet (fun v => v ∉ T)) := by
  let p : V → Prop := fun v => v ∉ T
  let P₀ := P.subposet p
  have haT : a ∈ T := by rw [hT]; simp
  have hbT : b ∈ T := by rw [hT]; simp
  have hzT : z ∈ T := by rw [hT]; simp
  have haz_ne : a ≠ z := P.ne_of_lt haz
  have hbz_ne : b ≠ z := P.ne_of_lt hbz
  have hfiber : ∀ σ₀ : LinearExtension P₀,
      ((Finset.univ : Finset (LinearExtension P)).filter
        (fun σ => restrictLinearExtSub P p σ = σ₀)).card ≤ 42 := by
    intro σ₀
    let g₀ : ℕ := (σ₀.val ⟨uStar, huStar_not⟩).val
    let lo (v : V) : ℕ :=
      (Finset.univ.filter (fun u : {w : V // p w} => P.lt u.val v)).sup (fun u => (σ₀.val u).val + 1)
    let hiSet (v : V) : Finset ℕ :=
      (Finset.univ.filter (fun u : {w : V // p w} => P.lt v u.val)).image (fun u => (σ₀.val u).val)
    let hiVal (v : V) : ℕ :=
      if hne : (hiSet v).Nonempty then (hiSet v).min' hne else Fintype.card {w : V // p w}
    have hlo_le_g0 : ∀ v ∈ T, lo v ≤ g₀ := by
      intro v hv
      refine Finset.sup_le fun u hu => ?_
      have hlt_u : P.lt u.val v := (Finset.mem_filter.mp hu).2
      have hne_u : u.val ≠ uStar := fun h => (huStar_inc v hv).2.1 (h ▸ hlt_u)
      have hcomp := huStar_comp u.val u.property hne_u
      rcases P.lt_or_gt_or_incomp_of_ne hne_u with hlt | hgt | hinc
      · exact Nat.succ_le_of_lt (σ₀.property u ⟨uStar, huStar_not⟩ hlt)
      · exact False.elim ((huStar_inc v hv).2.1 (P.lt_trans hgt hlt_u))
      · exact False.elim (hcomp (P.incomp_symm hinc))
    have hg0_lt_hi : ∀ v ∈ T, g₀ + 1 ≤ hiVal v := by
      intro v hv
      dsimp [hiVal]
      split_ifs with hne
      · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet v) hne) with ⟨u, hu, heq⟩
        rw [← heq]
        have hlt_u : P.lt v u.val := (Finset.mem_filter.mp hu).2
        have hne_u : u.val ≠ uStar := fun h => (huStar_inc v hv).2.2 (h ▸ hlt_u)
        have hcomp := huStar_comp u.val u.property hne_u
        rcases P.lt_or_gt_or_incomp_of_ne hne_u with hlt | hgt | hinc
        · exact False.elim ((huStar_inc v hv).2.2 (P.lt_trans hlt_u hlt))
        · exact Nat.succ_le_of_lt (σ₀.property ⟨uStar, huStar_not⟩ u hgt)
        · exact False.elim (hcomp (P.incomp_symm hinc))
      · exact (σ₀.val ⟨uStar, huStar_not⟩).isLt
    -- Width bound: hiVal v - lo v ≤ |incompNbhd P v \ T|!
    have hwidth : ∀ v ∈ T, ∀ extra : V,
        (extra ∈ T ∧ P.incomp v extra → hiVal v ≤ lo v + 2) ∧ hiVal v ≤ lo v + 3 := by
      intro v hv extra
      have hle_card : hiVal v ≤ Fintype.card {w : V // p w} := by
        dsimp [hiVal]
        split_ifs with hne
        · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet v) hne) with ⟨u, _, heq⟩
          rw [← heq]; exact le_of_lt (σ₀.val u).isLt
        · exact le_refl _
      let midIdx : Finset ℕ := Finset.Ico (lo v) (hiVal v)
      have hmap_in : ∀ k ∈ midIdx, ∃ hk : k < Fintype.card {w : V // p w},
          (σ₀.val.symm ⟨k, hk⟩).val ∈ incompNbhd P v ∧ (σ₀.val.symm ⟨k, hk⟩).val ∉ T := by
        intro k hk
        dsimp only [midIdx] at hk
        rw [Finset.mem_Ico] at hk
        have hk_lt : k < Fintype.card {w : V // p w} := lt_of_lt_of_le hk.2 hle_card
        let u := σ₀.val.symm ⟨k, hk_lt⟩
        have hu_rank : (σ₀.val u).val = k := by simp [u]
        have hne_vu : v ≠ u.val := fun h => u.property (h ▸ hv)
        have hnot_uv : ¬ P.lt u.val v := by
          intro hlt
          have hsup : (σ₀.val u).val + 1 ≤ lo v :=
            Finset.le_sup (f := fun w : {w : V // p w} => (σ₀.val w).val + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
          omega
        have hnot_vu : ¬ P.lt v u.val := by
          intro hlt
          have hmem : k ∈ hiSet v :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩, hu_rank⟩
          have hmin_le : hiVal v ≤ k := by
            have hne : (hiSet v).Nonempty := ⟨k, hmem⟩
            dsimp [hiVal]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ k hmem
          omega
        exact ⟨hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_vu, hnot_vu, hnot_uv⟩, u.property⟩
      have h3 : midIdx.card ≤ 3 := by
        calc midIdx.card
            ≤ (incompNbhd P v).card := by
              refine Finset.card_le_card_of_injOn
                (fun k => if hk : k < Fintype.card {w : V // p w} then (σ₀.val.symm ⟨k, hk⟩).val else v)
                (fun k hk => by
                  rcases hmap_in k hk with ⟨hk_lt, hmem, _⟩
                  simp only [hk_lt, ↓reduceDIte]; exact hmem)
                (fun k₁ hk₁ k₂ hk₂ heq => by
                  rcases hmap_in k₁ hk₁ with ⟨h1, _, _⟩
                  rcases hmap_in k₂ hk₂ with ⟨h2, _, _⟩
                  simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Fin.val (σ₀.val.symm.injective (Subtype.ext heq)))
          _ ≤ 3 := hdeg v
      refine ⟨fun ⟨hexT, hexInc⟩ => ?_, by dsimp only [midIdx] at h3; rw [Nat.card_Ico] at h3; omega⟩
      have h2 : midIdx.card ≤ 2 := by
        have hex_mem : extra ∈ incompNbhd P v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexInc⟩
        calc midIdx.card
            ≤ ((incompNbhd P v).erase extra).card := by
              refine Finset.card_le_card_of_injOn
                (fun k => if hk : k < Fintype.card {w : V // p w} then (σ₀.val.symm ⟨k, hk⟩).val else v)
                (fun k hk => by
                  rcases hmap_in k hk with ⟨hk_lt, hmem, hnotT⟩
                  simp only [hk_lt, ↓reduceDIte, Finset.mem_coe, Finset.mem_erase]
                  exact ⟨fun h => hnotT (h.symm ▸ hexT), hmem⟩)
                (fun k₁ hk₁ k₂ hk₂ heq => by
                  rcases hmap_in k₁ hk₁ with ⟨h1, _, _⟩
                  rcases hmap_in k₂ hk₂ with ⟨h2, _, _⟩
                  simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Fin.val (σ₀.val.symm.injective (Subtype.ext heq)))
          _ = (incompNbhd P v).card - 1 := Finset.card_erase_of_mem hex_mem
          _ ≤ 2 := by have := hdeg v; unfold incompDeg at this; omega
      dsimp only [midIdx] at h2; rw [Nat.card_Ico] at h2; omega
    have hwa := (hwidth a haT b).1 ⟨hbT, hab⟩
    have hwb := (hwidth b hbT a).1 ⟨haT, P.incomp_symm hab⟩
    have hwz := (hwidth z hzT a).2
    have hloa_le_z : lo a ≤ lo z := Finset.sup_le fun u hu =>
      Finset.le_sup (f := fun w : {w : V // p w} => (σ₀.val w).val + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, P.lt_trans (Finset.mem_filter.mp hu).2 haz⟩)
    have hlob_le_z : lo b ≤ lo z := Finset.sup_le fun u hu =>
      Finset.le_sup (f := fun w : {w : V // p w} => (σ₀.val w).val + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, P.lt_trans (Finset.mem_filter.mp hu).2 hbz⟩)
    have hlo_a := hlo_le_g0 a haT; have hhi_a := hg0_lt_hi a haT
    have hlo_b := hlo_le_g0 b hbT; have hhi_b := hg0_lt_hi b hbT
    have hlo_z := hlo_le_g0 z hzT; have hhi_z := hg0_lt_hi z hzT
    let sa : Fin 3 := ⟨lo a + 2 - g₀, by omega⟩
    let sb : Fin 3 := ⟨lo b + 2 - g₀, by omega⟩
    let sz : Fin 3 := ⟨lo z + 2 - g₀, by omega⟩
    have hsa1 : 1 ≤ sa.val := by dsimp [sa]; omega
    have hsb1 : 1 ≤ sb.val := by dsimp [sb]; omega
    have hsaz : sa.val ≤ sz.val := by dsimp [sa, sz]; omega
    have hsbz : sb.val ≤ sz.val := by dsimp [sb, sz]; omega
    have hgap_bd : ∀ σ : LinearExtension P, restrictLinearExtSub P p σ = σ₀ →
        ∀ v ∈ T, lo v ≤ subGap (p := p) σ v ∧ subGap (p := p) σ v ≤ hiVal v := by
      intro σ hσ v hv
      have hnp : ¬ p v := fun h => h hv
      constructor
      · refine Finset.sup_le fun u hu => ?_
        have hσ_u : σ.val u.val < σ.val v := σ.property u.val v (Finset.mem_filter.mp hu).2
        have hnot_le : ¬ subGap (p := p) σ v ≤ (σ₀.val u).val := by
          rw [← hσ, subGap_le_iff σ hnp u]
          exact not_lt_of_gt hσ_u
        omega
      · dsimp [hiVal]
        split_ifs with hne
        · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet v) hne) with ⟨u, hu, heq⟩
          rw [← heq, ← hσ]
          exact (subGap_le_iff σ hnp u).mpr (σ.property v u.val (Finset.mem_filter.mp hu).2)
        · exact Finset.card_le_univ _
    let target := (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 6 × Bool)).filter (fun q =>
      sa.val ≤ q.1.val ∧ q.1.val ≤ sa.val + 2 ∧
      sb.val ≤ q.2.1.val ∧ q.2.1.val ≤ sb.val + 2 ∧
      sz.val ≤ q.2.2.1.val ∧ q.2.2.1.val ≤ sz.val + 3 ∧
      q.1.val ≤ q.2.2.1.val ∧ q.2.1.val ≤ q.2.2.1.val ∧
      (q.1.val < q.2.1.val → q.2.2.2 = true) ∧
      (q.2.1.val < q.1.val → q.2.2.2 = false))
    have hcard_le : ((Finset.univ : Finset (LinearExtension P)).filter
        (fun σ => restrictLinearExtSub P p σ = σ₀)).card ≤ target.card := by
      refine Finset.card_le_card_of_injOn
        (fun σ =>
          let xa : Fin 6 := if h : subGap (p := p) σ a + 2 - g₀ < 6 then ⟨_, h⟩ else ⟨0, by decide⟩
          let xb : Fin 6 := if h : subGap (p := p) σ b + 2 - g₀ < 6 then ⟨_, h⟩ else ⟨0, by decide⟩
          let xz : Fin 6 := if h : subGap (p := p) σ z + 2 - g₀ < 6 then ⟨_, h⟩ else ⟨0, by decide⟩
          (xa, xb, xz, decide (σ.val a < σ.val b)))
        (fun σ hσ => by
          rw [Finset.mem_coe, Finset.mem_filter] at hσ
          have hga := hgap_bd σ hσ.2 a haT
          have hgb := hgap_bd σ hσ.2 b hbT
          have hgz := hgap_bd σ hσ.2 z hzT
          have hlta : subGap (p := p) σ a + 2 - g₀ < 6 := by omega
          have hltb : subGap (p := p) σ b + 2 - g₀ < 6 := by omega
          have hltz : subGap (p := p) σ z + 2 - g₀ < 6 := by omega
          have hgaz : subGap (p := p) σ a ≤ subGap (p := p) σ z :=
            Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.mp hu).2 (σ.property a z haz)⟩
          have hgbz : subGap (p := p) σ b ≤ subGap (p := p) σ z :=
            Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              lt_trans (Finset.mem_filter.mp hu).2 (σ.property b z hbz)⟩
          rw [Finset.mem_coe]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [hlta, hltb, hltz, ↓reduceDIte]
          refine ⟨by dsimp [sa]; omega, by dsimp [sa]; omega,
            by dsimp [sb]; omega, by dsimp [sb]; omega,
            by dsimp [sz]; omega, by dsimp [sz]; omega,
            by omega, by omega, ?_, ?_⟩
          · intro hlt
            have hgab : subGap (p := p) σ a < subGap (p := p) σ b := by omega
            simp only [decide_eq_true_eq]
            by_contra hnot
            have hba : σ.val b < σ.val a :=
              lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hab.1 (σ.val.injective h.symm))
            have hle : subGap (p := p) σ b ≤ subGap (p := p) σ a :=
              Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.mp hu).2 hba⟩
            omega
          · intro hlt
            have hgba : subGap (p := p) σ b < subGap (p := p) σ a := by omega
            simp only [decide_eq_false_iff_not]
            intro hab_lt
            have hle : subGap (p := p) σ a ≤ subGap (p := p) σ b :=
              Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.mp hu).2 hab_lt⟩
            omega)
        (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hσ₁ hσ₂
          have hga1 := hgap_bd σ₁ hσ₁.2 a haT; have hga2 := hgap_bd σ₂ hσ₂.2 a haT
          have hgb1 := hgap_bd σ₁ hσ₁.2 b hbT; have hgb2 := hgap_bd σ₂ hσ₂.2 b hbT
          have hgz1 := hgap_bd σ₁ hσ₁.2 z hzT; have hgz2 := hgap_bd σ₂ hσ₂.2 z hzT
          have h1 : subGap (p := p) σ₁ a = subGap (p := p) σ₂ a := by
            have := congrArg (fun q => q.1.val) heq
            have l1 : subGap (p := p) σ₁ a + 2 - g₀ < 6 := by omega
            have l2 : subGap (p := p) σ₂ a + 2 - g₀ < 6 := by omega
            simp only [l1, l2, ↓reduceDIte] at this; omega
          have h2 : subGap (p := p) σ₁ b = subGap (p := p) σ₂ b := by
            have := congrArg (fun q => q.2.1.val) heq
            have l1 : subGap (p := p) σ₁ b + 2 - g₀ < 6 := by omega
            have l2 : subGap (p := p) σ₂ b + 2 - g₀ < 6 := by omega
            simp only [l1, l2, ↓reduceDIte] at this; omega
          have h3 : subGap (p := p) σ₁ z = subGap (p := p) σ₂ z := by
            have := congrArg (fun q => q.2.2.1.val) heq
            have l1 : subGap (p := p) σ₁ z + 2 - g₀ < 6 := by omega
            have l2 : subGap (p := p) σ₂ z + 2 - g₀ < 6 := by omega
            simp only [l1, l2, ↓reduceDIte] at this; omega
          have hord_ab : σ₁.val a < σ₁.val b ↔ σ₂.val a < σ₂.val b := by
            have := congrArg (fun q => q.2.2.2) heq
            simpa using congrArg (· = true) this
          have hord_ba : σ₁.val b < σ₁.val a ↔ σ₂.val b < σ₂.val a := by
            have hne1 : σ₁.val a ≠ σ₁.val b := fun h => hab.1 (σ₁.val.injective h)
            have hne2 : σ₂.val a ≠ σ₂.val b := fun h => hab.1 (σ₂.val.injective h)
            constructor
            · intro h; exact lt_of_le_of_ne (le_of_not_gt (fun h' => lt_asymm h (hord_ab.mpr h'))) hne2.symm
            · intro h; exact lt_of_le_of_ne (le_of_not_gt (fun h' => lt_asymm h (hord_ab.mp h'))) hne1.symm
          exact linearExtension_eq_of_A2_ordSum_one_gaps P T a b z hT haz hbz σ₁ σ₂
            (hσ₁.2.trans hσ₂.2.symm) h1 h2 h3 hord_ab hord_ba)
    exact le_trans hcard_le (d3_m1_shift_card_le_42 sa sb sz hsa1 hsb1 hsaz hsbz)
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount, mul_comm]
  have hsum_fibers :
      Fintype.card (LinearExtension P) =
      ∑ σ₀ : LinearExtension P₀,
        ((Finset.univ : Finset (LinearExtension P)).filter
          (fun σ => restrictLinearExtSub P p σ = σ₀)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext σ; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum_fibers]
  calc ∑ σ₀ : LinearExtension P₀,
        ((Finset.univ : Finset (LinearExtension P)).filter
          (fun σ => restrictLinearExtSub P p σ = σ₀)).card
      ≤ ∑ _σ₀ : LinearExtension P₀, 42 := Finset.sum_le_sum fun σ₀ _ => hfiber σ₀
    _ = Fintype.card (LinearExtension P₀) * 42 := by simp

/-- Helper: sort a finite chain $C \subseteq V$ of size $h$ into a strictly increasing map
$c : \mathrm{Fin}\,h \to V$. -/
theorem exists_strictMono_of_chain {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (C : Finset V) (hchain : ∀ a ∈ C, ∀ b ∈ C, ¬ P.incomp a b) :
    ∃ c : Fin C.card → V,
      (∀ i : Fin C.card, c i ∈ C) ∧
      (∀ i j : Fin C.card, i < j → P.lt (c i) (c j)) := by
  -- Induction on k = C.card.
  suffices ∀ (k : ℕ) (S : Finset V), S.card = k → (∀ a ∈ S, ∀ b ∈ S, ¬ P.incomp a b) →
      ∃ c : Fin k → V, (∀ i : Fin k, c i ∈ S) ∧ (∀ i j : Fin k, i < j → P.lt (c i) (c j)) by
    exact this C.card C rfl hchain
  intro k
  induction k with
  | zero =>
    intro S _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S hS hch
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀S, ha₀_min⟩ := exists_min_in_finset P S hne
    have hcard' : (S.erase a₀).card = m := by rw [Finset.card_erase_of_mem ha₀S]; omega
    obtain ⟨c', hc'_mem, hc'_mono⟩ := ih (S.erase a₀) hcard'
      (fun a ha b hb => hch a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
    refine ⟨Fin.cons a₀ c', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ha₀S
      · intro j; exact Finset.mem_of_mem_erase (hc'_mem j)
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact False.elim (lt_irrefl _ hij)
        · intro j' _
          have hj_mem : c' j' ∈ S.erase a₀ := hc'_mem j'
          have hne_aj : a₀ ≠ c' j' := (Finset.mem_erase.mp hj_mem).1.symm
          have hjS : c' j' ∈ S := Finset.mem_of_mem_erase hj_mem
          rcases P.lt_or_gt_or_incomp_of_ne hne_aj with hlt | hgt | hinc
          · exact hlt
          · exact False.elim (ha₀_min (c' j') hjS hgt)
          · exact False.elim (hch a₀ ha₀S (c' j') hjS hinc)
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro hij; exact False.elim (Nat.not_lt_zero _ (Fin.lt_def.mp hij))
        · intro j' hij
          exact hc'_mono i' j' (Fin.lt_def.mpr (by have := Fin.lt_def.mp hij; simp only [Fin.val_succ] at this; omega))

/-- Case $t = D - 1$ chain-pair fiber bound: if $c_1 <_R c_2$ with $\pi_R(c_1), \pi_R(c_2) \le D$
and $u_\star \notin \{c_1, c_2\}$ incomparable to both $c_1, c_2$, then
$e(R) \le D(D + 2) \, e(R \setminus \{c_1, c_2\})$. -/
theorem two_chain_pivot_fiber_bound {W : Type u} [Fintype W] [DecidableEq W]
    (R : FinPoset W) (D : ℕ) (hD : 1 ≤ D) {c₁ c₂ uStar : W}
    (hc12 : R.lt c₁ c₂) (hu1 : R.incomp uStar c₁) (hu2 : R.incomp uStar c₂)
    (hdeg1 : incompDeg R c₁ ≤ D) (hdeg2 : incompDeg R c₂ ≤ D) :
    extCount R ≤ D * (D + 2) * extCount (R.subposet (fun z => z ≠ c₁ ∧ z ≠ c₂)) := by
  let p : W → Prop := fun z => z ≠ c₁ ∧ z ≠ c₂
  let R₀ := R.subposet p
  have huStar_p : p uStar := ⟨hu1.1, hu2.1⟩
  have hc1_ne_c2 : c₁ ≠ c₂ := R.ne_of_lt hc12
  have hfiber : ∀ σ₀ : LinearExtension R₀,
      ((Finset.univ : Finset (LinearExtension R)).filter
        (fun σ => restrictLinearExtSub R p σ = σ₀)).card ≤ D * (D + 2) := by
    intro σ₀
    let g₀ : ℕ := (σ₀.val ⟨uStar, huStar_p⟩).val
    let lo (v : W) : ℕ :=
      (Finset.univ.filter (fun u : {w : W // p w} => R.lt u.val v)).sup (fun u => (σ₀.val u).val + 1)
    let hiSet (v : W) : Finset ℕ :=
      (Finset.univ.filter (fun u : {w : W // p w} => R.lt v u.val)).image (fun u => (σ₀.val u).val)
    let hiVal (v : W) : ℕ :=
      if hne : (hiSet v).Nonempty then (hiSet v).min' hne else Fintype.card {w : W // p w}
    -- Every σ in the fiber is uniquely determined by (subGap σ c₁, subGap σ c₂).
    have hgap_bd : ∀ σ : LinearExtension R, restrictLinearExtSub R p σ = σ₀ →
        ∀ v : W, ¬ p v → lo v ≤ subGap (p := p) σ v ∧ subGap (p := p) σ v ≤ hiVal v := by
      intro σ hσ v hnp
      constructor
      · refine Finset.sup_le fun u hu => ?_
        have hnot_le : ¬ subGap (p := p) σ v ≤ (σ₀.val u).val := by
          rw [← hσ, subGap_le_iff σ hnp u]
          exact not_lt_of_gt (σ.property u.val v (Finset.mem_filter.mp hu).2)
        omega
      · dsimp [hiVal]
        split_ifs with hne
        · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet v) hne) with ⟨u, hu, heq⟩
          rw [← heq, ← hσ]
          exact (subGap_le_iff σ hnp u).mpr (σ.property v u.val (Finset.mem_filter.mp hu).2)
        · exact Finset.card_le_univ _
    have hinj_pair : ∀ σ₁ σ₂ : LinearExtension R,
        restrictLinearExtSub R p σ₁ = σ₀ → restrictLinearExtSub R p σ₂ = σ₀ →
        subGap (p := p) σ₁ c₁ = subGap (p := p) σ₂ c₁ →
        subGap (p := p) σ₁ c₂ = subGap (p := p) σ₂ c₂ → σ₁ = σ₂ := by
      intro σ₁ σ₂ h1 h2 hg1 hg2
      apply Subtype.ext
      apply Equiv.ext
      intro w
      apply Fin.ext
      rw [← card_before_eq_val σ₁.val w, ← card_before_eq_val σ₂.val w]
      have hpart : ∀ σ : LinearExtension R,
          (Finset.univ.filter (fun z : W => σ.val z < σ.val w)).card =
          (Finset.univ.filter (fun u : {z : W // p z} => σ.val u.val < σ.val w)).card +
          (({c₁, c₂} : Finset W).filter (fun z => σ.val z < σ.val w)).card := by
        intro σ
        let A := Finset.univ.filter (fun z : W => p z ∧ σ.val z < σ.val w)
        let B := Finset.univ.filter (fun z : W => ¬ p z ∧ σ.val z < σ.val w)
        have hdisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro z ha hb
          exact (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1
        have hunionAB : A ∪ B = Finset.univ.filter (fun z : W => σ.val z < σ.val w) := by
          ext z
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hpz : p z <;> simp [hpz]
        rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB]
        congr 1
        · refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u hu => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property,
              (Finset.mem_filter.mp hu).2⟩, rfl⟩)
        · congr 1; ext z; simp only [B, p, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : z = c₁ <;> by_cases h2 : z = c₂ <;> simp [h1, h2]
      rw [hpart σ₁, hpart σ₂]
      by_cases hpw : p w
      · let wu : {z : W // p z} := ⟨w, hpw⟩
        have hl : (Finset.univ.filter (fun u : {z : W // p z} => σ₁.val u.val < σ₁.val wu.val)).card =
            (Finset.univ.filter (fun u : {z : W // p z} => σ₂.val u.val < σ₂.val wu.val)).card := by
          congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            ← restrictLinearExtSub_lt_iff R p σ₁ u wu,
            ← restrictLinearExtSub_lt_iff R p σ₂ u wu, h1, h2]
        have hr : (({c₁, c₂} : Finset W).filter (fun z => σ₁.val z < σ₁.val wu.val)).card =
            (({c₁, c₂} : Finset W).filter (fun z => σ₂.val z < σ₂.val wu.val)).card := by
          congr 1; ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          refine and_congr_right fun hz => ?_
          rcases hz with hz1 | hz2
          · rw [hz1]
            have hnp : ¬ p c₁ := fun h => h.1 rfl
            rw [← subGap_le_iff σ₁ hnp wu, ← subGap_le_iff σ₂ hnp wu, h1, h2, hg1]
          · rw [hz2]
            have hnp : ¬ p c₂ := fun h => h.2 rfl
            rw [← subGap_le_iff σ₁ hnp wu, ← subGap_le_iff σ₂ hnp wu, h1, h2, hg2]
        exact congrArg₂ (· + ·) hl hr
      · have hw12 : w = c₁ ∨ w = c₂ := by
          dsimp [p] at hpw
          by_cases hw1 : w = c₁
          · exact Or.inl hw1
          · by_cases hw2 : w = c₂
            · exact Or.inr hw2
            · exact False.elim (hpw ⟨hw1, hw2⟩)
        rcases hw12 with hw1 | hw2
        · rw [hw1]
          have hr : (({c₁, c₂} : Finset W).filter (fun z => σ₁.val z < σ₁.val c₁)).card =
              (({c₁, c₂} : Finset W).filter (fun z => σ₂.val z < σ₂.val c₁)).card := by
            congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            refine and_congr_right fun hz => ?_
            rcases hz with hz1 | hz2
            · rw [hz1]; simp
            · rw [hz2]
              exact iff_of_false (not_lt_of_gt (σ₁.property c₁ c₂ hc12)) (not_lt_of_gt (σ₂.property c₁ c₂ hc12))
          exact congrArg₂ (· + ·) hg1 hr
        · rw [hw2]
          have hr : (({c₁, c₂} : Finset W).filter (fun z => σ₁.val z < σ₁.val c₂)).card =
              (({c₁, c₂} : Finset W).filter (fun z => σ₂.val z < σ₂.val c₂)).card := by
            congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            refine and_congr_right fun hz => ?_
            rcases hz with hz1 | hz2
            · rw [hz1]
              exact iff_of_true (σ₁.property c₁ c₂ hc12) (σ₂.property c₁ c₂ hc12)
            · rw [hz2]; simp
          exact congrArg₂ (· + ·) hg2 hr
    -- Width bound for v ∈ {c₁, c₂}: hiVal v - lo v ≤ D, and ≤ D - 1 if g₀ ∉ Ico (lo v) (hiVal v).
    have hwidth_v : ∀ v : W, ¬ p v → R.incomp uStar v → incompDeg R v ≤ D →
        hiVal v ≤ lo v + D ∧
        (¬ (lo v ≤ g₀ ∧ g₀ + 1 ≤ hiVal v) → hiVal v ≤ lo v + (D - 1)) := by
      intro v hnp huv hdv
      have hle_card : hiVal v ≤ Fintype.card {w : W // p w} := by
        dsimp [hiVal]
        split_ifs with hne
        · rcases Finset.mem_image.mp (Finset.min'_mem (hiSet v) hne) with ⟨u, _, heq⟩
          rw [← heq]; exact le_of_lt (σ₀.val u).isLt
        · exact le_refl _
      let midIdx : Finset ℕ := Finset.Ico (lo v) (hiVal v)
      have hmap_in : ∀ k ∈ midIdx, ∃ hk : k < Fintype.card {w : W // p w},
          (σ₀.val.symm ⟨k, hk⟩).val ∈ incompNbhd R v := by
        intro k hk
        dsimp only [midIdx] at hk
        rw [Finset.mem_Ico] at hk
        have hk_lt : k < Fintype.card {w : W // p w} := lt_of_lt_of_le hk.2 hle_card
        let u := σ₀.val.symm ⟨k, hk_lt⟩
        have hu_rank : (σ₀.val u).val = k := by simp [u]
        have hne_vu : v ≠ u.val := fun h => hnp (h.symm ▸ u.property)
        have hnot_uv : ¬ R.lt u.val v := by
          intro hlt
          have hsup : (σ₀.val u).val + 1 ≤ lo v :=
            Finset.le_sup (f := fun w : {w : W // p w} => (σ₀.val w).val + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
          omega
        have hnot_vu : ¬ R.lt v u.val := by
          intro hlt
          have hmem : k ∈ hiSet v :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩, hu_rank⟩
          have hmin_le : hiVal v ≤ k := by
            have hne : (hiSet v).Nonempty := ⟨k, hmem⟩
            dsimp [hiVal]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ k hmem
          omega
        exact ⟨hk_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_vu, hnot_vu, hnot_uv⟩⟩
      have hcardD : midIdx.card ≤ D := by
        calc midIdx.card
            ≤ (incompNbhd R v).card := by
              refine Finset.card_le_card_of_injOn
                (fun k => if hk : k < Fintype.card {w : W // p w} then (σ₀.val.symm ⟨k, hk⟩).val else v)
                (fun k hk => by rcases hmap_in k hk with ⟨hk_lt, hm⟩; simp only [hk_lt, ↓reduceDIte]; exact hm)
                (fun k₁ hk₁ k₂ hk₂ heq => by
                  rcases hmap_in k₁ hk₁ with ⟨h1, _⟩; rcases hmap_in k₂ hk₂ with ⟨h2, _⟩
                  simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Fin.val (σ₀.val.symm.injective (Subtype.ext heq)))
          _ ≤ D := hdv
      refine ⟨by dsimp only [midIdx] at hcardD; rw [Nat.card_Ico] at hcardD; omega, fun hmiss => ?_⟩
      have hu_mem : uStar ∈ incompNbhd R v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.incomp_symm huv⟩
      have hcardD1 : midIdx.card ≤ D - 1 := by
        calc midIdx.card
            ≤ ((incompNbhd R v).erase uStar).card := by
              refine Finset.card_le_card_of_injOn
                (fun k => if hk : k < Fintype.card {w : W // p w} then (σ₀.val.symm ⟨k, hk⟩).val else v)
                (fun k hk => by
                  rcases hmap_in k hk with ⟨hk_lt, hm⟩
                  simp only [hk_lt, ↓reduceDIte, Finset.mem_coe, Finset.mem_erase]
                  refine ⟨fun heq => hmiss ?_, hm⟩
                  have hu_eq : σ₀.val.symm ⟨k, hk_lt⟩ = ⟨uStar, huStar_p⟩ := Subtype.ext heq
                  have hk_g0 : k = g₀ := by
                    have := congrArg (fun u => (σ₀.val u).val) hu_eq
                    simpa [g₀] using this
                  rw [Finset.mem_coe] at hk; dsimp only [midIdx] at hk; rw [Finset.mem_Ico] at hk; omega)
                (fun k₁ hk₁ k₂ hk₂ heq => by
                  rcases hmap_in k₁ hk₁ with ⟨h1, _⟩; rcases hmap_in k₂ hk₂ with ⟨h2, _⟩
                  simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Fin.val (σ₀.val.symm.injective (Subtype.ext heq)))
          _ = (incompNbhd R v).card - 1 := Finset.card_erase_of_mem hu_mem
          _ ≤ D - 1 := Nat.sub_le_sub_right hdv 1
      dsimp only [midIdx] at hcardD1; rw [Nat.card_Ico] at hcardD1; omega
    have hw1 := hwidth_v c₁ (fun h => h.1 rfl) hu1 hdeg1
    have hw2 := hwidth_v c₂ (fun h => h.2 rfl) hu2 hdeg2
    -- Split: either both cover {g₀, g₀+1} (forbid (hi₁, lo₂) or (g₀+1, g₀)) or one misses g₀ (box ≤ D*(D+1)).
    by_cases hboth : (lo c₁ ≤ g₀ ∧ g₀ + 1 ≤ hiVal c₁) ∧ (lo c₂ ≤ g₀ ∧ g₀ + 1 ≤ hiVal c₂)
    · -- Both intervals contain {g₀, g₀ + 1}, so (g₀ + 1, g₀) ∈ Icc(lo c₁, hiVal c₁) × Icc(lo c₂, hiVal c₂)
      -- is forbidden because g₁ ≤ g₂!
      let box := Finset.Icc (lo c₁) (hiVal c₁) ×ˢ Finset.Icc (lo c₂) (hiVal c₂)
      have hbad : (g₀ + 1, g₀) ∈ box := by
        dsimp only [box]; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
      have hle_erase :
          ((Finset.univ : Finset (LinearExtension R)).filter
            (fun σ => restrictLinearExtSub R p σ = σ₀)).card ≤ (box.erase (g₀ + 1, g₀)).card := by
        refine Finset.card_le_card_of_injOn
          (fun σ => (subGap (p := p) σ c₁, subGap (p := p) σ c₂))
          (fun σ hσ => by
            rw [Finset.mem_coe, Finset.mem_filter] at hσ
            have hb1 := hgap_bd σ hσ.2 c₁ (fun h => h.1 rfl)
            have hb2 := hgap_bd σ hσ.2 c₂ (fun h => h.2 rfl)
            have hg12 : subGap (p := p) σ c₁ ≤ subGap (p := p) σ c₂ :=
              Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_trans (Finset.mem_filter.mp hu).2 (σ.property c₁ c₂ hc12)⟩
            dsimp only [box]
            rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
            refine ⟨fun h => ?_, ⟨hb1, hb2⟩⟩
            rcases Prod.mk.inj h with ⟨ha, hb⟩; omega)
          (fun σ₁ h₁ σ₂ h₂ heq => by
            rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
            rcases Prod.mk.inj heq with ⟨ha, hb⟩
            exact hinj_pair σ₁ σ₂ h₁.2 h₂.2 ha hb)
      have hbox_card : box.card ≤ (D + 1) * (D + 1) := by
        dsimp only [box]
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        exact Nat.mul_le_mul (by omega) (by omega)
      calc _ ≤ (box.erase (g₀ + 1, g₀)).card := hle_erase
        _ = box.card - 1 := Finset.card_erase_of_mem hbad
        _ ≤ (D + 1) * (D + 1) - 1 := Nat.sub_le_sub_right hbox_card 1
        _ = D * (D + 2) := by
          have : (D + 1) * (D + 1) = D * (D + 2) + 1 := by ring
          omega
    · -- At least one interval misses g₀, so box size ≤ D * (D + 1) ≤ D * (D + 2).
      let box := Finset.Icc (lo c₁) (hiVal c₁) ×ˢ Finset.Icc (lo c₂) (hiVal c₂)
      have hle_box :
          ((Finset.univ : Finset (LinearExtension R)).filter
            (fun σ => restrictLinearExtSub R p σ = σ₀)).card ≤ box.card := by
        refine Finset.card_le_card_of_injOn
          (fun σ => (subGap (p := p) σ c₁, subGap (p := p) σ c₂))
          (fun σ hσ => by
            rw [Finset.mem_coe, Finset.mem_filter] at hσ
            dsimp only [box]
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
            exact ⟨hgap_bd σ hσ.2 c₁ (fun h => h.1 rfl), hgap_bd σ hσ.2 c₂ (fun h => h.2 rfl)⟩)
          (fun σ₁ h₁ σ₂ h₂ heq => by
            rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
            rcases Prod.mk.inj heq with ⟨ha, hb⟩
            exact hinj_pair σ₁ σ₂ h₁.2 h₂.2 ha hb)
      have hbox_le : box.card ≤ D * (D + 1) := by
        dsimp only [box]
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        by_cases h1 : lo c₁ ≤ g₀ ∧ g₀ + 1 ≤ hiVal c₁
        · have h2 : ¬ (lo c₂ ≤ g₀ ∧ g₀ + 1 ≤ hiVal c₂) := fun hc => hboth ⟨h1, hc⟩
          have hw2' := hw2.2 h2
          calc (hiVal c₁ + 1 - lo c₁) * (hiVal c₂ + 1 - lo c₂)
              ≤ (D + 1) * D := Nat.mul_le_mul (by omega) (by omega)
            _ = D * (D + 1) := mul_comm _ _
        · have hw1' := hw1.2 h1
          exact Nat.mul_le_mul (by omega) (by omega)
      calc _ ≤ box.card := hle_box
        _ ≤ D * (D + 1) := hbox_le
        _ ≤ D * (D + 2) := Nat.mul_le_mul_left D (by omega)
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount, mul_comm]
  have hsum_fibers :
      Fintype.card (LinearExtension R) =
      ∑ σ₀ : LinearExtension R₀,
        ((Finset.univ : Finset (LinearExtension R)).filter
          (fun σ => restrictLinearExtSub R p σ = σ₀)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext σ; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsum_fibers]
  calc ∑ σ₀ : LinearExtension R₀,
        ((Finset.univ : Finset (LinearExtension R)).filter
          (fun σ => restrictLinearExtSub R p σ = σ₀)).card
      ≤ ∑ _σ₀ : LinearExtension R₀, D * (D + 2) := Finset.sum_le_sum fun σ₀ _ => hfiber σ₀
    _ = Fintype.card (LinearExtension R₀) * (D * (D + 2)) := by simp

/-- **Core Turán–Karamata–Chain Fiber Bound (`extCount_le_sDagger_mul_compl`)**:
For every $D \ge 3$ and every subset $T \subseteq \Pi_P(u_\star)$ with $u_\star \notin T$,
$e(P) \le S^\dagger(D) \, e(P[V \setminus T])$. -/
theorem extCount_le_sDagger_mul_compl {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hD : 3 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    (T : Finset V) (uStar : V) (huStar_not : uStar ∉ T)
    (hT_sub : T ⊆ incompNbhd P uStar) :
    extCount P ≤ sDagger D * extCount (P.subposet (fun z => z ∉ T)) := by
  have hT_le : T.card ≤ D := le_trans (Finset.card_le_card hT_sub) (hdeg uStar)
  have hdm1_le_sDagger : D * (D + 2) * (D + 1) ^ (D - 3) ≤ sDagger D := by
    unfold sDagger
    have hnot2 : ¬ D ≤ 2 := by omega
    simp only [hnot2, ↓reduceIte]
    split_ifs with h3
    · subst h3; norm_num
    · exact le_max_left _ _
  -- Case 1: |T| ≤ D - 2
  by_cases ht2 : T.card ≤ D - 2
  · have hpow : (D + 1) ^ T.card ≤ D * (D + 2) * (D + 1) ^ (D - 3) := by
      calc (D + 1) ^ T.card ≤ (D + 1) ^ (D - 2) := Nat.pow_le_pow_right (by omega) ht2
        _ = (D + 1) * (D + 1) ^ (D - 3) := by
            have : D - 2 = (D - 3) + 1 := by omega
            rw [this, pow_succ, mul_comm]
        _ ≤ D * (D + 2) * (D + 1) ^ (D - 3) := Nat.mul_le_mul_right _ (by nlinarith)
    calc extCount P
        ≤ (D + 1) ^ T.card * extCount (P.subposet (fun z => z ∉ T)) :=
          extCount_le_pow_subposet_compl P D T (fun t _ => hdeg t)
      _ ≤ sDagger D * extCount (P.subposet (fun z => z ∉ T)) :=
          Nat.mul_le_mul_right _ (le_trans hpow hdm1_le_sDagger)
  · -- Case 2: |T| = D - 1
    by_cases ht1 : T.card = D - 1
    · by_cases hinc : ∃ a ∈ T, ∃ b ∈ T, P.incomp a b
      · -- At least one incomparable pair in T -> peel D - 3 vertices, then a (≤ D+1), then b (≤ D).
        rcases hinc with ⟨a, haT, b, hbT, hab⟩
        let T₀ := (T.erase a).erase b
        have hb_ea : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.1.symm, hbT⟩
        have hT₀_card : T₀.card = D - 3 := by
          dsimp only [T₀]; rw [Finset.card_erase_of_mem hb_ea, Finset.card_erase_of_mem haT, ht1]; omega
        let R := P.subposet (fun z => z ∉ T₀)
        have ha_not : a ∉ T₀ := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hb_not : b ∉ T₀ := Finset.notMem_erase b _
        let aR : {z : V // z ∉ T₀} := ⟨a, ha_not⟩
        let bR : {z : V // z ∉ T₀} := ⟨b, hb_not⟩
        have habR : R.incomp aR bR := ⟨fun h => hab.1 (congrArg Subtype.val h), hab.2.1, hab.2.2⟩
        let R₁ := R.deleteVertex aR
        let bR₁ : {u : {z : V // z ∉ T₀} // u ≠ aR} := ⟨bR, habR.1.symm⟩
        have hdeg_aR : incompDeg R aR ≤ D := le_trans (incompDeg_subposet_le P _ aR) (hdeg a)
        have hdeg_bR₁ : incompDeg R₁ bR₁ + 1 ≤ D :=
          le_trans (incompDeg_deleteVertex_le_pred R habR)
            (le_trans (incompDeg_subposet_le P _ bR) (hdeg b))
        let eSub : {v : {u : {z : V // z ∉ T₀} // u ≠ aR} // v ≠ bR₁} ≃ {z : V // z ∉ T} :=
          { toFun := fun v => ⟨v.val.val.val, fun hzT => v.val.val.property
              (Finset.mem_erase.mpr ⟨fun h => v.property (Subtype.ext (Subtype.ext h)),
                Finset.mem_erase.mpr ⟨fun h => v.val.property (Subtype.ext h), hzT⟩⟩)⟩
            invFun := fun z => ⟨⟨⟨z.val, fun h => z.property
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩,
              fun h => z.property ((congrArg Subtype.val h).symm ▸ haT)⟩,
              fun h => z.property ((congrArg (fun u => u.val.val) h).symm ▸ hbT)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hcongr : (R₁.deleteVertex bR₁).equivCongr eSub = P.subposet (fun z => z ∉ T) := by
          cases P; rfl
        have heq_sub : extCount (R₁.deleteVertex bR₁) = extCount (P.subposet (fun z => z ∉ T)) := by
          rw [← hcongr, extCount_equivCongr]
        have hfactor : (D + 1) ^ (D - 3) * ((D + 1) * D) ≤ D * (D + 2) * (D + 1) ^ (D - 3) := by
          have : (D + 1) * D ≤ D * (D + 2) := by nlinarith
          calc (D + 1) ^ (D - 3) * ((D + 1) * D) = ((D + 1) * D) * (D + 1) ^ (D - 3) := by ring
            _ ≤ D * (D + 2) * (D + 1) ^ (D - 3) := Nat.mul_le_mul_right _ this
        calc extCount P
            ≤ (D + 1) ^ T₀.card * extCount R :=
              extCount_le_pow_subposet_compl P D T₀ (fun t _ => hdeg t)
          _ ≤ (D + 1) ^ (D - 3) * ((D + 1) * (D * extCount (P.subposet (fun z => z ∉ T)))) := by
              rw [hT₀_card]
              refine Nat.mul_le_mul_left _ ?_
              calc extCount R
                  ≤ (incompDeg R aR + 1) * extCount R₁ :=
                    extCount_le_incompDeg_succ_mul_deleteVertex R aR
                _ ≤ (D + 1) * ((incompDeg R₁ bR₁ + 1) * extCount (R₁.deleteVertex bR₁)) :=
                    Nat.mul_le_mul (Nat.succ_le_succ hdeg_aR)
                      (extCount_le_incompDeg_succ_mul_deleteVertex R₁ bR₁)
                _ ≤ (D + 1) * (D * extCount (P.subposet (fun z => z ∉ T))) := by
                    rw [heq_sub]
                    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdeg_bR₁)
          _ = ((D + 1) ^ (D - 3) * ((D + 1) * D)) * extCount (P.subposet (fun z => z ∉ T)) := by ring
          _ ≤ sDagger D * extCount (P.subposet (fun z => z ∉ T)) :=
              Nat.mul_le_mul_right _ (le_trans hfactor hdm1_le_sDagger)
      · -- T is a chain of size D - 1 ≥ 2: peel D - 3 vertices, leaving c₁ < c₂ with pivot uStar.
        push Not at hinc
        obtain ⟨c, hc_mem, hc_mono⟩ := exists_strictMono_of_chain P T hinc
        let c₁ := c ⟨0, by omega⟩
        let c₂ := c ⟨1, by omega⟩
        have hc1T : c₁ ∈ T := hc_mem ⟨0, by omega⟩
        have hc2T : c₂ ∈ T := hc_mem ⟨1, by omega⟩
        have hc12 : P.lt c₁ c₂ := hc_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by decide : (0 : ℕ) < 1))
        let T₀ := (T.erase c₁).erase c₂
        have hc2_e : c₂ ∈ T.erase c₁ := Finset.mem_erase.mpr ⟨(P.ne_of_lt hc12).symm, hc2T⟩
        have hT₀_card : T₀.card = D - 3 := by
          dsimp only [T₀]; rw [Finset.card_erase_of_mem hc2_e, Finset.card_erase_of_mem hc1T, ht1]; omega
        let R := P.subposet (fun z => z ∉ T₀)
        have hc1_not : c₁ ∉ T₀ := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hc2_not : c₂ ∉ T₀ := Finset.notMem_erase c₂ _
        have hu_not : uStar ∉ T₀ := fun h => huStar_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        let c₁R : {z : V // z ∉ T₀} := ⟨c₁, hc1_not⟩
        let c₂R : {z : V // z ∉ T₀} := ⟨c₂, hc2_not⟩
        let uR : {z : V // z ∉ T₀} := ⟨uStar, hu_not⟩
        have hu1P : P.incomp uStar c₁ := (Finset.mem_filter.mp (hT_sub hc1T)).2
        have hu2P : P.incomp uStar c₂ := (Finset.mem_filter.mp (hT_sub hc2T)).2
        have hR_bd := two_chain_pivot_fiber_bound R D (by omega)
          (c₁ := c₁R) (c₂ := c₂R) (uStar := uR) hc12
          ⟨fun h => hu1P.1 (congrArg Subtype.val h), hu1P.2.1, hu1P.2.2⟩
          ⟨fun h => hu2P.1 (congrArg Subtype.val h), hu2P.2.1, hu2P.2.2⟩
          (le_trans (incompDeg_subposet_le P _ c₁R) (hdeg c₁))
          (le_trans (incompDeg_subposet_le P _ c₂R) (hdeg c₂))
        let eSub : {z : {z : V // z ∉ T₀} // z ≠ c₁R ∧ z ≠ c₂R} ≃ {z : V // z ∉ T} :=
          { toFun := fun z => ⟨z.val.val, fun hzT => z.val.property
              (Finset.mem_erase.mpr ⟨fun h => z.property.2 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨fun h => z.property.1 (Subtype.ext h), hzT⟩⟩)⟩
            invFun := fun z => ⟨⟨z.val, fun h => z.property
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩,
              ⟨fun h => z.property ((congrArg Subtype.val h).symm ▸ hc1T),
               fun h => z.property ((congrArg Subtype.val h).symm ▸ hc2T)⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hcongr : (R.subposet (fun z => z ≠ c₁R ∧ z ≠ c₂R)).equivCongr eSub =
            P.subposet (fun z => z ∉ T) := by cases P; rfl
        have heq_sub : extCount (R.subposet (fun z => z ≠ c₁R ∧ z ≠ c₂R)) =
            extCount (P.subposet (fun z => z ∉ T)) := by rw [← hcongr, extCount_equivCongr]
        calc extCount P
            ≤ (D + 1) ^ T₀.card * extCount R :=
              extCount_le_pow_subposet_compl P D T₀ (fun t _ => hdeg t)
          _ ≤ (D + 1) ^ (D - 3) * (D * (D + 2) * extCount (P.subposet (fun z => z ∉ T))) := by
              rw [hT₀_card]; rw [heq_sub] at hR_bd; exact Nat.mul_le_mul_left _ hR_bd
          _ = (D * (D + 2) * (D + 1) ^ (D - 3)) * extCount (P.subposet (fun z => z ∉ T)) := by ring
          _ ≤ sDagger D * extCount (P.subposet (fun z => z ∉ T)) :=
              Nat.mul_le_mul_right _ hdm1_le_sDagger
    · -- Case 3: |T| = D, so T = incompNbhd P uStar!
      have hT_eq_D : T.card = D := by omega
      have hT_eq_nbhd : T = incompNbhd P uStar :=
        Finset.eq_of_subset_of_card_le hT_sub (by rw [hT_eq_D]; exact hdeg uStar)
      have huStar_comp : ∀ u : V, u ∉ T → u ≠ uStar → ¬ P.incomp uStar u := by
        intro u huT _ hinc
        apply huT
        rw [hT_eq_nbhd]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hinc⟩
      -- Count ordered incomparable pairs in T: 2 * m.
      let incPairs := (T ×ˢ T).filter (fun p => P.incomp p.1 p.2)
      have hcard_even : ∃ m : ℕ, incPairs.card = 2 * m ∧ m ≤ D * (D - 1) / 2 := by
        have hcard_coe : Fintype.card {v : V // v ∈ T} = D := by rw [Fintype.card_coe, hT_eq_D]
        let eT : Fin D ≃ {v : V // v ∈ T} := (Fintype.equivFinOfCardEq hcard_coe).symm
        let ltP := (Finset.univ : Finset (Fin D × Fin D)).filter
          (fun p => p.1 < p.2 ∧ P.incomp (eT p.1).val (eT p.2).val)
        let gtP := (Finset.univ : Finset (Fin D × Fin D)).filter
          (fun p => p.2 < p.1 ∧ P.incomp (eT p.1).val (eT p.2).val)
        have hgt : gtP.card = ltP.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1))
            (fun p hp => by rcases Finset.mem_filter.mp hp with ⟨_, hlt, hi⟩
                            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, P.incomp_symm hi⟩)
            (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
            (fun p hp => by rcases Finset.mem_filter.mp hp with ⟨_, hlt, hi⟩
                            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, P.incomp_symm hi⟩, rfl⟩)
        have hdisj : Disjoint ltP gtP := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
        have heq_inc : incPairs.card = (ltP ∪ gtP).card := by
          symm
          refine Finset.card_bij (fun p _ => ((eT p.1).val, (eT p.2).val))
            (fun p hp => by
              have hi : P.incomp (eT p.1).val (eT p.2).val := by
                rcases Finset.mem_union.mp hp with h1 | h2
                · exact (Finset.mem_filter.mp h1).2.2
                · exact (Finset.mem_filter.mp h2).2.2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eT p.1).property, (eT p.2).property⟩, hi⟩)
            (fun a _ b _ h => by
              rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact Prod.ext (eT.injective (Subtype.ext h1)) (eT.injective (Subtype.ext h2)))
            (fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqT, hi⟩
              rcases Finset.mem_product.mp hqT with ⟨hq1, hq2⟩
              let i := eT.symm ⟨q.1, hq1⟩; let j := eT.symm ⟨q.2, hq2⟩
              have hne : i ≠ j := fun h => hi.1 (by have := congrArg (fun k => (eT k).val) h; simpa [i, j] using this)
              refine ⟨(i, j), ?_, by simp [i, j]⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa [i, j] using hi⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by simpa [i, j] using hi⟩))
        rw [Finset.card_union_of_disjoint hdisj, hgt] at heq_inc
        have hlt_le : ltP.card ≤ ((Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)).card :=
          Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
        have htri : 2 * ((Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)).card = D * (D - 1) := by
          let A := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)
          let B := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.2 < p.1)
          let C := (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 = p.2)
          have hAB : B.card = A.card := Finset.card_bij (fun p _ => (p.2, p.1))
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1)
            (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          have hC : C.card = D := by
            calc C.card = (Finset.univ : Finset (Fin D)).card := by
                  refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
                    (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
                    (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              _ = D := by rw [Finset.card_univ, Fintype.card_fin]
          have hd1 : Disjoint A B := Finset.disjoint_left.mpr fun p h1 h2 =>
            lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hd2 : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun p h1 h2 => by
            have heq := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_union.mp h1 with hA | hB
            · exact ne_of_lt (Finset.mem_filter.mp hA).2 heq
            · exact ne_of_gt (Finset.mem_filter.mp hB).2 heq
          have hu : (A ∪ B) ∪ C = Finset.univ := by
            ext p; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rcases lt_trichotomy p.1 p.2 with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          have htot := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hAB, hC,
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
          have : D * (D - 1) + D = D * D := by
            have h1 : (D - 1) + 1 = D := by omega
            calc D * (D - 1) + D = D * ((D - 1) + 1) := by ring
              _ = D * D := by rw [h1]
          dsimp only [A] at htot
          omega
        exact ⟨ltP.card, by omega, by omega⟩
      rcases hcard_even with ⟨m, hm_eq, hm_le⟩
      -- Bound 1: Karamata K(D, m)
      have hkar : extCount P ≤ karamataBound D m * extCount (P.subposet (fun z => z ∉ T)) :=
        extCount_le_karamata_mul_compl P D m (by omega) hdeg T hT_eq_D hm_eq
      -- Bound 2: Turan-Chain C_Tur(D, m)
      have htur : extCount P ≤ turanChainBound D m * extCount (P.subposet (fun z => z ∉ T)) := by
        have hcard_coe : Fintype.card {v : V // v ∈ T} = D := by rw [Fintype.card_coe, hT_eq_D]
        let eT : Fin D ≃ {v : V // v ∈ T} := (Fintype.equivFinOfCardEq hcard_coe).symm
        let QT : FinPoset (Fin D) := (P.subposet (fun v => v ∈ T)).equivCongr eT.symm
        have hQT_inc : ((Finset.univ : Finset (Fin D × Fin D)).filter (fun p => QT.incomp p.1 p.2)).card = 2 * m := by
          rw [← hm_eq]
          refine Finset.card_bij (fun p _ => ((eT p.1).val, (eT p.2).val))
            (fun p hp => by
              have hi := (Finset.mem_filter.mp hp).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(eT p.1).property, (eT p.2).property⟩, ?_⟩
              exact ⟨fun h => hi.1 (eT.injective (Subtype.ext h)), by simpa [QT, FinPoset.equivCongr] using hi.2.1,
                by simpa [QT, FinPoset.equivCongr] using hi.2.2⟩)
            (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩
                                 exact Prod.ext (eT.injective (Subtype.ext h1)) (eT.injective (Subtype.ext h2)))
            (fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqT, hi⟩
              rcases Finset.mem_product.mp hqT with ⟨hq1, hq2⟩
              let i := eT.symm ⟨q.1, hq1⟩; let j := eT.symm ⟨q.2, hq2⟩
              refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [i, j]⟩
              refine ⟨fun h => hi.1 (by have := congrArg (fun k => (eT k).val) h; simpa [i, j] using this), ?_, ?_⟩
              · change ¬ P.lt (eT (eT.symm ⟨q.1, hq1⟩)).val (eT (eT.symm ⟨q.2, hq2⟩)).val
                simpa using hi.2.1
              · change ¬ P.lt (eT (eT.symm ⟨q.2, hq2⟩)).val (eT (eT.symm ⟨q.1, hq1⟩)).val
                simpa using hi.2.2)
        obtain ⟨Cidx, hCidx_ch, hCidx_card⟩ := exists_chain_of_caro_wei (by omega : 1 ≤ D) QT m hQT_inc
        let h := turanChainLen D m
        have hh_le_C : h ≤ Cidx.card := hCidx_card
        have hh_le_D : h ≤ D := le_trans hh_le_C (by simpa using Finset.card_le_univ Cidx)
        -- Map Cidx into T, sort it, and take the prefix of length h.
        let Cfull : Finset V := Cidx.image (fun i => (eT i).val)
        have hCfull_sub : Cfull ⊆ T := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (eT i).property
        have hCfull_card : Cfull.card = Cidx.card :=
          Finset.card_image_of_injective Cidx (fun a b h => eT.injective (Subtype.ext h))
        have hCfull_ch : ∀ a ∈ Cfull, ∀ b ∈ Cfull, ¬ P.incomp a b := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨ia, hia, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨ib, hib, rfl⟩
          apply hCidx_ch ia hia ib hib
          refine ⟨fun h => hab.1 (congrArg (fun k => (eT k).val) h), ?_, ?_⟩
          · change ¬ P.lt (eT ia).val (eT ib).val; exact hab.2.1
          · change ¬ P.lt (eT ib).val (eT ia).val; exact hab.2.2
        obtain ⟨cFull, hcFull_mem, hcFull_mono⟩ := exists_strictMono_of_chain P Cfull hCfull_ch
        let c : Fin h → V := fun i => cFull ⟨i.val, lt_of_lt_of_le i.isLt (hCfull_card.symm ▸ hh_le_C)⟩
        let Cfin : Finset V := Finset.univ.image c
        have hc_mono : ∀ i j : Fin h, i < j → P.lt (c i) (c j) := fun i j hij =>
          hcFull_mono ⟨i.val, lt_of_lt_of_le i.isLt (hCfull_card.symm ▸ hh_le_C)⟩
            ⟨j.val, lt_of_lt_of_le j.isLt (hCfull_card.symm ▸ hh_le_C)⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hij))
        have hc_inj : Function.Injective c := fun i j hij => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := hc_mono i j hlt; rw [hij] at h1; exact P.lt_irrefl _ h1
          · have h1 := hc_mono j i hgt; rw [hij] at h1; exact P.lt_irrefl _ h1
        have hCfin_card : Cfin.card = h := by
          dsimp only [Cfin]; rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
        have hCfin_sub : Cfin ⊆ T := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          exact hCfull_sub (hcFull_mem _)
        let T₀ := T \ Cfin
        have hT₀_card : T₀.card = D - h := by
          have hs := Finset.card_sdiff_add_card_eq_card hCfin_sub
          dsimp only [T₀]; omega
        let R := P.subposet (fun z => z ∉ T₀)
        have hc_not_T₀ : ∀ i : Fin h, c i ∉ T₀ := fun i h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem c (Finset.mem_univ i))
        have hu_not_T₀ : uStar ∉ T₀ := fun h => huStar_not (Finset.mem_sdiff.mp h).1
        let cR : Fin h → {z : V // z ∉ T₀} := fun i => ⟨c i, hc_not_T₀ i⟩
        let uR : {z : V // z ∉ T₀} := ⟨uStar, hu_not_T₀⟩
        have hR_bd := extCount_le_chainGapBound_mul_compl R D h (by omega) cR
          hc_mono
          (fun i => le_trans (incompDeg_subposet_le P _ (cR i)) (hdeg (c i)))
          uR
          (fun i h => by
            have heq : uStar = c i := congrArg Subtype.val h
            exact huStar_not (heq.symm ▸ hCfin_sub (Finset.mem_image_of_mem c (Finset.mem_univ i))))
          (fun i => by
            have hi := (Finset.mem_filter.mp (hT_sub (hCfin_sub (Finset.mem_image_of_mem c (Finset.mem_univ i))))).2
            exact ⟨fun h => hi.1 (congrArg Subtype.val h), hi.2.1, hi.2.2⟩)
          (fun u hu_not hne hinc => by
            have hu_not_T : u.val ∉ T := by
              intro huT
              by_cases huC : u.val ∈ Cfin
              · rcases Finset.mem_image.mp huC with ⟨i, _, hi⟩
                exact hu_not i (Subtype.ext hi.symm)
              · exact u.property (Finset.mem_sdiff.mpr ⟨huT, huC⟩)
            exact huStar_comp u.val hu_not_T (fun h => hne (Subtype.ext h))
              ⟨fun h => hinc.1 (Subtype.ext h), hinc.2.1, hinc.2.2⟩)
        let eSub : {z : {z : V // z ∉ T₀} // ∀ i : Fin h, z ≠ cR i} ≃ {z : V // z ∉ T} :=
          { toFun := fun z => ⟨z.val.val, fun hzT => by
              by_cases hzC : z.val.val ∈ Cfin
              · rcases Finset.mem_image.mp hzC with ⟨i, _, hi⟩
                exact z.property i (Subtype.ext hi.symm)
              · exact z.val.property (Finset.mem_sdiff.mpr ⟨hzT, hzC⟩)⟩
            invFun := fun z => ⟨⟨z.val, fun h => z.property (Finset.mem_sdiff.mp h).1⟩,
              fun i h => z.property ((congrArg Subtype.val h).symm ▸ hCfin_sub (Finset.mem_image_of_mem c (Finset.mem_univ i)))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hcongr : (R.subposet (fun z => ∀ i : Fin h, z ≠ cR i)).equivCongr eSub =
            P.subposet (fun z => z ∉ T) := by cases P; rfl
        have heq_sub : extCount (R.subposet (fun z => ∀ i : Fin h, z ≠ cR i)) =
            extCount (P.subposet (fun z => z ∉ T)) := by rw [← hcongr, extCount_equivCongr]
        calc extCount P
            ≤ (D + 1) ^ T₀.card * extCount R :=
              extCount_le_pow_subposet_compl P D T₀ (fun t _ => hdeg t)
          _ ≤ (D + 1) ^ (D - h) * (chainGapBound D h * extCount (P.subposet (fun z => z ∉ T))) := by
              rw [hT₀_card]; rw [heq_sub] at hR_bd; exact Nat.mul_le_mul_left _ hR_bd
          _ = turanChainBound D m * extCount (P.subposet (fun z => z ∉ T)) := by
              unfold turanChainBound; dsimp only [h]; ring
      -- Now split D = 3 vs D ≥ 4!
      by_cases hD3 : D = 3
      · subst hD3
        have hs3 : sDagger 3 = 42 := by unfold sDagger; norm_num
        rw [hs3]
        have hm_range : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm_range with rfl | rfl | rfl | rfl
        · -- m = 0: turanChainBound 3 0 = chainGapBound 3 3 = 40 ≤ 42
          have ht30 : turanChainBound 3 0 ≤ 42 := by
            unfold turanChainBound turanChainLen
            rw [show (3 * 3 + 3 + 2 * 0 - 1) / (3 + 2 * 0) = 3 by norm_num,
              chainGapBound_three 3 (by decide)]
            norm_num
          exact le_trans htur (Nat.mul_le_mul_right _ ht30)
        · -- m = 1: T has 3 elements and 1 incomparable pair {a, b} + third element z comparable to both!
          have hne_inc : incPairs.Nonempty := Finset.card_pos.mp (by omega)
          rcases hne_inc with ⟨⟨a, b⟩, hab_mem⟩
          rcases Finset.mem_filter.mp hab_mem with ⟨habT, hab⟩
          rcases Finset.mem_product.mp habT with ⟨haT, hbT⟩
          have hcard_rem : ((T.erase a).erase b).card = 1 := by
            have hb_ea : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.1.symm, hbT⟩
            rw [Finset.card_erase_of_mem hb_ea, Finset.card_erase_of_mem haT, hT_eq_D]
          rcases Finset.card_eq_one.mp hcard_rem with ⟨z, hz_eq⟩
          have hz_mem : z ∈ (T.erase a).erase b := by rw [hz_eq]; simp
          have hzb : z ≠ b := (Finset.mem_erase.mp hz_mem).1
          have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_mem)).1
          have hzT : z ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
          have hT_triple : T = {a, b, z} := by
            ext v
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hv
              by_cases hva : v = a
              · exact Or.inl hva
              · by_cases hvb : v = b
                · exact Or.inr (Or.inl hvb)
                · have hv_rem : v ∈ (T.erase a).erase b :=
                    Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
                  rw [hz_eq, Finset.mem_singleton] at hv_rem
                  exact Or.inr (Or.inr hv_rem)
            · rintro (rfl | rfl | rfl) <;> assumption
          -- Show z is comparable to both a and b (else incPairs.card ≥ 4 > 2).
          have hpair_sub : ({(a, b), (b, a)} : Finset (V × V)) ⊆ incPairs := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haT, hbT⟩, hab⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbT, haT⟩, P.incomp_symm hab⟩
          have hpair_card : ({(a, b), (b, a)} : Finset (V × V)).card = 2 :=
            Finset.card_pair (fun h => hab.1 (congrArg Prod.fst h))
          have hinc_eq : incPairs = {(a, b), (b, a)} :=
            (Finset.eq_of_subset_of_card_le hpair_sub (by rw [hm_eq, hpair_card])).symm
          have hnot_az : ¬ P.incomp a z := fun h => by
            have hmem : (a, z) ∈ incPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haT, hzT⟩, h⟩
            rw [hinc_eq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, h1⟩ | ⟨h1, _⟩
            · exact hzb h1
            · exact hab.1 h1
          have hnot_bz : ¬ P.incomp b z := fun h => by
            have hmem : (b, z) ∈ incPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbT, hzT⟩, h⟩
            rw [hinc_eq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨h1, _⟩ | ⟨_, h1⟩
            · exact hab.1 h1.symm
            · exact hza h1
          rcases P.lt_or_gt_or_incomp_of_ne hza.symm with haz | hza_lt | hinc
          · rcases P.lt_or_gt_or_incomp_of_ne hzb.symm with hbz | hzb_lt | hinc'
            · exact extCount_le_42_of_A2_ordSum_one P hdeg T a b z hT_triple hab haz hbz
                uStar huStar_not (fun t ht => (Finset.mem_filter.mp (hT_sub ht)).2) huStar_comp
            · exact False.elim (hab.2.1 (P.lt_trans haz hzb_lt))
            · exact False.elim (hnot_bz hinc')
          · rcases P.lt_or_gt_or_incomp_of_ne hzb.symm with hbz | hzb_lt | hinc'
            · exact False.elim (hab.2.2 (P.lt_trans hbz hza_lt))
            · -- Dual case: z < a and z < b -> apply extCount_le_42_of_A2_ordSum_one to P.dual!
              have hdual := extCount_le_42_of_A2_ordSum_one P.dual
                (fun v => by rw [incompDeg_dual]; exact hdeg v) T a b z hT_triple
                ⟨hab.1, hab.2.2, hab.2.1⟩ hza_lt hzb_lt uStar huStar_not
                (fun t ht => let hi := (Finset.mem_filter.mp (hT_sub ht)).2; ⟨hi.1, hi.2.2, hi.2.1⟩)
                (fun u hu hne hinc => huStar_comp u hu hne ⟨hinc.1, hinc.2.2, hinc.2.1⟩)
              have hsub_dual : (P.subposet (fun v => v ∉ T)).dual = P.dual.subposet (fun v => v ∉ T) := by
                cases P; rfl
              rw [extCount_dual, ← hsub_dual, extCount_dual] at hdual
              exact hdual
            · exact False.elim (hnot_bz hinc')
          · exact False.elim (hnot_az hinc)
        · -- m = 2: K(3, 2) = 36 ≤ 42
          have hk32 : karamataBound 3 2 ≤ 42 := by unfold karamataBound; norm_num
          exact le_trans hkar (Nat.mul_le_mul_right _ hk32)
        · -- m = 3: K(3, 3) = 27 ≤ 42
          have hk33 : karamataBound 3 3 ≤ 42 := by unfold karamataBound; norm_num
          exact le_trans hkar (Nat.mul_le_mul_right _ hk33)
      · -- D ≥ 4: min (karamataBound D m) (turanChainBound D m) ≤ sDagger D directly from def!
        have hmin_le : min (karamataBound D m) (turanChainBound D m) ≤ sDagger D := by
          unfold sDagger
          have hnot2 : ¬ D ≤ 2 := by omega
          simp only [hnot2, hD3, ↓reduceIte]
          refine le_trans ?_ (le_max_right _ _)
          exact Finset.le_sup (f := fun k => min (karamataBound D k) (turanChainBound D k))
            (Finset.mem_range.mpr (by omega))
        have hboth : extCount P ≤
            min (karamataBound D m) (turanChainBound D m) * extCount (P.subposet (fun z => z ∉ T)) := by
          rcases le_total (karamataBound D m) (turanChainBound D m) with h | h
          · rw [min_eq_left h]; exact hkar
          · rw [min_eq_right h]; exact htur
        exact le_trans hboth (Nat.mul_le_mul_right _ hmin_le)

/-- **Theorem 7(1) Full Finite-Poset Turán–Karamata–Chain Slot Bound (`turan_karamata_chain_slot_bound`)**:
For every finite poset $P$ with range $\pi(P) \le D$ ($D \ge 3$), incomparable $x \parallel_P y$,
and $w \in V$ with $\text{tripleBefore } P\, y\, w\, x > 0$:
1. $e(P) \le S^\dagger(D) \, \#\{\sigma \in \mathcal{E}(P) \mid \sigma(y) < \sigma(w) < \sigma(x)\}$;
2. $r_D^\dagger = \frac{1}{S^\dagger(D)} \le \frac{\#\{\sigma \mid \sigma(y) < \sigma(w) < \sigma(x)\}}{e(P)}$ in $\mathbb{Q}$. -/
theorem turan_karamata_chain_slot_bound
    {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hD : 3 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    {x y w : V} (hxy : P.incomp x y) (htriple : 0 < tripleBefore P y w x) :
    extCount P ≤ sDagger D * tripleBefore P y w x ∧
    rDagger D ≤ (tripleBefore P y w x : ℚ) / (extCount P : ℚ) := by
  rcases Finset.card_pos.mp htriple with ⟨σ₀, hσ₀⟩
  rcases Finset.mem_filter.mp hσ₀ with ⟨hσ₀_mem, hσ_yw, hσ_wx⟩
  have hσ₀_le := mem_linearExtensions.mp hσ₀_mem
  have hwy_ne : w ≠ y := fun h => ne_of_lt hσ_yw (congrArg σ₀ h.symm)
  have hwx_ne : w ≠ x := fun h => ne_of_lt hσ_wx (congrArg σ₀ h)
  have hnot_wy : ¬ P.lt w y := fun h => lt_asymm hσ_yw (hσ₀_le w y h)
  have hnot_xw : ¬ P.lt x w := fun h => lt_asymm hσ_wx (hσ₀_le x w h)
  let T := oneNbhdDeletionSet P x y w
  have hcompl := extCount_compl_oneNbhdDeletionSet_le_tripleBefore P hxy htriple
  have hex_pivot : ∃ uStar : V, uStar ∉ T ∧ T ⊆ incompNbhd P uStar := by
    dsimp only [T]
    unfold oneNbhdDeletionSet
    split_ifs with hyw hwx
    · refine ⟨x, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h1 | ⟨_, hinc⟩)
        · exact hwx_ne h1.symm
        · exact hinc.1 rfl
      · intro z hz
        rw [incompNbhd, Finset.mem_filter]
        refine ⟨Finset.mem_univ z, ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzf
        · exact ⟨hwx_ne.symm, hnot_xw, fun h => hxy.2.2 (P.lt_trans hyw h)⟩
        · exact P.incomp_symm (Finset.mem_filter.mp hzf).2.2
    · refine ⟨y, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h1 | ⟨_, hinc⟩)
        · exact hwy_ne h1.symm
        · exact hinc.1 rfl
      · intro z hz
        rw [incompNbhd, Finset.mem_filter]
        refine ⟨Finset.mem_univ z, ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hzf
        · exact ⟨hwy_ne.symm, hyw, hnot_wy⟩
        · exact P.incomp_symm (Finset.mem_filter.mp hzf).2.2
    · refine ⟨w, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h1 | h2 | ⟨_, hinc⟩ | ⟨_, hinc⟩)
        · exact hwx_ne h1
        · exact hwy_ne h2
        · exact hinc.1 rfl
        · exact hinc.1 rfl
      · intro z hz
        rw [incompNbhd, Finset.mem_filter]
        refine ⟨Finset.mem_univ z, ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact ⟨hwx_ne, hwx, hnot_xw⟩
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact ⟨hwy_ne, hnot_wy, hyw⟩
          · rcases Finset.mem_union.mp hz2 with hzu | hzv
            · exact P.incomp_symm (Finset.mem_filter.mp hzu).2.2
            · exact P.incomp_symm (Finset.mem_filter.mp hzv).2.2
  rcases hex_pivot with ⟨uStar, huStar_not, hT_sub⟩
  have hslot := extCount_le_sDagger_mul_compl P D hD hdeg T uStar huStar_not hT_sub
  have hnat : extCount P ≤ sDagger D * tripleBefore P y w x :=
    le_trans hslot (Nat.mul_le_mul_left _ hcompl)
  have hs_pos_nat : 0 < sDagger D := by
    unfold sDagger
    have hnot2 : ¬ D ≤ 2 := by omega
    simp only [hnot2, ↓reduceIte]
    split_ifs with h3
    · norm_num
    · have h1 : 0 < D * (D + 2) * (D + 1) ^ (D - 3) :=
        Nat.mul_pos (by nlinarith) (pow_pos (by omega) _)
      exact lt_of_lt_of_le h1 (le_max_left _ _)
  have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hs_pos : (0 : ℚ) < (sDagger D : ℚ) := Nat.cast_pos.mpr hs_pos_nat
  have hrat : rDagger D ≤ (tripleBefore P y w x : ℚ) / (extCount P : ℚ) := by
    unfold rDagger
    rw [div_le_div_iff₀ hs_pos he_pos, one_mul]
    have hq : (extCount P : ℚ) ≤ (sDagger D : ℚ) * (tripleBefore P y w x : ℚ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨hnat, hrat⟩


end TightenedSlotBoundSection

end PosetBalance
