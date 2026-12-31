/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.Basic

import Mathlib.Tactic

/-!
# Minimal-Element Displacement and One-Neighborhood Deletion

Pure-kernel formalization of the two finite-poset fiber engines (`min_incomparability_average`
and `one_neighborhood_deletion_bound`). Generated and checked by AI systems.

1. **Single-Vertex Gap-Slot Fiber Injection (`singleVertexFiberMap`, `extCount_le_incompDeg_succ_mul_deleteVertex`)**:
   Every $\sigma \in \mathcal{E}(P)$ satisfies $|D_P(t)| \le \sigma(t) \le |D_P(t)| + \pi_P(t)$,
   injecting $\mathcal{E}(P) \hookrightarrow \mathcal{E}(P \setminus \{t\}) \times \mathrm{Fin}(\pi_P(t) + 1)$
   and proving $e(P) \le (\pi_P(t) + 1) \, e(P \setminus \{t\})$.
2. **Lemma 2 (`min_incomparability_average`)**:
   For every finite poset $P$ with $|\min(P)| \ge 2$ and $\max_{w \in \min(P)} \pi_P(w) \le D$,
   every vertex $v_1 \in V$ (and in particular the minimum-height vertex $v_1 \in \min(P)$)
   satisfies $h(v_1) - 1 \ge \frac{|\min(P)| - 1}{D + 1} \ge \frac{1}{D + 1}$, with
   $|\min(P)| \ge 2$ proved whenever $|V| \ge 2$ and no vertex is comparable to all others.
3. **Lemma 3 (`allowedGapPairs`, `caseA_two_vertex_fiber_bound`, `one_neighborhood_deletion_bound`)**:
   For every finite poset $P$ with range $\pi(P) \le D$ ($D \ge 2$), incomparable $x \parallel_P y$,
   and $w \notin \{x, y\}$ with $\text{tripleBefore } P\, y\, w\, x > 0$, the one-neighborhood
   directional/split deletion set $T$ satisfies $|T| \le D$, $e(P[V \setminus T]) \le \#(y < w < x)$,
   and $e(P) \le D(D + 2)(D + 1)^{D - 2} \, e(P[V \setminus T]) \le D(D + 2)(D + 1)^{D - 2} \, \#(y < w < x)$.

Lemma numbers are those of the companion paper. The sections `Lemma11a` and `Lemma11b` keep the
numbers of an earlier draft (Lemmas 1.1a and 1.1b) and hold Lemma 2 and Lemma 3.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section PosetNeighborhoods

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Incomparability neighborhood $\Pi_P(x) = \{y \in V \mid x \parallel_P y\}$. -/
def incompNbhd (P : FinPoset V) (x : V) : Finset V :=
  Finset.univ.filter (P.incomp x)

/-- Incomparability degree $\pi_P(x) = |\Pi_P(x)|$. -/
def incompDeg (P : FinPoset V) (x : V) : ℕ :=
  (incompNbhd P x).card

/-- Strict lower set $D_P(x) = \{u \in V \mid u <_P x\}$. -/
def lowerSet (P : FinPoset V) (x : V) : Finset V :=
  Finset.univ.filter (fun u => P.lt u x)

/-- Strict upper set $U_P(x) = \{v \in V \mid x <_P v\}$. -/
def upperSet (P : FinPoset V) (x : V) : Finset V :=
  Finset.univ.filter (fun v => P.lt x v)

/-- Minimal elements $\min(P) = \{x \in V \mid \forall y,\, \neg(y <_P x)\}$. -/
def minElems (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun x => ∀ y : V, ¬ P.lt y x)

/-- Maximal elements $\max(P) = \{x \in V \mid \forall y,\, \neg(x <_P y)\}$. -/
def maxElems (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun x => ∀ y : V, ¬ P.lt x y)

/-- 0-indexed average rank $h(x) - 1 = \mathbb{E}_{\sigma \in \mathcal{E}(P)}[\sigma(x)] \in \mathbb{Q}$. -/
def avgRank0 (P : FinPoset V) (x : V) : ℚ :=
  (∑ σ ∈ linearExtensions P, ((σ x).val : ℚ)) / (extCount P : ℚ)

/-- 1-indexed average height $h(x) = 1 + \text{avgRank0 } P\, x \in \mathbb{Q}$. -/
def avgHeight (P : FinPoset V) (x : V) : ℚ :=
  1 + avgRank0 P x

@[simp]
theorem incompDeg_dual (P : FinPoset V) (x : V) :
    incompDeg P.dual x = incompDeg P x := by
  unfold incompDeg incompNbhd
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, FinPoset.incomp, FinPoset.dual_lt]
  tauto

theorem incompDeg_subposet_le (P : FinPoset V) (p : V → Prop) [DecidablePred p]
    (x : {v : V // p v}) : incompDeg (P.subposet p) x ≤ incompDeg P x.val := by
  unfold incompDeg incompNbhd
  refine Finset.card_le_card_of_injOn Subtype.val
    (fun y hy => by
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, fun h => hy.2.1 (Subtype.ext h), hy.2.2.1, hy.2.2.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)

theorem incompDeg_deleteVertex_le_pred (P : FinPoset V) {t y : V}
    (hty : P.incomp t y) :
    incompDeg (P.deleteVertex t) ⟨y, hty.1.symm⟩ + 1 ≤ incompDeg P y := by
  have ht_mem : t ∈ incompNbhd P y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t, P.incomp_symm hty⟩
  have hsub : (incompNbhd (P.deleteVertex t) ⟨y, hty.1.symm⟩).image Subtype.val ⊆
      (incompNbhd P y).erase t := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    rw [incompNbhd, Finset.mem_filter] at hu
    refine Finset.mem_erase.mpr ⟨u.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨fun h => hu.2.1 (Subtype.ext h), hu.2.2.1, hu.2.2.2⟩
  have hcard_img : ((incompNbhd (P.deleteVertex t) ⟨y, hty.1.symm⟩).image Subtype.val).card =
      incompDeg (P.deleteVertex t) ⟨y, hty.1.symm⟩ :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hle := Finset.card_le_card hsub
  rw [hcard_img, Finset.card_erase_of_mem ht_mem] at hle
  have hpos : 1 ≤ (incompNbhd P y).card := Finset.card_pos.mpr ⟨t, ht_mem⟩
  unfold incompDeg at *
  omega

end PosetNeighborhoods

section SingleVertexFiber

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem card_before_eq_val {n : ℕ} (σ : V ≃ Fin n) (t : V) :
    (Finset.univ.filter (fun u : V => σ u < σ t)).card = (σ t).val := by
  rw [← Finset.card_range (σ t).val]
  refine Finset.card_bij
    (fun u _ => (σ u).val)
    (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (fun u₁ _ u₂ _ h => σ.injective (Fin.ext h))
    (fun k hk => by
      have hlt : k < (σ t).val := Finset.mem_range.mp hk
      let fk : Fin n := ⟨k, lt_trans hlt (σ t).isLt⟩
      refine ⟨σ.symm fk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [Equiv.apply_symm_apply]
        exact hlt
      · simp [fk])

omit [DecidableEq V] in
theorem lowerSet_card_le_rank (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    (lowerSet P t).card ≤ (σ.val t).val := by
  rw [← card_before_eq_val σ.val t]
  apply Finset.card_le_card
  intro u hu
  rw [lowerSet, Finset.mem_filter] at hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, σ.property u t hu.2⟩

theorem rank_le_lowerSet_add_incompDeg (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    (σ.val t).val ≤ (lowerSet P t).card + incompDeg P t := by
  rw [← card_before_eq_val σ.val t]
  have hdisj : Disjoint (lowerSet P t) (incompNbhd P t) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rw [lowerSet, Finset.mem_filter] at h1
    rw [incompNbhd, Finset.mem_filter] at h2
    exact h2.2.2.2 h1.2
  have hsub : Finset.univ.filter (fun u : V => σ.val u < σ.val t) ⊆
      lowerSet P t ∪ incompNbhd P t := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hne : t ≠ u := fun h => ne_of_lt hu.2 (congrArg σ.val h.symm)
    have hnot_tu : ¬ P.lt t u := fun htu => lt_asymm hu.2 (σ.property t u htu)
    by_cases hut : P.lt u t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hut⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne, hnot_tu, hut⟩)
  calc (Finset.univ.filter (fun u : V => σ.val u < σ.val t)).card
      ≤ (lowerSet P t ∪ incompNbhd P t).card := Finset.card_le_card hsub
    _ = (lowerSet P t).card + incompDeg P t := Finset.card_union_of_disjoint hdisj

theorem gapSlot_lt (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    (σ.val t).val - (lowerSet P t).card < incompDeg P t + 1 := by
  have := rank_le_lowerSet_add_incompDeg P t σ
  omega

/-- Incomparability-offset slot $(\sigma(t) - |D_P(t)|) \in \{0, \dots, \pi_P(t)\}$. -/
def gapSlot (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    Fin (incompDeg P t + 1) :=
  ⟨(σ.val t).val - (lowerSet P t).card, gapSlot_lt P t σ⟩

/-- Genuine single-vertex deletion fiber map
$\mathcal{E}(P) \to \mathcal{E}(P \setminus \{t\}) \times \mathrm{Fin}(\pi_P(t) + 1)$. -/
def singleVertexFiberMap (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    LinearExtension (P.deleteVertex t) × Fin (incompDeg P t + 1) :=
  (restrictLinearExt P t σ, gapSlot P t σ)

theorem singleVertexFiberMap_injective (P : FinPoset V) (t : V) :
    Function.Injective (singleVertexFiberMap P t) := by
  intro σ₁ σ₂ heq
  rcases Prod.mk.inj heq with ⟨hrest, hgap⟩
  have hl1 := lowerSet_card_le_rank P t σ₁
  have hl2 := lowerSet_card_le_rank P t σ₂
  have hgap_val : (σ₁.val t).val - (lowerSet P t).card =
      (σ₂.val t).val - (lowerSet P t).card := congrArg Fin.val hgap
  have ht_val : (σ₁.val t).val = (σ₂.val t).val := by omega
  have hcard : Fintype.card V = Fintype.card {u : V // u ≠ t} + 1 :=
    (card_deleteVertex_add_one t).symm
  let σ₁' := σ₁.val.trans (finCongr hcard)
  let σ₂' := σ₂.val.trans (finCongr hcard)
  have hr_eq : restrictEquivAt t σ₁' = restrictEquivAt t σ₂' := congrArg Subtype.val hrest
  have ht_eq : σ₁' t = σ₂' t := Fin.ext ht_val
  have hins : insertEquivAt t (restrictEquivAt t σ₁') (σ₁' t) =
      insertEquivAt t (restrictEquivAt t σ₂') (σ₂' t) := by rw [hr_eq, ht_eq]
  rw [insertEquivAt_restrictEquivAt, insertEquivAt_restrictEquivAt] at hins
  ext v : 2
  have hv := congrArg (fun τ => (τ v).val) hins
  exact Fin.ext (by simpa [σ₁', σ₂'] using hv)

/-- **Single-Vertex Deletion Bound**: $e(P) \le (\pi_P(t) + 1) \, e(P \setminus \{t\})$. -/
theorem extCount_le_incompDeg_succ_mul_deleteVertex (P : FinPoset V) (t : V) :
    extCount P ≤ (incompDeg P t + 1) * extCount (P.deleteVertex t) := by
  rw [mul_comm, ← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount]
  calc Fintype.card (LinearExtension P)
      ≤ Fintype.card (LinearExtension (P.deleteVertex t) × Fin (incompDeg P t + 1)) :=
        Fintype.card_le_of_injective (singleVertexFiberMap P t)
          (singleVertexFiberMap_injective P t)
    _ = Fintype.card (LinearExtension (P.deleteVertex t)) * (incompDeg P t + 1) := by
        rw [Fintype.card_prod, Fintype.card_fin]

/-- Iterating single-vertex deletion over any subset $T \subseteq V$ of vertices with
$\pi_P(t) \le D$ yields $e(P) \le (D + 1)^{|T|} e(P[V \setminus T])$. -/
theorem extCount_le_pow_subposet_compl (P : FinPoset V) (D : ℕ) (T : Finset V)
    (hdeg : ∀ t ∈ T, incompDeg P t ≤ D) :
    extCount P ≤ (D + 1) ^ T.card * extCount (P.subposet (fun x => x ∉ T)) := by
  suffices ∀ (k : ℕ) (W : Type u) [Fintype W] [DecidableEq W]
      (Q : FinPoset W) (S : Finset W),
      S.card = k → (∀ t ∈ S, incompDeg Q t ≤ D) →
      extCount Q ≤ (D + 1) ^ k * extCount (Q.subposet (fun x => x ∉ S)) by
    exact this T.card V P T rfl hdeg
  intro k
  induction k with
  | zero =>
    intro W _ _ Q S hk _
    have hSe : S = ∅ := Finset.card_eq_zero.mp hk
    subst hSe
    simp only [pow_zero, one_mul]
    let eAll : {x : W // x ∉ (∅ : Finset W)} ≃ W :=
      { toFun := Subtype.val
        invFun := fun w => ⟨w, Finset.notMem_empty w⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcongr : (Q.subposet (fun x => x ∉ (∅ : Finset W))).equivCongr eAll = Q := by
      cases Q; rfl
    rw [← extCount_equivCongr eAll (Q.subposet (fun x => x ∉ (∅ : Finset W))), hcongr]
  | succ m ih =>
    intro W _ _ Q S hk hdegS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨t, htS⟩
    have ht_deg : incompDeg Q t ≤ D := hdegS t htS
    let S' : Finset {u : W // u ≠ t} :=
      Finset.univ.filter (fun u => u.val ∈ S.erase t)
    have hcardS' : S'.card = m := by
      have heq : S'.image Subtype.val = S.erase t := by
        ext z
        simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · rintro ⟨hzt, hzS⟩; exact ⟨⟨z, hzt⟩, ⟨hzt, hzS⟩, rfl⟩
      rw [← Finset.card_image_of_injective S' Subtype.val_injective, heq,
        Finset.card_erase_of_mem htS]
      omega
    have hdegS' : ∀ u ∈ S', incompDeg (Q.deleteVertex t) u ≤ D := by
      intro u hu
      have huS : u.val ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).2
      exact le_trans (incompDeg_subposet_le Q (fun x => x ≠ t) u) (hdegS u.val huS)
    have hih := ih {u : W // u ≠ t} (Q.deleteVertex t) S' hcardS' hdegS'
    let eSub : {u : {u : W // u ≠ t} // u ∉ S'} ≃ {x : W // x ∉ S} :=
      { toFun := fun z => ⟨z.val.val, by
          intro hzS
          exact z.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_erase.mpr ⟨z.val.property, hzS⟩⟩)⟩
        invFun := fun x => ⟨⟨x.val, fun hxt => x.property (hxt ▸ htS)⟩, by
          intro hmem
          exact x.property (Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcongr : ((Q.deleteVertex t).subposet (fun u => u ∉ S')).equivCongr eSub =
        Q.subposet (fun x => x ∉ S) := by
      cases Q; rfl
    have heq_sub : extCount ((Q.deleteVertex t).subposet (fun u => u ∉ S')) =
        extCount (Q.subposet (fun x => x ∉ S)) := by
      rw [← hcongr, extCount_equivCongr]
    calc extCount Q
        ≤ (incompDeg Q t + 1) * extCount (Q.deleteVertex t) :=
          extCount_le_incompDeg_succ_mul_deleteVertex Q t
      _ ≤ (D + 1) * ((D + 1) ^ m * extCount (Q.subposet (fun x => x ∉ S))) := by
          rw [heq_sub] at hih
          exact Nat.mul_le_mul (Nat.succ_le_succ ht_deg) hih
      _ = (D + 1) ^ (m + 1) * extCount (Q.subposet (fun x => x ∉ S)) := by
          rw [pow_succ]; ring

end SingleVertexFiber

section Lemma11a

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Number of linear extensions of $P$ placing $w$ in slot `0` ($f(w) = 1$). -/
def firstSlotCount (P : FinPoset V) (w : V) : ℕ :=
  ((linearExtensions P).filter (fun σ => (σ w).val = 0)).card

/-- Every minimal element $w \in \min(P)$ can be placed first before any linear extension of
$P \setminus \{w\}$, giving `firstSlotCount P w = extCount (P.deleteVertex w)`. -/
theorem firstSlotCount_eq_extCount_deleteVertex (P : FinPoset V) {w : V}
    (hw : w ∈ minElems P) :
    firstSlotCount P w = extCount (P.deleteVertex w) := by
  have hw_min : ∀ y : V, ¬ P.lt y w := (Finset.mem_filter.mp hw).2
  have hcard : Fintype.card {u : V // u ≠ w} + 1 = Fintype.card V :=
    card_deleteVertex_add_one w
  let p0 : Fin (Fintype.card {u : V // u ≠ w} + 1) := ⟨0, Nat.succ_pos _⟩
  unfold firstSlotCount extCount
  symm
  refine Finset.card_bij
    (fun τ _ => (insertEquivAt w τ p0).trans (finCongr hcard))
    (fun τ hτ => by
      have hτ_le := mem_linearExtensions.mp hτ
      refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => ?_, ?_⟩
      · change insertEquivAt w τ p0 a < insertEquivAt w τ p0 b
        have hbw : b ≠ w := fun h => hw_min a (h ▸ hab)
        by_cases haw : a = w
        · subst haw
          have h1 : insertEquivAt a τ p0 a = p0 := by simp [insertEquivAt]
          have h2 : insertEquivAt a τ p0 b = p0.succAbove (τ ⟨b, hbw⟩) := by
            simp [insertEquivAt, hbw]
          rw [h1, h2, Fin.succAbove_of_le_castSucc p0 _ (Fin.zero_le _)]
          exact Fin.succ_pos _
        · have h1 : insertEquivAt w τ p0 a = p0.succAbove (τ ⟨a, haw⟩) := by
            simp [insertEquivAt, haw]
          have h2 : insertEquivAt w τ p0 b = p0.succAbove (τ ⟨b, hbw⟩) := by
            simp [insertEquivAt, hbw]
          rw [h1, h2]
          exact Fin.succAbove_lt_succAbove_iff.mpr (hτ_le ⟨a, haw⟩ ⟨b, hbw⟩ hab)
      · simp [insertEquivAt, p0])
    (fun τ₁ _ τ₂ _ heq => by
      ext u : 2
      have hu : u.val ≠ w := u.property
      have h1 := congrArg (fun σ => (σ u.val).val) heq
      have ha : ((insertEquivAt w τ₁ p0).trans (finCongr hcard) u.val).val =
          (p0.succAbove (τ₁ u)).val := by
        simp [insertEquivAt, hu]
      have hb : ((insertEquivAt w τ₂ p0).trans (finCongr hcard) u.val).val =
          (p0.succAbove (τ₂ u)).val := by
        simp [insertEquivAt, hu]
      rw [ha, hb, Fin.succAbove_of_le_castSucc p0 _ (Fin.zero_le _),
        Fin.succAbove_of_le_castSucc p0 _ (Fin.zero_le _)] at h1
      simp only [Fin.val_succ] at h1
      omega)
    (fun σ hσ => by
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hσ0⟩
      let σ' := σ.trans (finCongr hcard.symm)
      have hσ'w : σ' w = p0 := Fin.ext hσ0
      refine ⟨restrictEquivAt w σ', mem_linearExtensions.mpr ?_, ?_⟩
      · intro a b hab
        have hlt : σ' a.val < σ' b.val := (mem_linearExtensions.mp hσ_mem) a.val b.val hab
        exact compressFin_strictMono (σ' w) (σ' a.val) (σ' b.val)
          (fun h => a.property (σ'.injective h))
          (fun h => b.property (σ'.injective h)) hlt
      · have hins := insertEquivAt_restrictEquivAt w σ'
        rw [hσ'w] at hins
        ext v : 2
        have hv := congrArg (fun ρ => (ρ v).val) hins
        simpa [σ'] using hv)

theorem extCount_le_incompDeg_succ_mul_firstSlotCount (P : FinPoset V) {w : V}
    (hw : w ∈ minElems P) :
    extCount P ≤ (incompDeg P w + 1) * firstSlotCount P w := by
  rw [firstSlotCount_eq_extCount_deleteVertex P hw]
  exact extCount_le_incompDeg_succ_mul_deleteVertex P w

theorem sum_firstSlotCount_le_sum_rank0 (P : FinPoset V) (v₁ : V) :
    ∑ w ∈ (minElems P).erase v₁, firstSlotCount P w ≤
      ∑ σ ∈ linearExtensions P, (σ v₁).val := by
  unfold firstSlotCount
  rw [← Finset.card_biUnion]
  · calc (((minElems P).erase v₁).biUnion
            (fun w => (linearExtensions P).filter (fun σ => (σ w).val = 0))).card
        ≤ ((linearExtensions P).filter (fun σ => 1 ≤ (σ v₁).val)).card := by
          apply Finset.card_le_card
          intro σ hσ
          rcases Finset.mem_biUnion.mp hσ with ⟨w, hw, hσw⟩
          have hw_ne : w ≠ v₁ := (Finset.mem_erase.mp hw).1
          rcases Finset.mem_filter.mp hσw with ⟨hσ_mem, hw0⟩
          refine Finset.mem_filter.mpr ⟨hσ_mem, ?_⟩
          by_contra hlt1
          have hv0 : (σ v₁).val = 0 := by omega
          exact hw_ne (σ.injective (Fin.ext (hw0.trans hv0.symm)))
      _ = ∑ _σ ∈ (linearExtensions P).filter (fun σ => 1 ≤ (σ v₁).val), 1 := by simp
      _ ≤ ∑ σ ∈ (linearExtensions P).filter (fun σ => 1 ≤ (σ v₁).val), (σ v₁).val :=
          Finset.sum_le_sum fun σ hσ => (Finset.mem_filter.mp hσ).2
      _ ≤ ∑ σ ∈ linearExtensions P, (σ v₁).val :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · intro w₁ _ w₂ _ h12
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h12 (σ.injective (Fin.ext (h1.2.trans h2.2.symm)))

omit [Fintype V] [DecidableEq V] in
/-- Every nonempty finite subset $S \subseteq V$ contains a $P$-minimal element of $S$. -/
theorem exists_min_in_finset (P : FinPoset V) (S : Finset V) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ P.lt y m := by
  let deg (x : V) : ℕ := (S.filter (fun y => P.lt y x)).card
  have himg : (S.image deg).Nonempty := hne.image deg
  let kMin := (S.image deg).min' himg
  rcases Finset.mem_image.mp (Finset.min'_mem (S.image deg) himg) with ⟨m, hmS, hdeg_m⟩
  refine ⟨m, hmS, fun y hyS hlt => ?_⟩
  have hsub : S.filter (fun z => P.lt z y) ⊂ S.filter (fun z => P.lt z m) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, P.lt_trans hz.2 hlt⟩
    · have hym : y ∈ S.filter (fun z => P.lt z m) := Finset.mem_filter.mpr ⟨hyS, hlt⟩
      rw [← heq, Finset.mem_filter] at hym
      exact P.lt_irrefl y hym.2
  have hlt_card : deg y < deg m := Finset.card_lt_card hsub
  have hle_min : kMin ≤ deg y := Finset.min'_le _ _ (Finset.mem_image_of_mem deg hyS)
  omega

/-- If $|V| \ge 2$ and every vertex has at least one incomparable partner ($\pi_P(v) \ge 1$,
which holds whenever the incomparability graph $G(P)$ is connected on $n \ge 2$), then
$|\min(P)| \ge 2$. -/
theorem card_minElems_ge_two_of_incompDeg_pos (P : FinPoset V)
    (hcard : 2 ≤ Fintype.card V) (hdeg : ∀ v : V, 1 ≤ incompDeg P v) :
    2 ≤ (minElems P).card := by
  have huniv : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  rcases exists_min_in_finset P Finset.univ huniv with ⟨m₁, _, hm₁⟩
  have hm₁_mem : m₁ ∈ minElems P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, fun y => hm₁ y (Finset.mem_univ y)⟩
  have hinc_ne : (incompNbhd P m₁).Nonempty := Finset.card_pos.mp (hdeg m₁)
  rcases hinc_ne with ⟨u, hu⟩
  have hu_inc : P.incomp m₁ u := (Finset.mem_filter.mp hu).2
  let downU := Finset.univ.filter (fun z : V => P.le z u)
  have hdown_ne : downU.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, P.le_refl u⟩⟩
  rcases exists_min_in_finset P downU hdown_ne with ⟨m₂, hm₂_down, hm₂_min⟩
  have hm₂_le_u : P.le m₂ u := (Finset.mem_filter.mp hm₂_down).2
  have hm₂_mem : m₂ ∈ minElems P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ m₂, fun y hym₂ => ?_⟩
    have hy_down : y ∈ downU :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, P.le_trans (P.le_of_lt hym₂) hm₂_le_u⟩
    exact hm₂_min y hy_down hym₂
  have hne12 : m₁ ≠ m₂ := by
    rintro rfl
    rcases P.le_iff_eq_or_lt.mp hm₂_le_u with rfl | hlt
    · exact hu_inc.1 rfl
    · exact hu_inc.2.1 hlt
  have hsub : ({m₁, m₂} : Finset V) ⊆ minElems P := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  calc 2 = ({m₁, m₂} : Finset V).card := (Finset.card_pair hne12).symm
    _ ≤ (minElems P).card := Finset.card_le_card hsub

/-- Any element minimizing `avgRank0 P` belongs to `minElems P`. -/
theorem mem_minElems_of_forall_avgRank0_le (P : FinPoset V) {v₁ : V}
    (hmin : ∀ u : V, avgRank0 P v₁ ≤ avgRank0 P u) : v₁ ∈ minElems P := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, fun u huv => ?_⟩
  have hpos_ext : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hsum_lt : (∑ σ ∈ linearExtensions P, ((σ u).val : ℚ)) <
      ∑ σ ∈ linearExtensions P, ((σ v₁).val : ℚ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (extCount_pos P))
    intro σ hσ
    exact Nat.cast_lt.mpr ((mem_linearExtensions.mp hσ) u v₁ huv)
  have hlt_avg : avgRank0 P u < avgRank0 P v₁ :=
    div_lt_div_of_pos_right hsum_lt hpos_ext
  exact not_lt_of_ge (hmin u) hlt_avg

/-- **Lemma 2 (`min_incomparability_average` — Exact Minimal-Element Displacement)**:
For every finite poset $P$ with $|\min(P)| \ge 2$ and $\max_{w \in \min(P)} \pi_P(w) \le D$,
every vertex $v_1 \in V$ satisfies
$h(v_1) - 1 = \text{avgRank0 } P\, v_1 \ge \frac{|\min(P)| - 1}{D + 1} \ge \frac{1}{D + 1}$. -/
theorem min_incomparability_average (P : FinPoset V) (D : ℕ)
    (hmin_card : 2 ≤ (minElems P).card)
    (hdeg : ∀ w ∈ minElems P, incompDeg P w ≤ D) (v₁ : V) :
    (((minElems P).card - 1 : ℕ) : ℚ) / (D + 1 : ℚ) ≤ avgRank0 P v₁ ∧
    (1 : ℚ) / (D + 1 : ℚ) ≤ avgRank0 P v₁ := by
  have herase_card : (minElems P).card - 1 ≤ ((minElems P).erase v₁).card := by
    by_cases hv : v₁ ∈ minElems P
    · rw [Finset.card_erase_of_mem hv]
    · rw [Finset.erase_eq_of_notMem hv]; omega
  have hmul_nat : ((minElems P).card - 1) * extCount P ≤
      (D + 1) * (∑ σ ∈ linearExtensions P, (σ v₁).val) := by
    calc ((minElems P).card - 1) * extCount P
        ≤ ((minElems P).erase v₁).card * extCount P :=
          Nat.mul_le_mul_right _ herase_card
      _ = ∑ _w ∈ (minElems P).erase v₁, extCount P := by simp
      _ ≤ ∑ w ∈ (minElems P).erase v₁, (D + 1) * firstSlotCount P w := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hw_min : w ∈ minElems P := Finset.mem_of_mem_erase hw
          exact le_trans (extCount_le_incompDeg_succ_mul_firstSlotCount P hw_min)
            (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hdeg w hw_min)))
      _ = (D + 1) * ∑ w ∈ (minElems P).erase v₁, firstSlotCount P w :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (D + 1) * ∑ σ ∈ linearExtensions P, (σ v₁).val :=
          Nat.mul_le_mul_left _ (sum_firstSlotCount_le_sum_rank0 P v₁)
  have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hd_pos : (0 : ℚ) < (D + 1 : ℚ) := by positivity
  have hq : (((minElems P).card - 1 : ℕ) : ℚ) * (extCount P : ℚ) ≤
      ((D + 1 : ℚ)) * (∑ σ ∈ linearExtensions P, ((σ v₁).val : ℚ)) := by
    exact_mod_cast hmul_nat
  have hmain : (((minElems P).card - 1 : ℕ) : ℚ) / (D + 1 : ℚ) ≤ avgRank0 P v₁ := by
    unfold avgRank0
    rw [div_le_div_iff₀ hd_pos he_pos]
    linarith
  have h1le : (1 : ℚ) ≤ (((minElems P).card - 1 : ℕ) : ℚ) := by
    have : 1 ≤ (minElems P).card - 1 := by omega
    exact_mod_cast this
  exact ⟨hmain, le_trans (div_le_div_of_nonneg_right h1le (le_of_lt hd_pos)) hmain⟩

end Lemma11a

section Lemma11b

/-- Allowed gap-slot pairs in `Fin (D + 1) × Fin (D + 1)` omitting the inverted extremal
slot pair `(D, 0)` where $y$ lies after $x$ and $w$ lies before $x$, violating $y <_P w$. -/
def allowedGapPairs (D : ℕ) : Finset (Fin (D + 1) × Fin (D + 1)) :=
  Finset.univ.erase (⟨D, Nat.lt_succ_self D⟩, ⟨0, Nat.succ_pos D⟩)

/-- Exact cardinality of `allowedGapPairs D`: $(D + 1)^2 - 1 = D(D + 2)$. -/
theorem card_allowedGapPairs (D : ℕ) :
    (allowedGapPairs D).card = D * (D + 2) := by
  unfold allowedGapPairs
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin]
  have hsq : (D + 1) * (D + 1) = D * (D + 2) + 1 := by ring
  rw [hsq]
  simp

/-- Total one-neighborhood deletion slot factor $D(D + 2)(D + 1)^{D - 2}$. -/
def totalSlotBound (D : ℕ) : ℕ :=
  D * (D + 2) * (D + 1) ^ (D - 2)

theorem pow_pred_le_totalSlotBound {D k : ℕ} (hD : 2 ≤ D) (hk : k ≤ D - 1) :
    (D + 1) ^ k ≤ totalSlotBound D := by
  have hk_split : (D + 1) ^ k ≤ (D + 1) ^ (D - 1) :=
    Nat.pow_le_pow_right (by omega) hk
  have hsplit : (D + 1) ^ (D - 1) = (D + 1) * (D + 1) ^ (D - 2) := by
    have heq : D - 1 = (D - 2) + 1 := by omega
    rw [heq, pow_succ, mul_comm]
  have hlin : D + 1 ≤ D * (D + 2) := by nlinarith
  unfold totalSlotBound
  calc (D + 1) ^ k ≤ (D + 1) ^ (D - 1) := hk_split
    _ = (D + 1) * (D + 1) ^ (D - 2) := hsplit
    _ ≤ D * (D + 2) * (D + 1) ^ (D - 2) := Nat.mul_le_mul_right _ hlin

/-- **Genuine Two-Vertex Gap-Slot Fiber Injection (Case A Core of Lemma 3)**:
In any finite poset $R$ with $x \parallel_R y$, $y <_R w$, $w \parallel_R x$,
$\pi_R(y) \le D$, $\pi_R(w) \le D$, and $\forall u \notin \{y, w\},\, u <_R w \implies u <_R x$,
peeling $y$ and $w$ maps $\mathcal{E}(R)$ injectively into
$\mathcal{E}(R \setminus \{y, w\}) \times \text{allowedGapPairs } D$, proving
$e(R) \le D(D + 2) \, e(R \setminus \{y, w\})$. -/
theorem caseA_two_vertex_fiber_bound {W : Type u} [Fintype W] [DecidableEq W]
    (R : FinPoset W) (D : ℕ) {x y w : W}
    (hxy : R.incomp x y) (hyw : R.lt y w) (hwx : R.incomp w x)
    (hdeg_y : incompDeg R y ≤ D) (hdeg_w : incompDeg R w ≤ D)
    (hu_lt_x : ∀ u : W, u ≠ y → u ≠ w → R.lt u w → R.lt u x) :
    extCount R ≤ D * (D + 2) * extCount (R.subposet (fun z => z ≠ y ∧ z ≠ w)) := by
  have hy_ne_w : y ≠ w := R.ne_of_lt hyw
  let R₁ := R.deleteVertex y
  let w₁ : {z : W // z ≠ y} := ⟨w, hy_ne_w.symm⟩
  let R₀ := R₁.deleteVertex w₁
  have hdeg_w₁ : incompDeg R₁ w₁ ≤ D :=
    le_trans (incompDeg_subposet_le R (fun z => z ≠ y) w₁) hdeg_w
  let Ux : Finset W := Finset.univ.filter (fun u => u ≠ y ∧ u ≠ w ∧ R.lt u x)
  have hL1_le : (lowerSet R₁ w₁).card ≤ Ux.card := by
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun u hu => ?_)
      (fun _ _ _ _ h => Subtype.ext h)
    rw [Finset.mem_coe, lowerSet, Finset.mem_filter] at hu
    have hu_ne_w : u.val ≠ w := R.ne_of_lt hu.2
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property, hu_ne_w,
      hu_lt_x u.val u.property hu_ne_w hu.2⟩
  have hL2_sub : lowerSet R y ⊆ Ux := by
    intro u hu
    rw [lowerSet, Finset.mem_filter] at hu
    have hu_ne_y : u ≠ y := R.ne_of_lt hu.2
    have huw : R.lt u w := R.lt_trans hu.2 hyw
    have hu_ne_w : u ≠ w := R.ne_of_lt huw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_ne_y, hu_ne_w,
      hu_lt_x u hu_ne_y hu_ne_w huw⟩
  have hUx_le_L2_add_D : Ux.card + 1 ≤ (lowerSet R y).card + D := by
    let S : Finset W := insert x (Ux \ lowerSet R y)
    have hx_not_Ux : x ∉ Ux := fun hxU =>
      R.lt_irrefl x (Finset.mem_filter.mp hxU).2.2.2
    have hx_not_sdiff : x ∉ Ux \ lowerSet R y := fun h => hx_not_Ux (Finset.sdiff_subset h)
    have hS_card : (lowerSet R y).card + S.card = Ux.card + 1 := by
      have hsdiff := Finset.card_sdiff_add_card_eq_card hL2_sub
      have hins : S.card = (Ux \ lowerSet R y).card + 1 :=
        Finset.card_insert_of_notMem hx_not_sdiff
      omega
    have hS_sub_inc : S ⊆ incompNbhd R y := by
      intro z hz
      rw [incompNbhd, Finset.mem_filter]
      refine ⟨Finset.mem_univ z, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact R.incomp_symm hxy
      · rcases Finset.mem_sdiff.mp hzs with ⟨hzU, hz_not_ly⟩
        rcases (Finset.mem_filter.mp hzU).2 with ⟨hz_ney, _, hzx⟩
        rw [lowerSet, Finset.mem_filter] at hz_not_ly
        have hnot_zy : ¬ R.lt z y := fun h => hz_not_ly ⟨Finset.mem_univ z, h⟩
        have hnot_yz : ¬ R.lt y z := fun hyz => hxy.2.2 (R.lt_trans hyz hzx)
        exact ⟨hz_ney.symm, hnot_yz, hnot_zy⟩
    have hS_le : S.card ≤ D := le_trans (Finset.card_le_card hS_sub_inc) hdeg_y
    omega
  let pairFn (σ : LinearExtension R) :
      LinearExtension R₀ × {p : Fin (D + 1) × Fin (D + 1) // p ∈ allowedGapPairs D} :=
    let σ₁ := restrictLinearExt R y σ
    let σ₀ := restrictLinearExt R₁ w₁ σ₁
    let sy := gapSlot R y σ
    let sw := gapSlot R₁ w₁ σ₁
    let py : Fin (D + 1) := ⟨sy.val, lt_of_lt_of_le sy.isLt (Nat.succ_le_succ hdeg_y)⟩
    let pw : Fin (D + 1) := ⟨sw.val, lt_of_lt_of_le sw.isLt (Nat.succ_le_succ hdeg_w₁)⟩
    ⟨σ₀, ⟨(py, pw), by
      rw [allowedGapPairs, Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro hbad
      have hpy : py.val = D := congrArg (fun p => p.1.val) hbad
      have hpw : pw.val = 0 := congrArg (fun p => p.2.val) hbad
      have hl_y := lowerSet_card_le_rank R y σ
      have hy_val : (σ.val y).val = (lowerSet R y).card + D := by
        have : (σ.val y).val - (lowerSet R y).card = D := hpy
        omega
      have hl_w := lowerSet_card_le_rank R₁ w₁ σ₁
      have hσ₁w_val : (σ₁.val w₁).val = (lowerSet R₁ w₁).card := by
        have : (σ₁.val w₁).val - (lowerSet R₁ w₁).card = 0 := hpw
        omega
      have hy_lt_w : (σ.val y).val < (σ.val w).val := σ.property y w hyw
      have hcardW : Fintype.card W = Fintype.card {z : W // z ≠ y} + 1 :=
        (card_deleteVertex_add_one y).symm
      let σ' := σ.val.trans (finCongr hcardW)
      have hlt' : ¬ (σ' w).val < (σ' y).val := by
        change ¬ (σ.val w).val < (σ.val y).val
        omega
      have hcomp_val : (σ₁.val w₁).val = (σ.val w).val - 1 := by
        have hn : ¬ σ.val w < σ.val y := not_lt_of_gt hy_lt_w
        change (compressFin (σ' y) (σ' w) (fun h => hy_ne_w.symm (σ'.injective h))).val =
          (σ.val w).val - 1
        simp [compressFin, σ', hn]
      omega⟩⟩
  have hinj : Function.Injective pairFn := by
    intro σa σb heq
    rcases Prod.mk.inj heq with ⟨hσ₀, hp⟩
    have hp_val := Subtype.ext_iff.mp hp
    have hsy : gapSlot R y σa = gapSlot R y σb :=
      Fin.ext (congrArg (fun p => p.1.val) hp_val)
    have hsw : gapSlot R₁ w₁ (restrictLinearExt R y σa) =
        gapSlot R₁ w₁ (restrictLinearExt R y σb) :=
      Fin.ext (congrArg (fun p => p.2.val) hp_val)
    have hσ₁ : restrictLinearExt R y σa = restrictLinearExt R y σb :=
      singleVertexFiberMap_injective R₁ w₁ (Prod.ext hσ₀ hsw)
    exact singleVertexFiberMap_injective R y (Prod.ext hσ₁ hsy)
  let eR0 : {u : {z : W // z ≠ y} // u ≠ w₁} ≃ {z : W // z ≠ y ∧ z ≠ w} :=
    { toFun := fun u => ⟨u.val.val, u.val.property, fun h => u.property (Subtype.ext h)⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, fun h => z.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcongr : R₀.equivCongr eR0 = R.subposet (fun z => z ≠ y ∧ z ≠ w) := by
    cases R; rfl
  have hext_R0 : extCount R₀ = extCount (R.subposet (fun z => z ≠ y ∧ z ≠ w)) := by
    rw [← hcongr, extCount_equivCongr]
  rw [mul_comm (D * (D + 2)), ← hext_R0, ← card_allowedGapPairs D,
    ← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount]
  calc Fintype.card (LinearExtension R)
      ≤ Fintype.card (LinearExtension R₀ ×
          {p : Fin (D + 1) × Fin (D + 1) // p ∈ allowedGapPairs D}) :=
        Fintype.card_le_of_injective pairFn hinj
    _ = Fintype.card (LinearExtension R₀) * (allowedGapPairs D).card := by
        rw [Fintype.card_prod, Fintype.card_coe]

/-- Case-B dual of `caseA_two_vertex_fiber_bound`: under $R^{\mathrm{op}}$, $(x, y, w)$ with
$w <_R x$ and $y \parallel_R w$ maps to Case A on $(y, x, w)$, giving
$e(R) \le D(D + 2) \, e(R \setminus \{x, w\})$. -/
theorem caseB_two_vertex_fiber_bound {W : Type u} [Fintype W] [DecidableEq W]
    (R : FinPoset W) (D : ℕ) {x y w : W}
    (hxy : R.incomp x y) (hwx : R.lt w x) (hyw : R.incomp y w)
    (hdeg_x : incompDeg R x ≤ D) (hdeg_w : incompDeg R w ≤ D)
    (hv_gt_y : ∀ v : W, v ≠ x → v ≠ w → R.lt w v → R.lt y v) :
    extCount R ≤ D * (D + 2) * extCount (R.subposet (fun z => z ≠ x ∧ z ≠ w)) := by
  have hyx_op : R.dual.incomp y x := ⟨hxy.1.symm, hxy.2.1, hxy.2.2⟩
  have hwx_op : R.dual.lt x w := hwx
  have hwy_op : R.dual.incomp w y := ⟨hyw.1.symm, hyw.2.1, hyw.2.2⟩
  have hdeg_x_op : incompDeg R.dual x ≤ D := by simpa using hdeg_x
  have hdeg_w_op : incompDeg R.dual w ≤ D := by simpa using hdeg_w
  have hdual := caseA_two_vertex_fiber_bound R.dual D hyx_op hwx_op hwy_op
    hdeg_x_op hdeg_w_op (fun v hvx hvw hwv => hv_gt_y v hvx hvw hwv)
  have hsub_dual : (R.subposet (fun z => z ≠ x ∧ z ≠ w)).dual =
      R.dual.subposet (fun z => z ≠ x ∧ z ≠ w) := by
    cases R; rfl
  rw [extCount_dual, ← hsub_dual, extCount_dual] at hdual
  exact hdual

/-- One-neighborhood directional/split deletion set $T(P; x, y, w)$ of Lemma 3. -/
def oneNbhdDeletionSet {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (x y w : V) : Finset V :=
  if P.lt y w then
    insert w (Finset.univ.filter (fun u => P.lt u w ∧ P.incomp u x))
  else if P.lt w x then
    insert w (Finset.univ.filter (fun v => P.lt w v ∧ P.incomp v y))
  else
    insert x (insert y
      ((Finset.univ.filter (fun u => P.lt u y ∧ P.incomp u w)) ∪
       (Finset.univ.filter (fun v => P.lt x v ∧ P.incomp v w))))

/-- In all three branches of Lemma 3, $T(P; x, y, w)$ lies inside a **single**
incomparability neighborhood $\Pi_P(v)$ ($v \in \{x, y, w\}$), so $|T| \le D$. -/
theorem card_oneNbhdDeletionSet_le {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    {x y w : V} (hxy : P.incomp x y) (hwx_ne : w ≠ x) (hwy_ne : w ≠ y)
    (hnot_wy : ¬ P.lt w y) (hnot_xw : ¬ P.lt x w) :
    (oneNbhdDeletionSet P x y w).card ≤ D := by
  unfold oneNbhdDeletionSet
  split_ifs with hyw hwx
  · have hwx_inc : P.incomp x w :=
      ⟨hwx_ne.symm, hnot_xw, fun h => hxy.2.2 (P.lt_trans hyw h)⟩
    have hsub : insert w (Finset.univ.filter (fun u => P.lt u w ∧ P.incomp u x)) ⊆
        incompNbhd P x := by
      intro z hz
      rw [incompNbhd, Finset.mem_filter]
      refine ⟨Finset.mem_univ z, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzf
      · exact hwx_inc
      · exact P.incomp_symm (Finset.mem_filter.mp hzf).2.2
    exact le_trans (Finset.card_le_card hsub) (hdeg x)
  · have hyw_inc : P.incomp y w := ⟨hwy_ne.symm, hyw, hnot_wy⟩
    have hsub : insert w (Finset.univ.filter (fun v => P.lt w v ∧ P.incomp v y)) ⊆
        incompNbhd P y := by
      intro z hz
      rw [incompNbhd, Finset.mem_filter]
      refine ⟨Finset.mem_univ z, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzf
      · exact hyw_inc
      · exact P.incomp_symm (Finset.mem_filter.mp hzf).2.2
    exact le_trans (Finset.card_le_card hsub) (hdeg y)
  · have hwx_inc : P.incomp w x := ⟨hwx_ne, hwx, hnot_xw⟩
    have hwy_inc : P.incomp w y := ⟨hwy_ne, hnot_wy, hyw⟩
    have hsub : insert x (insert y
        ((Finset.univ.filter (fun u => P.lt u y ∧ P.incomp u w)) ∪
         (Finset.univ.filter (fun v => P.lt x v ∧ P.incomp v w)))) ⊆ incompNbhd P w := by
      intro z hz
      rw [incompNbhd, Finset.mem_filter]
      refine ⟨Finset.mem_univ z, ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hwx_inc
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hwy_inc
        · rcases Finset.mem_union.mp hz2 with hzu | hzv
          · exact P.incomp_symm (Finset.mem_filter.mp hzu).2.2
          · exact P.incomp_symm (Finset.mem_filter.mp hzv).2.2
    exact le_trans (Finset.card_le_card hsub) (hdeg w)

/-- **Induced-Complement Lower Bound ($e(P[V \setminus T]) \le \text{tripleBefore } P\, y\, w\, x$)**:
Forming $Q = (P + (y < w)) + (w < x)$, every pair $a, b \in V \setminus T$ satisfies
$a <_Q b \iff a <_P b$, so $e(P[V \setminus T]) = e(Q[V \setminus T]) \le e(Q) = \#(y < w < x)$. -/
theorem extCount_compl_oneNbhdDeletionSet_le_tripleBefore
    {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y w : V} (hxy : P.incomp x y)
    (htriple : 0 < tripleBefore P y w x) :
    extCount (P.subposet (fun z => z ∉ oneNbhdDeletionSet P x y w)) ≤
      tripleBefore P y w x := by
  rcases Finset.card_pos.mp htriple with ⟨σ₀, hσ₀⟩
  rcases Finset.mem_filter.mp hσ₀ with ⟨hσ₀_mem, hσ_yw, hσ_wx⟩
  have hσ₀_le := mem_linearExtensions.mp hσ₀_mem
  have hnot_le_wy : ¬ P.le w y := fun h => not_le_of_gt hσ_yw (hσ₀_le.mono_le h)
  let P₁ := P.addOrder y w hnot_le_wy
  have hσ₀_P₁ : IsLinearExtension P₁ σ₀ := by
    intro a b hab
    rcases (P.addOrder_lt y w hnot_le_wy a b).mp hab with hp | ⟨hay, hwb⟩
    · exact hσ₀_le a b hp
    · exact lt_of_le_of_lt (hσ₀_le.mono_le hay) (lt_of_lt_of_le hσ_yw (hσ₀_le.mono_le hwb))
  have hnot_le_xw : ¬ P₁.le x w := fun h => not_le_of_gt hσ_wx (hσ₀_P₁.mono_le h)
  let Q := P₁.addOrder w x hnot_le_xw
  have hextQ : extCount Q = tripleBefore P y w x := by
    unfold extCount tripleBefore
    congr 1
    ext σ
    simp only [mem_linearExtensions, Finset.mem_filter]
    constructor
    · intro hQ
      have hP : IsLinearExtension P σ :=
        fun a b hab => hQ a b (Or.inl (Or.inl hab))
      have hyw_σ : σ y < σ w :=
        hQ y w (Or.inl (Or.inr ⟨P.le_refl y, P.le_refl w⟩))
      have hwx_σ : σ w < σ x :=
        hQ w x (Or.inr ⟨P₁.le_refl w, P₁.le_refl x⟩)
      exact ⟨hP, hyw_σ, hwx_σ⟩
    · rintro ⟨hP, hyw_σ, hwx_σ⟩
      have hP₁ : IsLinearExtension P₁ σ := by
        intro a b hab
        rcases (P.addOrder_lt y w hnot_le_wy a b).mp hab with hp | ⟨hay, hwb⟩
        · exact hP a b hp
        · exact lt_of_le_of_lt (hP.mono_le hay) (lt_of_lt_of_le hyw_σ (hP.mono_le hwb))
      intro a b hab
      rcases (P₁.addOrder_lt w x hnot_le_xw a b).mp hab with hp1 | ⟨haw, hxb⟩
      · exact hP₁ a b hp1
      · exact lt_of_le_of_lt (hP₁.mono_le haw) (lt_of_lt_of_le hwx_σ (hP₁.mono_le hxb))
  let T := oneNbhdDeletionSet P x y w
  have hnot_wy : ¬ P.lt w y := fun h => hnot_le_wy (P.le_of_lt h)
  have hnot_xw : ¬ P.lt x w := fun h => hnot_le_xw (P₁.le_of_lt (Or.inl h))
  have hnot_le_xy : ¬ P.le x y := by
    rw [P.le_iff_eq_or_lt]
    rintro (heq | hlt)
    · exact hxy.1 heq
    · exact hxy.2.1 hlt
  have hP₁_le_aw : ∀ a : V, P₁.le a w ↔ P.le a w ∨ P.le a y := by
    intro a
    rw [P₁.le_iff_eq_or_lt, P.addOrder_lt]
    constructor
    · rintro (rfl | hp | ⟨hay, _⟩)
      · exact Or.inl (P.le_refl a)
      · exact Or.inl (P.le_of_lt hp)
      · exact Or.inr hay
    · rintro (haw | hay)
      · rcases P.le_iff_eq_or_lt.mp haw with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr ⟨hay, P.le_refl w⟩)
  have hP₁_le_xb : ∀ b : V, P₁.le x b ↔ P.le x b := by
    intro b
    rw [P₁.le_iff_eq_or_lt, P.addOrder_lt, @FinPoset.le_iff_eq_or_lt _ P x b]
    constructor
    · rintro (rfl | hp | ⟨hxy', _⟩)
      · exact Or.inl rfl
      · exact Or.inr hp
      · exact False.elim (hnot_le_xy hxy')
    · rintro (rfl | hp)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hp)
  have hQ_iff_P : ∀ a b : V, a ∉ T → b ∉ T → (Q.lt a b ↔ P.lt a b) := by
    intro a b haT hbT
    constructor
    · intro hQab
      have h3 : P.lt a b ∨ (P.le a y ∧ P.le w b) ∨ ((P.le a w ∨ P.le a y) ∧ P.le x b) := by
        rcases (P₁.addOrder_lt w x hnot_le_xw a b).mp hQab with hp1 | ⟨haw1, hxb1⟩
        · rcases (P.addOrder_lt y w hnot_le_wy a b).mp hp1 with hp | hyw_ab
          · exact Or.inl hp
          · exact Or.inr (Or.inl hyw_ab)
        · exact Or.inr (Or.inr ⟨(hP₁_le_aw a).mp haw1, (hP₁_le_xb b).mp hxb1⟩)
      rcases h3 with hp | ⟨hay, hwb⟩ | ⟨haw_or_ay, hxb⟩
      · exact hp
      · -- Branch (2): P.le a y ∧ P.le w b
        by_cases hyw : P.lt y w
        · exact P.lt_of_lt_of_le (P.lt_of_le_of_lt hay hyw) hwb
        · by_cases hwx : P.lt w x
          · -- Case B
            have hwT : w ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
            have hwb_lt : P.lt w b := P.lt_of_le_of_ne hwb (fun h => hbT (h ▸ hwT))
            have hby_not_inc : ¬ P.incomp b y := by
              intro hinc
              apply hbT
              simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
              exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hwb_lt, hinc⟩)
            have hby_ne : b ≠ y := fun h => hnot_wy (h ▸ hwb_lt)
            rcases P.lt_or_gt_or_incomp_of_ne hby_ne with hby | hyb | hinc
            · exact False.elim (hnot_wy (P.lt_trans hwb_lt hby))
            · exact P.lt_of_le_of_lt hay hyb
            · exact False.elim (hby_not_inc hinc)
          · -- Case C
            have hyT : y ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
            have hay_lt : P.lt a y := P.lt_of_le_of_ne hay (fun h => haT (h ▸ hyT))
            have haw_not_inc : ¬ P.incomp a w := by
              intro hinc
              apply haT
              simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hay_lt, hinc⟩)))
            have haw_ne : a ≠ w := fun h => hnot_wy (h ▸ hay_lt)
            rcases P.lt_or_gt_or_incomp_of_ne haw_ne with haw | hwa | hinc
            · exact P.lt_of_lt_of_le haw hwb
            · exact False.elim (hnot_wy (P.lt_trans hwa hay_lt))
            · exact False.elim (haw_not_inc hinc)
      · -- Branch (3): (P.le a w ∨ P.le a y) ∧ P.le x b
        by_cases hyw : P.lt y w
        · -- Case A
          have haw : P.le a w := by
            rcases haw_or_ay with haw | hay
            · exact haw
            · exact P.le_of_lt (P.lt_of_le_of_lt hay hyw)
          have hwT : w ∈ T := by simp [T, oneNbhdDeletionSet, hyw]
          have haw_lt : P.lt a w := P.lt_of_le_of_ne haw (fun h => haT (h ▸ hwT))
          have hax_not_inc : ¬ P.incomp a x := by
            intro hinc
            apply haT
            simp only [T, oneNbhdDeletionSet, hyw, ↓reduceIte]
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haw_lt, hinc⟩)
          have hax_ne : a ≠ x := fun h => hnot_xw (h ▸ haw_lt)
          rcases P.lt_or_gt_or_incomp_of_ne hax_ne with hax | hxa | hinc
          · exact P.lt_of_lt_of_le hax hxb
          · exact False.elim (hnot_xw (P.lt_trans hxa haw_lt))
          · exact False.elim (hax_not_inc hinc)
        · by_cases hwx : P.lt w x
          · -- Case B
            have hwb_lt : P.lt w b := P.lt_of_lt_of_le hwx hxb
            rcases haw_or_ay with haw | hay
            · exact P.lt_of_le_of_lt haw hwb_lt
            · have hby_not_inc : ¬ P.incomp b y := by
                intro hinc
                apply hbT
                simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
                exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hwb_lt, hinc⟩)
              have hby_ne : b ≠ y := fun h => hnot_wy (h ▸ hwb_lt)
              rcases P.lt_or_gt_or_incomp_of_ne hby_ne with hby | hyb | hinc
              · exact False.elim (hnot_wy (P.lt_trans hwb_lt hby))
              · exact P.lt_of_le_of_lt hay hyb
              · exact False.elim (hby_not_inc hinc)
          · -- Case C
            have hxT : x ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
            have hxb_lt : P.lt x b := P.lt_of_le_of_ne hxb (fun h => hbT (h ▸ hxT))
            have hbw_not_inc : ¬ P.incomp b w := by
              intro hinc
              apply hbT
              simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb_lt, hinc⟩)))
            have hbw_ne : b ≠ w := fun h => hnot_xw (h ▸ hxb_lt)
            have hwb_lt : P.lt w b := by
              rcases P.lt_or_gt_or_incomp_of_ne hbw_ne with hbw | hwb | hinc
              · exact False.elim (hnot_xw (P.lt_trans hxb_lt hbw))
              · exact hwb
              · exact False.elim (hbw_not_inc hinc)
            rcases haw_or_ay with haw | hay
            · exact P.lt_of_le_of_lt haw hwb_lt
            · have hyT : y ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
              have hay_lt : P.lt a y := P.lt_of_le_of_ne hay (fun h => haT (h ▸ hyT))
              have haw_not_inc : ¬ P.incomp a w := by
                intro hinc
                apply haT
                simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hay_lt, hinc⟩)))
              have haw_ne : a ≠ w := fun h => hnot_wy (h ▸ hay_lt)
              rcases P.lt_or_gt_or_incomp_of_ne haw_ne with haw | hwa | hinc
              · exact P.lt_trans haw hwb_lt
              · exact False.elim (hnot_wy (P.lt_trans hwa hay_lt))
              · exact False.elim (haw_not_inc hinc)
    · intro hp
      exact Or.inl (Or.inl hp)
  have heq_sub : extCount (P.subposet (fun z => z ∉ T)) =
      extCount (Q.subposet (fun z => z ∉ T)) := by
    unfold extCount
    congr 1
    ext σ
    simp only [mem_linearExtensions, IsLinearExtension, FinPoset.subposet_lt]
    exact forall₂_congr fun a b => imp_congr_left (hQ_iff_P a.val b.val a.property b.property).symm
  rw [heq_sub, ← hextQ]
  exact extCount_subposet_le Q (fun z => z ∉ T)

/-- **One-Neighborhood Deletion Upper Bound (`extCount P ≤ totalSlotBound D * extCount (P[V \ T])`)**:
Proves $e(P) \le D(D + 2)(D + 1)^{D - 2} \, e(P[V \setminus T])$ across all three branches
(Cases A, B, C) of Lemma 3. -/
theorem extCount_le_totalSlotBound_mul_compl
    {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hD : 2 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    {x y w : V} (hxy : P.incomp x y) (hwx_ne : w ≠ x) (hwy_ne : w ≠ y)
    (hnot_wy : ¬ P.lt w y) (hnot_xw : ¬ P.lt x w) :
    extCount P ≤ totalSlotBound D *
      extCount (P.subposet (fun z => z ∉ oneNbhdDeletionSet P x y w)) := by
  let T := oneNbhdDeletionSet P x y w
  have hT_le : T.card ≤ D :=
    card_oneNbhdDeletionSet_le P D hdeg hxy hwx_ne hwy_ne hnot_wy hnot_xw
  by_cases hsmall : T.card ≤ D - 1
  · calc extCount P
        ≤ (D + 1) ^ T.card * extCount (P.subposet (fun z => z ∉ T)) :=
          extCount_le_pow_subposet_compl P D T (fun t _ => hdeg t)
      _ ≤ totalSlotBound D * extCount (P.subposet (fun z => z ∉ T)) :=
          Nat.mul_le_mul_right _ (pow_pred_le_totalSlotBound hD hsmall)
  · have hT_eq_D : T.card = D := by omega
    by_cases hyw : P.lt y w
    · -- Case A with |T| = D: y, w ∈ T, x ∉ T
      have hyT : y ∈ T := by
        simp only [T, oneNbhdDeletionSet, hyw, ↓reduceIte]
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyw, P.incomp_symm hxy⟩)
      have hwT : w ∈ T := by simp [T, oneNbhdDeletionSet, hyw]
      have hx_not_T : x ∉ T := by
        simp only [T, oneNbhdDeletionSet, hyw, ↓reduceIte, Finset.mem_insert, Finset.mem_filter]
        rintro (rfl | ⟨_, _, hxx⟩)
        · exact hwx_ne rfl
        · exact hxx.1 rfl
      let T₀ := (T.erase y).erase w
      have hw_mem_ey : w ∈ T.erase y := Finset.mem_erase.mpr ⟨hwy_ne, hwT⟩
      have hT₀_card : T₀.card = D - 2 := by
        rw [Finset.card_erase_of_mem hw_mem_ey, Finset.card_erase_of_mem hyT, hT_eq_D]
        omega
      have hx_not_T₀ : x ∉ T₀ := fun h => hx_not_T (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hy_not_T₀ : y ∉ T₀ := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
      have hw_not_T₀ : w ∉ T₀ := Finset.notMem_erase w _
      let R := P.subposet (fun z => z ∉ T₀)
      let xR : {z : V // z ∉ T₀} := ⟨x, hx_not_T₀⟩
      let yR : {z : V // z ∉ T₀} := ⟨y, hy_not_T₀⟩
      let wR : {z : V // z ∉ T₀} := ⟨w, hw_not_T₀⟩
      have hwx_inc : P.incomp w x :=
        ⟨hwx_ne, fun h => hxy.2.2 (P.lt_trans hyw h), hnot_xw⟩
      have hxyR : R.incomp xR yR := ⟨ fun h => hxy.1 (congrArg Subtype.val h), hxy.2.1, hxy.2.2⟩
      have hywR : R.lt yR wR := hyw
      have hwxR : R.incomp wR xR := ⟨fun h => hwx_inc.1 (congrArg Subtype.val h), hwx_inc.2.1, hwx_inc.2.2⟩
      have hdeg_yR : incompDeg R yR ≤ D := le_trans (incompDeg_subposet_le P _ yR) (hdeg y)
      have hdeg_wR : incompDeg R wR ≤ D := le_trans (incompDeg_subposet_le P _ wR) (hdeg w)
      have hu_lt_xR : ∀ u : {z : V // z ∉ T₀}, u ≠ yR → u ≠ wR → R.lt u wR → R.lt u xR := by
        intro u huy huw huw_lt
        have hu_not_T : u.val ∉ T := by
          intro huT
          apply u.property
          exact Finset.mem_erase.mpr ⟨fun h => huw (Subtype.ext h),
            Finset.mem_erase.mpr ⟨fun h => huy (Subtype.ext h), huT⟩⟩
        have hnot_inc : ¬ P.incomp u.val x := by
          intro hinc
          apply hu_not_T
          simp only [T, oneNbhdDeletionSet, hyw, ↓reduceIte]
          exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u.val, huw_lt, hinc⟩)
        have hux_ne : u.val ≠ x := fun h => hnot_xw (h ▸ huw_lt)
        rcases P.lt_or_gt_or_incomp_of_ne hux_ne with hlt | hgt | hinc
        · exact hlt
        · exact False.elim (hnot_xw (P.lt_trans hgt huw_lt))
        · exact False.elim (hnot_inc hinc)
      have hR_bound := caseA_two_vertex_fiber_bound R D hxyR hywR hwxR hdeg_yR hdeg_wR hu_lt_xR
      let eSub : {z : {z : V // z ∉ T₀} // z ≠ yR ∧ z ≠ wR} ≃ {z : V // z ∉ T} :=
        { toFun := fun z => ⟨z.val.val, fun hzT => z.val.property
            (Finset.mem_erase.mpr ⟨fun h => z.property.2 (Subtype.ext h),
              Finset.mem_erase.mpr ⟨fun h => z.property.1 (Subtype.ext h), hzT⟩⟩)⟩
          invFun := fun z => ⟨⟨z.val, fun h => z.property
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩,
            ⟨fun h => z.property (congrArg Subtype.val h ▸ hyT),
             fun h => z.property (congrArg Subtype.val h ▸ hwT)⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcongr : (R.subposet (fun z => z ≠ yR ∧ z ≠ wR)).equivCongr eSub =
          P.subposet (fun z => z ∉ T) := by
        cases P; rfl
      have heq_sub : extCount (R.subposet (fun z => z ≠ yR ∧ z ≠ wR)) =
          extCount (P.subposet (fun z => z ∉ T)) := by
        rw [← hcongr, extCount_equivCongr]
      calc extCount P
          ≤ (D + 1) ^ T₀.card * extCount R :=
            extCount_le_pow_subposet_compl P D T₀ (fun t _ => hdeg t)
        _ ≤ (D + 1) ^ (D - 2) * (D * (D + 2) * extCount (P.subposet (fun z => z ∉ T))) := by
            rw [hT₀_card]
            rw [heq_sub] at hR_bound
            exact Nat.mul_le_mul_left _ hR_bound
        _ = totalSlotBound D * extCount (P.subposet (fun z => z ∉ T)) := by
            unfold totalSlotBound; ring
    · by_cases hwx : P.lt w x
      · -- Case B with |T| = D: x, w ∈ T, y ∉ T
        have hxT : x ∈ T := by
          simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
          exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx, hxy⟩)
        have hwT : w ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
        have hy_not_T : y ∉ T := by
          simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte, Finset.mem_insert,
            Finset.mem_filter]
          rintro (rfl | ⟨_, _, hyy⟩)
          · exact hwy_ne.symm rfl
          · exact hyy.1 rfl
        let T₀ := (T.erase x).erase w
        have hw_mem_ex : w ∈ T.erase x := Finset.mem_erase.mpr ⟨hwx_ne, hwT⟩
        have hT₀_card : T₀.card = D - 2 := by
          rw [Finset.card_erase_of_mem hw_mem_ex, Finset.card_erase_of_mem hxT, hT_eq_D]
          omega
        have hx_not_T₀ : x ∉ T₀ := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hy_not_T₀ : y ∉ T₀ := fun h => hy_not_T (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        have hw_not_T₀ : w ∉ T₀ := Finset.notMem_erase w _
        let R := P.subposet (fun z => z ∉ T₀)
        let xR : {z : V // z ∉ T₀} := ⟨x, hx_not_T₀⟩
        let yR : {z : V // z ∉ T₀} := ⟨y, hy_not_T₀⟩
        let wR : {z : V // z ∉ T₀} := ⟨w, hw_not_T₀⟩
        have hyw_inc : P.incomp y w := ⟨hwy_ne.symm, hyw, hnot_wy⟩
        have hxyR : R.incomp xR yR := ⟨fun h => hxy.1 (congrArg Subtype.val h), hxy.2.1, hxy.2.2⟩
        have hwxR : R.lt wR xR := hwx
        have hywR : R.incomp yR wR := ⟨fun h => hyw_inc.1 (congrArg Subtype.val h), hyw_inc.2.1, hyw_inc.2.2⟩
        have hdeg_xR : incompDeg R xR ≤ D := le_trans (incompDeg_subposet_le P _ xR) (hdeg x)
        have hdeg_wR : incompDeg R wR ≤ D := le_trans (incompDeg_subposet_le P _ wR) (hdeg w)
        have hv_gt_yR : ∀ v : {z : V // z ∉ T₀}, v ≠ xR → v ≠ wR → R.lt wR v → R.lt yR v := by
          intro v hvx hvw hwv_lt
          have hv_not_T : v.val ∉ T := by
            intro hvT
            apply v.property
            exact Finset.mem_erase.mpr ⟨fun h => hvw (Subtype.ext h),
              Finset.mem_erase.mpr ⟨fun h => hvx (Subtype.ext h), hvT⟩⟩
          have hnot_inc : ¬ P.incomp v.val y := by
            intro hinc
            apply hv_not_T
            simp only [T, oneNbhdDeletionSet, hyw, hwx, ↓reduceIte]
            exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v.val, hwv_lt, hinc⟩)
          have hvy_ne : v.val ≠ y := fun h => hnot_wy (h ▸ hwv_lt)
          rcases P.lt_or_gt_or_incomp_of_ne hvy_ne with hvy | hyv | hinc
          · exact False.elim (hnot_wy (P.lt_trans hwv_lt hvy))
          · exact hyv
          · exact False.elim (hnot_inc hinc)
        have hR_bound := caseB_two_vertex_fiber_bound R D hxyR hwxR hywR hdeg_xR hdeg_wR hv_gt_yR
        let eSub : {z : {z : V // z ∉ T₀} // z ≠ xR ∧ z ≠ wR} ≃ {z : V // z ∉ T} :=
          { toFun := fun z => ⟨z.val.val, fun hzT => z.val.property
              (Finset.mem_erase.mpr ⟨fun h => z.property.2 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨fun h => z.property.1 (Subtype.ext h), hzT⟩⟩)⟩
            invFun := fun z => ⟨⟨z.val, fun h => z.property
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩,
              ⟨fun h => z.property (congrArg Subtype.val h ▸ hxT),
               fun h => z.property (congrArg Subtype.val h ▸ hwT)⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hcongr : (R.subposet (fun z => z ≠ xR ∧ z ≠ wR)).equivCongr eSub =
            P.subposet (fun z => z ∉ T) := by
          cases P; rfl
        have heq_sub : extCount (R.subposet (fun z => z ≠ xR ∧ z ≠ wR)) =
            extCount (P.subposet (fun z => z ∉ T)) := by
          rw [← hcongr, extCount_equivCongr]
        calc extCount P
            ≤ (D + 1) ^ T₀.card * extCount R :=
              extCount_le_pow_subposet_compl P D T₀ (fun t _ => hdeg t)
          _ ≤ (D + 1) ^ (D - 2) * (D * (D + 2) * extCount (P.subposet (fun z => z ∉ T))) := by
              rw [hT₀_card]
              rw [heq_sub] at hR_bound
              exact Nat.mul_le_mul_left _ hR_bound
          _ = totalSlotBound D * extCount (P.subposet (fun z => z ∉ T)) := by
              unfold totalSlotBound; ring
      · -- Case C with |T| = D: both x, y ∈ T with x ∥_P y!
        have hxT : x ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
        have hyT : y ∈ T := by simp [T, oneNbhdDeletionSet, hyw, hwx]
        let T₀ := (T.erase x).erase y
        have hy_mem_ex : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.1.symm, hyT⟩
        have hT₀_card : T₀.card = D - 2 := by
          rw [Finset.card_erase_of_mem hy_mem_ex, Finset.card_erase_of_mem hxT, hT_eq_D]
          omega
        have hx_not_T₀ : x ∉ T₀ := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hy_not_T₀ : y ∉ T₀ := Finset.notMem_erase y _
        let R := P.subposet (fun z => z ∉ T₀)
        let xR : {z : V // z ∉ T₀} := ⟨x, hx_not_T₀⟩
        let yR : {z : V // z ∉ T₀} := ⟨y, hy_not_T₀⟩
        have hxyR : R.incomp xR yR := ⟨fun h => hxy.1 (congrArg Subtype.val h), hxy.2.1, hxy.2.2⟩
        have hdeg_xR : incompDeg R xR ≤ D := le_trans (incompDeg_subposet_le P _ xR) (hdeg x)
        have hdeg_yR : incompDeg R yR ≤ D := le_trans (incompDeg_subposet_le P _ yR) (hdeg y)
        let R₁ := R.deleteVertex xR
        let yR₁ : {u : {z : V // z ∉ T₀} // u ≠ xR} := ⟨yR, hxyR.1.symm⟩
        have hdeg_yR₁ : incompDeg R₁ yR₁ + 1 ≤ D :=
          le_trans (incompDeg_deleteVertex_le_pred R hxyR) hdeg_yR
        let eSub : {v : {u : {z : V // z ∉ T₀} // u ≠ xR} // v ≠ yR₁} ≃ {z : V // z ∉ T} :=
          { toFun := fun v => ⟨v.val.val.val, fun hzT => v.val.val.property
              (Finset.mem_erase.mpr ⟨fun h => v.property (Subtype.ext (Subtype.ext h)),
                Finset.mem_erase.mpr ⟨fun h => v.val.property (Subtype.ext h), hzT⟩⟩)⟩
            invFun := fun z => ⟨⟨⟨z.val, fun h => z.property
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩,
              fun h => z.property (congrArg Subtype.val h ▸ hxT)⟩,
              fun h => z.property (congrArg (fun u => u.val.val) h ▸ hyT)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hcongr : (R₁.deleteVertex yR₁).equivCongr eSub = P.subposet (fun z => z ∉ T) := by
          cases P; rfl
        have heq_sub : extCount (R₁.deleteVertex yR₁) = extCount (P.subposet (fun z => z ∉ T)) := by
          rw [← hcongr, extCount_equivCongr]
        have hR_le : extCount R ≤ (D + 1) * D * extCount (P.subposet (fun z => z ∉ T)) := by
          calc extCount R
              ≤ (incompDeg R xR + 1) * extCount R₁ :=
                extCount_le_incompDeg_succ_mul_deleteVertex R xR
            _ ≤ (D + 1) * ((incompDeg R₁ yR₁ + 1) * extCount (R₁.deleteVertex yR₁)) :=
                Nat.mul_le_mul (Nat.succ_le_succ hdeg_xR)
                  (extCount_le_incompDeg_succ_mul_deleteVertex R₁ yR₁)
            _ ≤ (D + 1) * (D * extCount (P.subposet (fun z => z ∉ T))) := by
                rw [heq_sub]
                exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdeg_yR₁)
            _ = (D + 1) * D * extCount (P.subposet (fun z => z ∉ T)) := by ring
        have hfactor_le : (D + 1) ^ (D - 2) * ((D + 1) * D) ≤ totalSlotBound D := by
          unfold totalSlotBound
          have : (D + 1) * D ≤ D * (D + 2) := by nlinarith
          calc (D + 1) ^ (D - 2) * ((D + 1) * D)
              = ((D + 1) * D) * (D + 1) ^ (D - 2) := by ring
            _ ≤ (D * (D + 2)) * (D + 1) ^ (D - 2) := Nat.mul_le_mul_right _ this
        calc extCount P
            ≤ (D + 1) ^ T₀.card * extCount R :=
              extCount_le_pow_subposet_compl P D T₀ (fun t _ => hdeg t)
          _ ≤ (D + 1) ^ (D - 2) * ((D + 1) * D * extCount (P.subposet (fun z => z ∉ T))) := by
              rw [hT₀_card]
              exact Nat.mul_le_mul_left _ hR_le
          _ = ((D + 1) ^ (D - 2) * ((D + 1) * D)) * extCount (P.subposet (fun z => z ∉ T)) := by
              ring
          _ ≤ totalSlotBound D * extCount (P.subposet (fun z => z ∉ T)) :=
              Nat.mul_le_mul_right _ hfactor_le

/-- **Lemma 3 (`one_neighborhood_deletion_bound` — Full Finite-Poset Theorem)**:
For every finite poset $P$ with range $\pi(P) \le D$ ($D \ge 2$), incomparable $x \parallel_P y$,
and $w \in V$ with $\text{tripleBefore } P\, y\, w\, x > 0$:
1. $|T(P; x, y, w)| \le D$;
2. $e(P) \le D(D + 2)(D + 1)^{D - 2} \, \#\{\sigma \in \mathcal{E}(P) \mid \sigma(y) < \sigma(w) < \sigma(x)\}$;
3. $\frac{1}{D(D + 2)(D + 1)^{D - 2}} \le \frac{\#\{\sigma \mid \sigma(y) < \sigma(w) < \sigma(x)\}}{e(P)}$ in $\mathbb{Q}$. -/
theorem one_neighborhood_deletion_bound
    {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hD : 2 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D)
    {x y w : V} (hxy : P.incomp x y) (htriple : 0 < tripleBefore P y w x) :
    (oneNbhdDeletionSet P x y w).card ≤ D ∧
    extCount P ≤ totalSlotBound D * tripleBefore P y w x ∧
    (1 : ℚ) / (totalSlotBound D : ℚ) ≤
      (tripleBefore P y w x : ℚ) / (extCount P : ℚ) := by
  rcases Finset.card_pos.mp htriple with ⟨σ₀, hσ₀⟩
  rcases Finset.mem_filter.mp hσ₀ with ⟨hσ₀_mem, hσ_yw, hσ_wx⟩
  have hσ₀_le := mem_linearExtensions.mp hσ₀_mem
  have hwy_ne : w ≠ y := fun h => ne_of_lt hσ_yw (congrArg σ₀ h.symm)
  have hwx_ne : w ≠ x := fun h => ne_of_lt hσ_wx (congrArg σ₀ h)
  have hnot_wy : ¬ P.lt w y := fun h => lt_asymm hσ_yw (hσ₀_le w y h)
  have hnot_xw : ¬ P.lt x w := fun h => lt_asymm hσ_wx (hσ₀_le x w h)
  have hcardT := card_oneNbhdDeletionSet_le P D hdeg hxy hwx_ne hwy_ne hnot_wy hnot_xw
  have hcompl := extCount_compl_oneNbhdDeletionSet_le_tripleBefore P hxy htriple
  have hslot := extCount_le_totalSlotBound_mul_compl P D hD hdeg hxy hwx_ne hwy_ne hnot_wy hnot_xw
  have hnat : extCount P ≤ totalSlotBound D * tripleBefore P y w x :=
    le_trans hslot (Nat.mul_le_mul_left _ hcompl)
  have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hs_pos : (0 : ℚ) < (totalSlotBound D : ℚ) := by
    have hpos_nat : 0 < totalSlotBound D := by
      unfold totalSlotBound
      have h1 : 0 < D * (D + 2) := by nlinarith
      have h2 : 0 < (D + 1) ^ (D - 2) := pow_pos (by omega) _
      exact Nat.mul_pos h1 h2
    exact Nat.cast_pos.mpr hpos_nat
  have hrat : (1 : ℚ) / (totalSlotBound D : ℚ) ≤
      (tripleBefore P y w x : ℚ) / (extCount P : ℚ) := by
    rw [div_le_div_iff₀ hs_pos he_pos, one_mul]
    have hq : (extCount P : ℚ) ≤ (totalSlotBound D : ℚ) * (tripleBefore P y w x : ℚ) := by
      exact_mod_cast hnat
    linarith
  exact ⟨hcardT, hnat, hrat⟩

/-- In all three branches of Lemma 3, the deletion set `T(P; x, y, w)` lies inside a single
incomparability neighborhood `Π_P(v)` for some `v ∈ {x, y, w}`. -/
theorem one_neighborhood_deletion_subset_incompNbhd
    {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y w : V} (hxy : P.incomp x y) (htriple : 0 < tripleBefore P y w x) :
    ∃ v ∈ ({x, y, w} : Set V), oneNbhdDeletionSet P x y w ⊆ incompNbhd P v := by
  rcases Finset.card_pos.mp htriple with ⟨σ₀, hσ₀⟩
  rcases Finset.mem_filter.mp hσ₀ with ⟨hσ₀_mem, hσ_yw, hσ_wx⟩
  have hσ₀_le := mem_linearExtensions.mp hσ₀_mem
  have hwy_ne : w ≠ y := fun h => ne_of_lt hσ_yw (congrArg σ₀ h.symm)
  have hwx_ne : w ≠ x := fun h => ne_of_lt hσ_wx (congrArg σ₀ h)
  have hnot_wy : ¬ P.lt w y := fun h => lt_asymm hσ_yw (hσ₀_le w y h)
  have hnot_xw : ¬ P.lt x w := fun h => lt_asymm hσ_wx (hσ₀_le x w h)
  unfold oneNbhdDeletionSet
  split_ifs with hyw hwx
  · refine ⟨x, by simp, ?_⟩
    have hwx_inc : P.incomp x w :=
      ⟨hwx_ne.symm, hnot_xw, fun h => hxy.2.2 (P.lt_trans hyw h)⟩
    intro z hz
    rw [incompNbhd, Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzf
    · exact hwx_inc
    · exact P.incomp_symm (Finset.mem_filter.mp hzf).2.2
  · refine ⟨y, by simp, ?_⟩
    have hyw_inc : P.incomp y w := ⟨hwy_ne.symm, hyw, hnot_wy⟩
    intro z hz
    rw [incompNbhd, Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hzf
    · exact hyw_inc
    · exact P.incomp_symm (Finset.mem_filter.mp hzf).2.2
  · refine ⟨w, by simp, ?_⟩
    have hwx_inc : P.incomp w x := ⟨hwx_ne, hwx, hnot_xw⟩
    have hwy_inc : P.incomp w y := ⟨hwy_ne, hnot_wy, hyw⟩
    intro z hz
    rw [incompNbhd, Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact hwx_inc
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact hwy_inc
      · rcases Finset.mem_union.mp hz2 with hzu | hzv
        · exact P.incomp_symm (Finset.mem_filter.mp hzu).2.2
        · exact P.incomp_symm (Finset.mem_filter.mp hzv).2.2

end Lemma11b

end PosetBalance
