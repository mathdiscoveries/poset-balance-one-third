/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.TightenedTower
public import PosetBalance.SeriesParallelTransport

import Mathlib.Tactic

/-!
# Unique-Minimum Stripping Reduction and Complete Corollary 6 / Theorem 7 Assemblies

Closes the Max-Lean hardening pass for `PosetBalance`:
1. **Unique-minimum stripping reduction (`strictLowerChain`, `min2Core`, `min2Core_reduction`,
   `strip_unique_min_reduction`):** For every finite non-chain poset `P : FinPoset V`,
   separating the strict lower chain `strictLowerChain P = {u | ∀ x y, P.incomp x y → P.lt u x}`
   from its complement `min2Core P = P.subposet (· ∉ strictLowerChain P)` expresses `P` as an
   ordinal sum `P[strictLowerChain P] ⊕ min2Core P` where `min2Core P` is a non-chain with
   `2 ≤ (minElems (min2Core P)).card`, identical poset balance `posetBalance (min2Core P) = posetBalance P`,
   identical vertex incomparability degrees `incompDeg (min2Core P) z = incompDeg P z.val`,
   and identical width predicate `posetWidthLe (min2Core P) K ↔ posetWidthLe P K` (`1 ≤ K`).
2. **Elimination of the `hmin2` over-assumption (`ACPPExtremalTripleCoreHyp`,
   `acpp_small_range_poset_bridge_any_nonchain`, `global_base_bft_tower_any_nonchain`,
   `global_bft_tower_any_nonchain`, `global_bft_tower_1e5_any_nonchain`):** Drops `hmin2`
   from the rigid branch and invokes `ACPPExtremalTripleCoreHyp` solely on `min2Core P`,
   where `2 ≤ (minElems (min2Core P)).card` is proved unconditionally in Lean.
3. **Explicit Corollary 6 & Theorem 7 width, range, and generic antichain-pair assemblies:**
   - `cor6_large_width_one_third`, `cor6_large_width_bft`, `cor6_large_range_one_third`,
     `cor6_large_range_bft`;
   - `thm7_antichain_pair_balance_bound`;
   - `thm7_tightened_large_width_one_third`, `thm7_tightened_large_width_bft`,
     `thm7_tightened_large_width_1e5`, `thm7_tightened_large_range_bft`,
     `thm7_tightened_large_range_1e5`.
-/

@[expose] public section

namespace PosetBalance

universe u

/-! ## Section 1: Unique-Minimum Stripping Reduction (`strictLowerChain` & `min2Core`) -/

section UniqueMinStripping

/-- The strict lower chain of `P`: all vertices lying strictly below every vertex that
participates in at least one incomparable pair of `P`. -/
def strictLowerChain {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun u => ∀ x y : V, P.incomp x y → P.lt u x)

/-- The canonical stripped core `min2Core P` obtained by deleting `strictLowerChain P`
(equivalently, iterating unique-minimum stripping until at least two minimal elements remain). -/
def min2Core {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) :
    FinPoset {z : V // z ∉ strictLowerChain P} :=
  P.subposet (fun z => z ∉ strictLowerChain P)

private theorem not_mem_strictLowerChain_of_incomp {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {x y : V} (hxy : P.incomp x y) :
    x ∉ strictLowerChain P := by
  intro hx
  have hlt := (Finset.mem_filter.mp hx).2 x y hxy
  exact P.lt_irrefl x hlt

private theorem lt_of_mem_strictLowerChain_of_not_mem {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {u z : V}
    (hu : u ∈ strictLowerChain P) (hz : z ∉ strictLowerChain P) :
    P.lt u z := by
  have hu' := (Finset.mem_filter.mp hu).2
  have hz' : ¬ (∀ x y : V, P.incomp x y → P.lt z x) := by
    intro hall
    exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hall⟩)
  push Not at hz'
  rcases hz' with ⟨x, y, hxy, hnot_zx⟩
  have hux : P.lt u x := hu' x y hxy
  have hne : u ≠ z := fun h => hz (h ▸ hu)
  by_cases hzu : P.lt z u
  · exact False.elim (hnot_zx (P.lt_trans hzu hux))
  · by_cases huz : P.lt u z
    · exact huz
    · have hinc : P.incomp u z := ⟨hne, huz, hzu⟩
      exact False.elim (P.lt_irrefl u (hu' u z hinc))

private theorem strictLowerChain_posetBalance_zero {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) :
    posetBalance (P.subposet (fun u => u ∈ strictLowerChain P)) = 0 := by
  apply le_antisymm _ (posetBalance_nonneg _)
  rw [posetBalance_le_iff _ le_rfl]
  intro u v huv
  have hinc : P.incomp u.val v.val :=
    ⟨fun h => huv.1 (Subtype.ext h), huv.2.1, huv.2.2⟩
  exact False.elim (not_mem_strictLowerChain_of_incomp P hinc u.property)

private theorem min2Core_posetBalance_eq {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) :
    posetBalance (min2Core P) = posetBalance P := by
  let L := P.subposet (fun u => u ∈ strictLowerChain P)
  let R := min2Core P
  let e : {u : V // u ∈ strictLowerChain P} ⊕ {z : V // z ∉ strictLowerChain P} ≃ V :=
    Equiv.sumCompl (fun u : V => u ∈ strictLowerChain P)
  have hlt_iff : ∀ a b, (L.ordinalSum R).lt a b ↔ P.lt (e a) (e b) := by
    rintro (u₁ | z₁) (u₂ | z₂)
    · rfl
    · constructor
      · intro _
        exact lt_of_mem_strictLowerChain_of_not_mem P u₁.property z₂.property
      · intro _; trivial
    · constructor
      · intro h; exact False.elim h
      · intro h
        exact P.lt_asymm (lt_of_mem_strictLowerChain_of_not_mem P u₂.property z₁.property) h
    · rfl
  have hbal_iso := posetBalance_eq_of_lt_iff (L.ordinalSum R) P e hlt_iff
  rw [posetBalance_ordinalSum, strictLowerChain_posetBalance_zero P,
    max_eq_right (posetBalance_nonneg R)] at hbal_iso
  exact hbal_iso

private theorem min2Core_incompDeg_eq {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (z : {z : V // z ∉ strictLowerChain P}) :
    incompDeg (min2Core P) z = incompDeg P z.val := by
  unfold incompDeg incompNbhd
  refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
  · intro w hw
    have hinc := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w.val,
      ⟨fun h => hinc.1 (Subtype.ext h), hinc.2.1, hinc.2.2⟩⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro y hy
    have hinc := (Finset.mem_filter.mp hy).2
    have hy_not : y ∉ strictLowerChain P :=
      not_mem_strictLowerChain_of_incomp P (P.incomp_symm hinc)
    refine ⟨⟨y, hy_not⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact ⟨fun h => hinc.1 (congrArg Subtype.val h), hinc.2.1, hinc.2.2⟩

private theorem min2Core_posetWidthLe_iff {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) {K : ℕ} (hK : 1 ≤ K) :
    posetWidthLe (min2Core P) K ↔ posetWidthLe P K := by
  constructor
  · intro hW A hA
    by_cases hA2 : A.card ≤ 1
    · omega
    · have hA_core : ∀ x ∈ A, x ∉ strictLowerChain P := by
        intro x hx
        have hne : (A.erase x).Nonempty := by
          have : 0 < (A.erase x).card := by
            rw [Finset.card_erase_of_mem hx]; omega
          exact Finset.card_pos.mp this
        rcases hne with ⟨y, hy⟩
        have hyA : y ∈ A := Finset.mem_of_mem_erase hy
        have hne_yx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        exact not_mem_strictLowerChain_of_incomp P (hA x hx y hyA hne_yx)
      let B : Finset {z : V // z ∉ strictLowerChain P} :=
        Finset.univ.filter (fun z => z.val ∈ A)
      have hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (min2Core P).incomp x y := by
        intro x hx y hy hxy
        have hxA : x.val ∈ A := (Finset.mem_filter.mp hx).2
        have hyA : y.val ∈ A := (Finset.mem_filter.mp hy).2
        have hne_val : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        have hinc := hA x.val hxA y.val hyA hne_val
        exact ⟨hxy, hinc.2.1, hinc.2.2⟩
      have hcard : B.card = A.card := by
        refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
        · intro z hz; exact (Finset.mem_filter.mp hz).2
        · intro z₁ _ z₂ _ h; exact Subtype.ext h
        · intro a ha
          exact ⟨⟨a, hA_core a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [← hcard]
      exact hW B hB_anti
  · intro hW B hB
    let A : Finset V := B.image Subtype.val
    have hA_anti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → P.incomp x y := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨x', hx'B, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy'B, rfl⟩
      have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
      have hinc := hB x' hx'B y' hy'B hne'
      exact ⟨hxy, hinc.2.1, hinc.2.2⟩
    have hcard : A.card = B.card :=
      Finset.card_image_of_injective B Subtype.val_injective
    rw [← hcard]
    exact hW A hA_anti

private theorem min2Core_card_minElems_ge_two {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (hnc : ∃ x y : V, P.incomp x y) :
    2 ≤ (minElems (min2Core P)).card := by
  rcases hnc with ⟨x₀, y₀, hxy₀⟩
  have hx₀ : x₀ ∉ strictLowerChain P := not_mem_strictLowerChain_of_incomp P hxy₀
  have huniv : (Finset.univ : Finset {z : V // z ∉ strictLowerChain P}).Nonempty :=
    ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
  rcases exists_min_in_finset (min2Core P) Finset.univ huniv with ⟨m₁, _, hm₁⟩
  have hm₁_mem : m₁ ∈ minElems (min2Core P) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, fun y => hm₁ y (Finset.mem_univ y)⟩
  by_contra hlt2
  have hle1 : (minElems (min2Core P)).card ≤ 1 := by omega
  have hall_eq_m₁ : ∀ m ∈ minElems (min2Core P), m = m₁ := by
    intro m hm
    by_contra hne
    have hsub : ({m, m₁} : Finset {z : V // z ∉ strictLowerChain P}) ⊆ minElems (min2Core P) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h2 : 2 ≤ (minElems (min2Core P)).card := by
      calc 2 = ({m, m₁} : Finset {z : V // z ∉ strictLowerChain P}).card :=
            (Finset.card_pair hne).symm
        _ ≤ (minElems (min2Core P)).card := Finset.card_le_card hsub
    omega
  have hm₁_lt_all : ∀ z : {z : V // z ∉ strictLowerChain P}, z ≠ m₁ → P.lt m₁.val z.val := by
    intro z hne
    let downZ := (Finset.univ : Finset {z : V // z ∉ strictLowerChain P}).filter
      (fun u => (min2Core P).le u z)
    have hdown_ne : downZ.Nonempty :=
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, (min2Core P).le_refl z⟩⟩
    rcases exists_min_in_finset (min2Core P) downZ hdown_ne with ⟨m, hm_down, hm_min⟩
    have hm_le_z : (min2Core P).le m z := (Finset.mem_filter.mp hm_down).2
    have hm_mem : m ∈ minElems (min2Core P) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun u hum => ?_⟩
      have hu_down : u ∈ downZ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          (min2Core P).le_trans ((min2Core P).le_of_lt hum) hm_le_z⟩
      exact hm_min u hu_down hum
    have hm_eq : m = m₁ := hall_eq_m₁ m hm_mem
    subst hm_eq
    rcases (min2Core P).le_iff_eq_or_lt.mp hm_le_z with hEq | hLt
    · exact False.elim (hne hEq.symm)
    · exact hLt
  have hm₁_in_strict : m₁.val ∈ strictLowerChain P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ m₁.val, fun a b hab => ?_⟩
    have ha_not : a ∉ strictLowerChain P := not_mem_strictLowerChain_of_incomp P hab
    have hb_not : b ∉ strictLowerChain P := not_mem_strictLowerChain_of_incomp P (P.incomp_symm hab)
    by_cases ham : (⟨a, ha_not⟩ : {z : V // z ∉ strictLowerChain P}) = m₁
    · have hbm : (⟨b, hb_not⟩ : {z : V // z ∉ strictLowerChain P}) ≠ m₁ := by
        intro h
        have : a = b := congrArg Subtype.val (ham.trans h.symm)
        exact hab.1 this
      have hlt_mb := hm₁_lt_all ⟨b, hb_not⟩ hbm
      have hma : m₁.val = a := (congrArg Subtype.val ham).symm
      rw [hma] at hlt_mb
      exact False.elim (hab.2.1 hlt_mb)
    · exact hm₁_lt_all ⟨a, ha_not⟩ ham
  exact m₁.property hm₁_in_strict

/-- **Unique-Minimum Stripping Reduction (`min2Core_reduction`)**:
For every finite non-chain poset `P : FinPoset V`, its canonical stripped core
`min2Core P = P.subposet (· ∉ strictLowerChain P)` is a finite non-chain poset with
`2 ≤ (minElems (min2Core P)).card`, exact balance preservation
`posetBalance (min2Core P) = posetBalance P`, exact vertex incomparability-degree preservation
`incompDeg (min2Core P) z = incompDeg P z.val`, and exact width preservation
`posetWidthLe (min2Core P) K ↔ posetWidthLe P K` for all `K ≥ 1`. -/
theorem min2Core_reduction {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (hnc : ∃ x y : V, P.incomp x y) :
    (∃ x y : {z : V // z ∉ strictLowerChain P}, (min2Core P).incomp x y) ∧
    2 ≤ (minElems (min2Core P)).card ∧
    posetBalance (min2Core P) = posetBalance P ∧
    (∀ z : {z : V // z ∉ strictLowerChain P}, incompDeg (min2Core P) z = incompDeg P z.val) ∧
    (∀ K : ℕ, 1 ≤ K → (posetWidthLe (min2Core P) K ↔ posetWidthLe P K)) := by
  rcases hnc with ⟨x, y, hxy⟩
  have hx : x ∉ strictLowerChain P := not_mem_strictLowerChain_of_incomp P hxy
  have hy : y ∉ strictLowerChain P := not_mem_strictLowerChain_of_incomp P (P.incomp_symm hxy)
  refine ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨fun h => hxy.1 (congrArg Subtype.val h), hxy.2.1, hxy.2.2⟩⟩,
    min2Core_card_minElems_ge_two P ⟨x, y, hxy⟩,
    min2Core_posetBalance_eq P,
    min2Core_incompDeg_eq P,
    fun K hK => min2Core_posetWidthLe_iff P hK⟩

/-- **Single-Step Unique-Minimum Stripping Lemma (`strip_unique_min_reduction`)**:
If a finite non-chain poset `P` has a unique minimal element `m` (`minElems P = {m}`), then
`P₀ = P.subposet (· ≠ m)` is a finite non-chain poset satisfying `P ≃o {m} ⊕ P₀`,
`posetBalance P₀ = posetBalance P`, `∀ z, incompDeg P₀ z = incompDeg P z.val`, and
`∀ K ≥ 1, posetWidthLe P₀ K ↔ posetWidthLe P K`. -/
theorem strip_unique_min_reduction {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (m : V) (hmin : minElems P = {m})
    (hnc : ∃ x y : V, P.incomp x y) :
    (∀ z : V, z ≠ m → P.lt m z) ∧
    (∃ x y : {z : V // z ≠ m}, (P.subposet (· ≠ m)).incomp x y) ∧
    posetBalance (P.subposet (· ≠ m)) = posetBalance P ∧
    (∀ z : {z : V // z ≠ m}, incompDeg (P.subposet (· ≠ m)) z = incompDeg P z.val) ∧
    (∀ K : ℕ, 1 ≤ K → (posetWidthLe (P.subposet (· ≠ m)) K ↔ posetWidthLe P K)) := by
  have hm_lt : ∀ z : V, z ≠ m → P.lt m z := by
    intro z hne
    let downZ := Finset.univ.filter (fun u : V => P.le u z)
    have hdown_ne : downZ.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, P.le_refl z⟩⟩
    rcases exists_min_in_finset P downZ hdown_ne with ⟨u, hu_down, hu_min⟩
    have hu_le : P.le u z := (Finset.mem_filter.mp hu_down).2
    have hu_mem : u ∈ minElems P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun w hwu => ?_⟩
      have hw_down : w ∈ downZ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, P.le_trans (P.le_of_lt hwu) hu_le⟩
      exact hu_min w hw_down hwu
    rw [hmin, Finset.mem_singleton] at hu_mem
    subst hu_mem
    rcases P.le_iff_eq_or_lt.mp hu_le with hEq | hLt
    · exact False.elim (hne hEq.symm)
    · exact hLt
  have hnot_incomp_m : ∀ x y : V, P.incomp x y → x ≠ m := by
    intro x y hxy hxm
    subst hxm
    exact hxy.2.1 (hm_lt y hxy.1.symm)
  rcases hnc with ⟨x₀, y₀, hxy₀⟩
  have hnc_sub : ∃ x y : {z : V // z ≠ m}, (P.subposet (· ≠ m)).incomp x y :=
    ⟨⟨x₀, hnot_incomp_m x₀ y₀ hxy₀⟩, ⟨y₀, hnot_incomp_m y₀ x₀ (P.incomp_symm hxy₀)⟩,
      ⟨fun h => hxy₀.1 (congrArg Subtype.val h), hxy₀.2.1, hxy₀.2.2⟩⟩
  let L := P.subposet (fun z => z = m)
  let R := P.subposet (fun z => z ≠ m)
  let e : {z : V // z = m} ⊕ {z : V // z ≠ m} ≃ V := Equiv.sumCompl (fun z : V => z = m)
  have hlt_iff : ∀ a b, (L.ordinalSum R).lt a b ↔ P.lt (e a) (e b) := by
    rintro (u₁ | z₁) (u₂ | z₂)
    · rfl
    · constructor
      · intro _; change P.lt u₁.val z₂.val; rw [u₁.property]; exact hm_lt z₂.val z₂.property
      · intro _; trivial
    · constructor
      · intro h; exact False.elim h
      · intro h; change P.lt z₁.val u₂.val at h; rw [u₂.property] at h
        exact P.lt_asymm (hm_lt z₁.val z₁.property) h
    · rfl
  have hL_bal : posetBalance L = 0 := by
    apply le_antisymm _ (posetBalance_nonneg L)
    rw [posetBalance_le_iff L le_rfl]
    intro a b hab
    exact False.elim (hab.1 (Subtype.ext (a.property.trans b.property.symm)))
  have hbal : posetBalance R = posetBalance P := by
    have h := posetBalance_eq_of_lt_iff (L.ordinalSum R) P e hlt_iff
    rw [posetBalance_ordinalSum, hL_bal, max_eq_right (posetBalance_nonneg R)] at h
    exact h
  have hdeg : ∀ z : {z : V // z ≠ m}, incompDeg R z = incompDeg P z.val := by
    intro z
    unfold incompDeg incompNbhd
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      have hinc := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w.val,
        ⟨fun h => hinc.1 (Subtype.ext h), hinc.2.1, hinc.2.2⟩⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro y hy
      have hinc := (Finset.mem_filter.mp hy).2
      refine ⟨⟨y, hnot_incomp_m y z.val (P.incomp_symm hinc)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact ⟨fun h => hinc.1 (congrArg Subtype.val h), hinc.2.1, hinc.2.2⟩
  have hwidth : ∀ K : ℕ, 1 ≤ K → (posetWidthLe R K ↔ posetWidthLe P K) := by
    intro K hK
    constructor
    · intro hW A hA
      by_cases hA2 : A.card ≤ 1
      · omega
      · have hA_ne : ∀ x ∈ A, x ≠ m := by
          intro x hx
          have hne : (A.erase x).Nonempty :=
            Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
          rcases hne with ⟨y, hy⟩
          exact hnot_incomp_m x y (hA x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm)
        let B : Finset {z : V // z ≠ m} := Finset.univ.filter (fun z => z.val ∈ A)
        have hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → R.incomp x y := by
          intro x hx y hy hxy
          have hinc := hA x.val (Finset.mem_filter.mp hx).2 y.val (Finset.mem_filter.mp hy).2
            (fun h => hxy (Subtype.ext h))
          exact ⟨hxy, hinc.2.1, hinc.2.2⟩
        have hcard : B.card = A.card := by
          refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
          · intro z hz; exact (Finset.mem_filter.mp hz).2
          · intro z₁ _ z₂ _ h; exact Subtype.ext h
          · intro a ha; exact ⟨⟨a, hA_ne a ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
        rw [← hcard]; exact hW B hB_anti
    · intro hW B hB
      let A : Finset V := B.image Subtype.val
      have hA_anti : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → P.incomp x y := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨x', hx'B, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy'B, rfl⟩
        have hinc := hB x' hx'B y' hy'B (fun h => hxy (congrArg Subtype.val h))
        exact ⟨hxy, hinc.2.1, hinc.2.2⟩
      rw [← Finset.card_image_of_injective B Subtype.val_injective]
      exact hW A hA_anti
  exact ⟨hm_lt, hnc_sub, hbal, hdeg, hwidth⟩

end UniqueMinStripping

/-! ## Section 2: `hmin2`-Free Core Hypothesis & Stripped Global Bridges -/

section StrippedACPPBridges

/-- **ACPP Extremal-Configuration Hypothesis without `hmin2` (`ACPPExtremalTripleCoreHyp`)**:
Identical to `ACPPExtremalTripleHyp` except that the `hmin2 : 2 ≤ (minElems P).card`
assumption is removed from `caseD_rigid`. Applied to the stripped core `min2Core P`, where
`2 ≤ (minElems (min2Core P)).card` is proved unconditionally in Lean for every finite non-chain
poset `P` (including unique-minimum posets `1 ⊕ P₀`), eliminating any over-assumption relative
to ACPP (`arXiv:2609.30888v2`). -/
inductive ACPPExtremalTripleCoreHyp {V : Type u} [Fintype V] [DecidableEq V]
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

private theorem toACPPExtremalTripleHyp_of_min2 {V : Type u} [Fintype V] [DecidableEq V]
    {P : FinPoset V} (hmin2 : 2 ≤ (minElems P).card) (h : ACPPExtremalTripleCoreHyp P) :
    ACPPExtremalTripleHyp P := by
  cases h with
  | casesABC h67 => exact .casesABC h67
  | caseD_nonrigid x y w R S hxy htrip hS_pos hS_hi hR_ge hR_le hS_bal h25 =>
    exact .caseD_nonrigid x y w R S hxy htrip hS_pos hS_hi hR_ge hR_le hS_bal h25
  | caseD_rigid v k₀ k₁ k₂ hk₁ hk₂ hmono hxz hxy hyz hcov htrip hspan hext =>
    exact .caseD_rigid v k₀ k₁ k₂ hk₁ hk₂ hmono hxz hxy hyz hcov htrip hspan hext hmin2

/-- **Small-Range Poset Bridge for Any Finite Non-Chain Poset (Eliminating `hmin2`)**:
For every finite non-chain poset `P` and `D ≥ 7` with maximum incomparability degree at most
`D` (`∀ v : V, incompDeg P v ≤ D`), assuming the extremal-case disjunction
`(1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)`, strips
`strictLowerChain P` via `min2Core_reduction` to discharge the two-minima condition
`2 ≤ (minElems (min2Core P)).card` on the core and derives
`cBFT + etaDagger D < posetBalance P` and `cBFT + etaStar D < posetBalance P`. -/
theorem acpp_small_range_poset_bridge_any_nonchain {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (D : ℕ) (hD : 7 ≤ D)
    (hnc : ∃ x y : V, P.incomp x y)
    (hdeg : ∀ v : V, incompDeg P v ≤ D)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)) :
    cBFT + (etaDagger D : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (etaStar D : ℝ) < (posetBalance P : ℝ) := by
  rcases min2Core_reduction P hnc with ⟨_, hmin2, hbal_eq, hdeg_eq, _⟩
  have hdeg_core : ∀ z : {z : V // z ∉ strictLowerChain P}, incompDeg (min2Core P) z ≤ D := by
    intro z; rw [hdeg_eq z]; exact hdeg z.val
  have hACPP_core : (1 : ℚ) / 3 ≤ posetBalance (min2Core P) ∨ ACPPExtremalTripleHyp (min2Core P) := by
    rcases hACPP with h13 | hcore
    · exact Or.inl (by rw [hbal_eq]; exact h13)
    · exact Or.inr (toACPPExtremalTripleHyp_of_min2 hmin2 hcore)
  have hres := acpp_small_range_poset_bridge (min2Core P) D hD hdeg_core hACPP_core
  rwa [hbal_eq] at hres

end StrippedACPPBridges

/-! ## Section 3: Explicit Corollary 6 & Theorem 7 Width, Range & Antichain Assemblies -/

section MissingAssemblies

private theorem base_large_width_13_aux {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_one_third ∨ (1 : ℝ) / 3 < (posetBalance P : ℝ) := by
  have hmarg : (1 : ℝ) / 3 < Real.exp (-1) - 17 / 500 :=
    (base_canopy_uniform.1 ((19 / 7 : ℝ) ^ 25) le_rfl).2.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_one_third
    (by unfold K_one_third; omega)
    (G₀ := (19 / 7 : ℝ) ^ 25) (τ := 17 / 500) (c_ell := 25) (η := 1 / 2)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := pow_lt_pow_left₀ (by norm_num : (1 : ℝ) < 19 / 7)
        (by norm_num : (0 : ℝ) ≤ 1) (by decide : 25 ≠ 0)
      rwa [one_pow] at h)
    K_thresholds_exact_ceil.2.1
    (fun G hG => by
      rcases base_canopy_uniform.1 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
      refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, ?_⟩
      · have hm := mul_le_mul_of_nonneg_right hj₀_hi (le_trans (by positivity) hG : (0 : ℝ) ≤ G)
        have hrew : (25 : ℝ) * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 * G =
            (25 : ℝ) * G * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 := by ring
        linarith
      · have h2 : (2 : ℝ) ≤ 19 / 7 := by norm_num
        have h25 : (2 : ℝ) ^ 25 ≤ (19 / 7 : ℝ) ^ 25 := pow_le_pow_left₀ (by norm_num) h2 25
        have h4 : (4 : ℝ) < (2 : ℝ) ^ 25 := by norm_num
        linarith)
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr (lt_trans hmarg hgt)

private theorem base_large_width_bft_aux {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT ∨ cBFT + 1 / 700 < (posetBalance P : ℝ) := by
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  have hmarg : cBFT + 1 / 700 < Real.exp (-1) - 9 / 100 :=
    (base_canopy_uniform.2 ((19 / 7 : ℝ) ^ 22) le_rfl).2.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_BFT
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
      · have h2 : (2 : ℝ) ≤ 19 / 7 := by norm_num
        have h22 : (2 : ℝ) ^ 22 ≤ (19 / 7 : ℝ) ^ 22 := pow_le_pow_left₀ (by norm_num) h2 22
        have h4 : (4 : ℝ) < (2 : ℝ) ^ 22 := by norm_num
        linarith)
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr (lt_trans hmarg hgt)

/-- **Corollary 6(2), `1/3` large-width clause (`cor6_large_width_one_third`)**:
Under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, either `posetWidthLe P K_one_third` or
`Real.exp (-1) - 17 / 500 < posetBalance P` and `(1 : ℝ) / 3 < posetBalance P`
(equivalently `w(P) > K_{1/3} → δ(P) > e⁻¹ - 17/500 > 1/3`). -/
theorem cor6_large_width_one_third {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_one_third ∨
      (Real.exp (-1) - 17 / 500 < (posetBalance P : ℝ) ∧ (1 : ℝ) / 3 < (posetBalance P : ℝ)) := by
  have hmarg : (1 : ℝ) / 3 < Real.exp (-1) - 17 / 500 :=
    (base_canopy_uniform.1 ((19 / 7 : ℝ) ^ 25) le_rfl).2.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_one_third
    (by unfold K_one_third; omega)
    (G₀ := (19 / 7 : ℝ) ^ 25) (τ := 17 / 500) (c_ell := 25) (η := 1 / 2)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by
      have h := pow_lt_pow_left₀ (by norm_num : (1 : ℝ) < 19 / 7)
        (by norm_num : (0 : ℝ) ≤ 1) (by decide : 25 ≠ 0)
      rwa [one_pow] at h)
    K_thresholds_exact_ceil.2.1
    (fun G hG => by
      rcases base_canopy_uniform.1 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
      refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, ?_⟩
      · have hm := mul_le_mul_of_nonneg_right hj₀_hi (le_trans (by positivity) hG : (0 : ℝ) ≤ G)
        have hrew : (25 : ℝ) * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 * G =
            (25 : ℝ) * G * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 := by ring
        linarith
      · have h2 : (2 : ℝ) ≤ 19 / 7 := by norm_num
        have h25 : (2 : ℝ) ^ 25 ≤ (19 / 7 : ℝ) ^ 25 := pow_le_pow_left₀ (by norm_num) h2 25
        have h4 : (4 : ℝ) < (2 : ℝ) ^ 25 := by norm_num
        linarith)
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr ⟨hgt, lt_trans hmarg hgt⟩

/-- **Corollary 6(2), BFT large-width clause (`cor6_large_width_bft`)**:
Under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, either `posetWidthLe P K_BFT` or
`Real.exp (-1) - 9 / 100 < posetBalance P` and `cBFT + 1 / 700 < posetBalance P`
(equivalently `w(P) > K_BFT → δ(P) > e⁻¹ - 9/100 > C_BFT + 1/700`). -/
theorem cor6_large_width_bft {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT ∨
      (Real.exp (-1) - 9 / 100 < (posetBalance P : ℝ) ∧ cBFT + 1 / 700 < (posetBalance P : ℝ)) := by
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  have hmarg : cBFT + 1 / 700 < Real.exp (-1) - 9 / 100 :=
    (base_canopy_uniform.2 ((19 / 7 : ℝ) ^ 22) le_rfl).2.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_BFT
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
      · have h2 : (2 : ℝ) ≤ 19 / 7 := by norm_num
        have h22 : (2 : ℝ) ^ 22 ≤ (19 / 7 : ℝ) ^ 22 := pow_le_pow_left₀ (by norm_num) h2 22
        have h4 : (4 : ℝ) < (2 : ℝ) ^ 22 := by norm_num
        linarith)
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr ⟨hgt, lt_trans hmarg hgt⟩

/-- **Corollary 6(3), `L_{1/3}` large-range clause (`cor6_large_range_one_third`)**:
Under `ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and `AK25bQuantitativeHyp P K_one_third (1 / 6) E_one_third`,
either every vertex has `incompDeg P v ≤ L_one_third` or `(1 : ℝ) / 3 < posetBalance P`
(equivalently `π(P) > L_{1/3} → δ(P) > 1/3`). -/
theorem cor6_large_range_one_third {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_one_third (1 / 6) E_one_third) :
    (∀ v : V, incompDeg P v ≤ L_one_third) ∨ (1 : ℝ) / 3 < (posetBalance P : ℝ) := by
  by_cases hgt : (1 : ℝ) / 3 < (posetBalance P : ℝ)
  · exact Or.inr hgt
  · left
    have hle_r : (posetBalance P : ℝ) ≤ (1 : ℝ) / 3 := le_of_not_gt hgt
    have hle_q : posetBalance P ≤ (1 : ℚ) / 3 := by
      have hcast : ((posetBalance P : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) := by push_cast; exact hle_r
      exact Rat.cast_le.mp hcast
    have hw : posetWidthLe P K_one_third :=
      (base_large_width_13_aux P hOP hHaqi).resolve_right hgt
    exact fun v => ((ak25b_range_bridge_specializations P).1 hw hle_q hAK v).1

/-- **Corollary 6(3), `L_BFT` large-range clause (`cor6_large_range_bft`)**:
Under `ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and `AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT`,
either every vertex has `incompDeg P v ≤ L_BFT` or `(5 : ℚ) / 18 < posetBalance P`
(equivalently `π(P) > L_BFT → δ(P) > 5/18 > C_BFT + 1/1000`). -/
theorem cor6_large_range_bft {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT) :
    (∀ v : V, incompDeg P v ≤ L_BFT) ∨ (5 : ℚ) / 18 < posetBalance P := by
  by_cases hgt : (5 : ℚ) / 18 < posetBalance P
  · exact Or.inr hgt
  · left
    have hle_q : posetBalance P ≤ (5 : ℚ) / 18 := le_of_not_gt hgt
    have hle_r : (posetBalance P : ℝ) ≤ (5 : ℝ) / 18 := by
      have hcast : ((posetBalance P : ℚ) : ℝ) ≤ ((5 / 18 : ℚ) : ℝ) := Rat.cast_mono hle_q
      push_cast at hcast; exact hcast
    have h518_lt : (5 : ℝ) / 18 < cBFT + 1 / 700 := by
      have hc_lo := cBFT_rat_bracket.1
      unfold cBFTLo sqrt5Hi at hc_lo; push_cast at hc_lo; linarith
    have hnot_700 : ¬ (cBFT + 1 / 700 < (posetBalance P : ℝ)) := by linarith
    have hw : posetWidthLe P K_BFT :=
      (base_large_width_bft_aux P hOP hHaqi).resolve_right hnot_700
    exact fun v => ((ak25b_range_bridge_specializations P).2.1 hw hle_q hAK v).1

/-- **Theorem 7(2) Generic Antichain-Pair Bound (`thm7_antichain_pair_balance_bound`)**:
For any finite poset `P : FinPoset V` satisfying `ACPPOrderPolytopeHyp P`, any
antichain `B : Finset V` of cardinality `b = B.card ≥ 2`, and any height-sorted enumeration
`x : Fin B.card → V` of `B` with height span `H(B) = h(x_{b-1}) - h(x_0)`, there exists an
adjacent index `j : Fin (B.card - 1)` such that
`Real.exp (-1) - 2 * Real.sqrt 3 * H(B) / (b * (b - 1)) ≤ pairBalance P (x j) (x (j + 1))`. -/
theorem thm7_antichain_pair_balance_bound {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P)
    (B : Finset V)
    (hB_anti : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → P.incomp u v)
    (hB_card : 2 ≤ B.card)
    (x : Fin B.card → V)
    (hx_inj : Function.Injective x)
    (hx_mem : ∀ i : Fin B.card, x i ∈ B)
    (hx_mono : ∀ i j : Fin B.card, i ≤ j → avgRank0 P (x i) ≤ avgRank0 P (x j)) :
    ∃ j : Fin (B.card - 1),
      Real.exp (-1) -
        2 * Real.sqrt 3 *
          ((avgRank0 P (x ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩) : ℝ) -
           (avgRank0 P (x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩) : ℝ)) /
          ((B.card : ℝ) * ((B.card : ℝ) - 1)) ≤
      (pairBalance P
        (x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le B.card 1)⟩)
        (x ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
          (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hB_card)))⟩) : ℝ) := by
  let h : Fin B.card → ℝ := fun i => (avgRank0 P (x i) : ℝ)
  let a : Fin B.card → ℝ := fun i => (acppWindow P (x i) : ℝ)
  have hspan_nn : h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩ ≤
      h ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩ :=
    Rat.cast_mono (hx_mono _ _ (by change 0 ≤ B.card - 1; omega))
  have ha_pos : ∀ i : Fin B.card, 0 < a i := fun i =>
    lt_of_lt_of_le zero_lt_one (acppWindow_ge_one P (x i))
  have himg : (Finset.univ : Finset (Fin B.card)).image x = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact hx_mem i
    · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have ha_sum : (B.card : ℝ) ^ 2 / 2 ≤ ∑ i : Fin B.card, a i := by
    have hsum_eq : ∑ i : Fin B.card, (acppWindow P (x i) : ℝ) = ∑ z ∈ B, (acppWindow P z : ℝ) := by
      conv_rhs => rw [← himg]
      exact (Finset.sum_image (f := fun z => (acppWindow P z : ℝ)) (fun i _ j _ he => hx_inj he)).symm
    change (B.card : ℝ) ^ 2 / 2 ≤ ∑ i : Fin B.card, (acppWindow P (x i) : ℝ)
    rw [hsum_eq]
    exact hOP.window_antichain_sum B hB_anti
  rcases exists_adjacent_antichain_pair_bound hB_card h a hspan_nn ha_pos ha_sum with ⟨j, hj⟩
  let i₁ : Fin B.card := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le B.card 1)⟩
  let i₂ : Fin B.card := ⟨j.val + 1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
      (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hB_card)))⟩
  have hne : x i₁ ≠ x i₂ := fun heq => by
    have hfin := hx_inj heq
    have : i₁.val = i₂.val := congrArg Fin.val hfin
    dsimp only [i₁, i₂] at this; omega
  have hs3_pos : 0 < Real.sqrt 3 := by
    have hlo := sqrt3_rat_bracket.1
    unfold sqrt3Lo at hlo; push_cast at hlo; linarith
  have hdev_ge : max (a i₁) (a i₂) / Real.sqrt 3 ≤ orderPolytopeDev P (x i₁) (x i₂) := by
    rw [div_le_iff₀ hs3_pos]
    have h1 := (div_le_iff₀ hs3_pos).mp (acppWindow_div_sqrt3_le_orderPolytopeDev P hne)
    have h2' : (acppWindow P (x i₂) : ℝ) / Real.sqrt 3 ≤ orderPolytopeDev P (x i₁) (x i₂) := by
      rw [orderPolytopeDev_symm P (x i₁) (x i₂)]
      exact acppWindow_div_sqrt3_le_orderPolytopeDev P hne.symm
    have h2 := (div_le_iff₀ hs3_pos).mp h2'
    exact max_le h1 h2
  have hdiff_nn : 0 ≤ h i₂ - h i₁ := by
    have := Rat.cast_mono (K := ℝ) (hx_mono i₁ i₂ (by dsimp only [i₁, i₂]; change j.val ≤ j.val + 1; omega))
    linarith
  have hmax_pos : 0 < max (a i₁) (a i₂) := lt_of_lt_of_le (ha_pos i₁) (le_max_left _ _)
  have hdev_pos : 0 < orderPolytopeDev P (x i₁) (x i₂) := orderPolytopeDev_pos P hne
  have hbal_step : Real.exp (-1) - Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) ≤
      (pairBalance P (x i₁) (x i₂) : ℝ) := by
    have hlc := hOP.log_concave_balance (x i₁) (x i₂) hne
    have habs : |(avgRank0 P (x i₁) : ℝ) - (avgRank0 P (x i₂) : ℝ)| = h i₂ - h i₁ := by
      dsimp only [h]; rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    rw [habs] at hlc
    have hfrac : (h i₂ - h i₁) / orderPolytopeDev P (x i₁) (x i₂) ≤
        Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) := by
      have h1 : (h i₂ - h i₁) / orderPolytopeDev P (x i₁) (x i₂) ≤ (h i₂ - h i₁) / (max (a i₁) (a i₂) / Real.sqrt 3) :=
        div_le_div_of_nonneg_left hdiff_nn (div_pos hmax_pos hs3_pos) hdev_ge
      have h2 : (h i₂ - h i₁) / (max (a i₁) (a i₂) / Real.sqrt 3) =
          Real.sqrt 3 * ((h i₂ - h i₁) / max (a i₁) (a i₂)) := by
        have hm_ne : max (a i₁) (a i₂) ≠ 0 := ne_of_gt hmax_pos
        have hs_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
        field_simp
      linarith
    linarith
  have hmul_s3 := mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg 3)
  have hb_cast : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ B.card), Nat.cast_one]
  let i₀ : Fin B.card := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩
  let iLast : Fin B.card :=
    ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩
  have hrew : Real.sqrt 3 * (2 * (h iLast - h i₀) / ((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ))) =
      2 * Real.sqrt 3 * (h iLast - h i₀) / ((B.card : ℝ) * ((B.card : ℝ) - 1)) := by
    rw [hb_cast]; ring
  refine ⟨j, ?_⟩
  change Real.exp (-1) - 2 * Real.sqrt 3 * (h iLast - h i₀) /
      ((B.card : ℝ) * ((B.card : ℝ) - 1)) ≤ (pairBalance P (x i₁) (x i₂) : ℝ)
  linarith

private theorem tightened_large_width_13_aux {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_one_third_dagger ∨ (1 : ℝ) / 3 < (posetBalance P : ℝ) := by
  have hmarg : (1 : ℝ) / 3 < Real.exp (-1) - 17273 / 500000 :=
    tightened_canopy_certificates.1.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_one_third_dagger
    (by unfold K_one_third_dagger; omega)
    (G₀ := 982000000) (τ := 17273 / 500000) (c_ell := 31 / 5) (η := 1 / 25)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    K_dagger_thresholds_exact_ceil.2.1
    (fun G hG => by
      rcases tightened_canopy_uniform.1 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
      refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, by linarith⟩
      have hm := mul_le_mul_of_nonneg_right hj₀_hi (by linarith : (0 : ℝ) ≤ G)
      have hrew : (31 / 5 : ℝ) * (Real.log G) ^ 2 / (17273 / 500000 : ℝ) ^ 2 * G =
          (31 / 5 : ℝ) * G * (Real.log G) ^ 2 / (17273 / 500000 : ℝ) ^ 2 := by ring
      linarith)
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr (lt_trans hmarg hgt)

private theorem tightened_large_width_bft_aux {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT_dagger ∨ cBFT + 1 / 700 < (posetBalance P : ℝ) := by
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  have hmarg : cBFT + 1 / 700 < Real.exp (-1) - 90057 / 1000000 :=
    tightened_canopy_certificates.2.1.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_BFT_dagger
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
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr (lt_trans hmarg hgt)

private theorem tightened_large_width_1e5_aux {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT_dagger_1e5 ∨ cBFT + 1 / 100000 < (posetBalance P : ℝ) := by
  have hc_pos : (0 : ℝ) < cBFT := by
    have hlo := cBFT_rat_bracket.1
    unfold cBFTLo sqrt5Hi at hlo; push_cast at hlo; linarith
  have hmarg : cBFT + 1 / 100000 < Real.exp (-1) - 22869 / 250000 :=
    tightened_canopy_certificates.2.2.2.2
  have hcanopy := acpp_large_width_canopy_lower_bound P hOP hHaqi K_BFT_dagger_1e5
    (by unfold K_BFT_dagger_1e5; omega)
    (G₀ := 38900000) (τ := 22869 / 250000) (c_ell := 59 / 10) (η := 1 / 22)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    K_dagger_thresholds_exact_ceil.2.2.2.2.2
    (fun G hG => by
      rcases tightened_canopy_uniform.2.2 G hG with ⟨⟨j₀, _, hj₀_hi, hfloor⟩, hconc, hdef, _⟩
      refine ⟨⟨j₀, ?_, lt_of_le_of_lt hfloor hconc⟩, hdef, by linarith⟩
      have hm := mul_le_mul_of_nonneg_right hj₀_hi (by linarith : (0 : ℝ) ≤ G)
      have hrew : (59 / 10 : ℝ) * (Real.log G) ^ 2 / (22869 / 250000 : ℝ) ^ 2 * G =
          (59 / 10 : ℝ) * G * (Real.log G) ^ 2 / (22869 / 250000 : ℝ) ^ 2 := by ring
      linarith)
  rcases hcanopy with hw | hgt
  · exact Or.inl hw
  · exact Or.inr (lt_trans hmarg hgt)

/-- **Theorem 7(2), tightened `1/3` large-width clause (`thm7_tightened_large_width_one_third`)**:
Under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, either `posetWidthLe P K_one_third_dagger` or
`(1 : ℝ) / 3 < posetBalance P` (equivalently `w(P) > K†_{1/3} → δ(P) > 1/3`). -/
theorem thm7_tightened_large_width_one_third {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_one_third_dagger ∨ (1 : ℝ) / 3 < (posetBalance P : ℝ) :=
  tightened_large_width_13_aux P hOP hHaqi

/-- **Theorem 7(2), tightened BFT large-width clause (`thm7_tightened_large_width_bft`)**:
Under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, either `posetWidthLe P K_BFT_dagger` or
`cBFT + 1 / 700 < posetBalance P` (equivalently `w(P) > K†_BFT → δ(P) > C_BFT + 1/700`). -/
theorem thm7_tightened_large_width_bft {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT_dagger ∨ cBFT + 1 / 700 < (posetBalance P : ℝ) :=
  tightened_large_width_bft_aux P hOP hHaqi

/-- **Theorem 7(2), tightened `+10⁻⁵` large-width clause (`thm7_tightened_large_width_1e5`)**:
Under `ACPPOrderPolytopeHyp P` and `HaqiIdealHyp V`, either `posetWidthLe P K_BFT_dagger_1e5` or
`cBFT + 1 / 100000 < posetBalance P` (equivalently `w(P) > K†_{1e-5} → δ(P) > C_BFT + 10⁻⁵`). -/
theorem thm7_tightened_large_width_1e5 {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT_dagger_1e5 ∨ cBFT + 1 / 100000 < (posetBalance P : ℝ) :=
  tightened_large_width_1e5_aux P hOP hHaqi

/-- **Theorem 7(2), tightened `L†_BFT` large-range clause (`thm7_tightened_large_range_bft`)**:
Under `ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and `AK25bQuantitativeHyp` at `K_BFT_dagger`,
either every vertex has `incompDeg P v ≤ L_BFT_dagger` or `(5 : ℚ) / 18 < posetBalance P`
(equivalently `π(P) > L†_BFT → δ(P) > 5/18 > C_BFT + 1/1000`). -/
theorem thm7_tightened_large_range_bft {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))) :
    (∀ v : V, incompDeg P v ≤ L_BFT_dagger) ∨ (5 : ℚ) / 18 < posetBalance P := by
  by_cases hgt : (5 : ℚ) / 18 < posetBalance P
  · exact Or.inr hgt
  · left
    have hle_q : posetBalance P ≤ (5 : ℚ) / 18 := le_of_not_gt hgt
    have hle_r : (posetBalance P : ℝ) ≤ (5 : ℝ) / 18 := by
      have hcast : ((posetBalance P : ℚ) : ℝ) ≤ ((5 / 18 : ℚ) : ℝ) := Rat.cast_mono hle_q
      push_cast at hcast; exact hcast
    have h518_lt : (5 : ℝ) / 18 < cBFT + 1 / 700 := by
      have hc_lo := cBFT_rat_bracket.1
      unfold cBFTLo sqrt5Hi at hc_lo; push_cast at hc_lo; linarith
    have hnot_700 : ¬ (cBFT + 1 / 700 < (posetBalance P : ℝ)) := by linarith
    have hw : posetWidthLe P K_BFT_dagger :=
      (tightened_large_width_bft_aux P hOP hHaqi).resolve_right hnot_700
    exact fun v => ((ak25b_range_bridge_specializations P).2.2.1 hw hle_q hAK v).1

/-- **Theorem 7(2), tightened `L†_{1e-5}` large-range clause (`thm7_tightened_large_range_1e5`)**:
Under `ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and `AK25bQuantitativeHyp` at `K_BFT_dagger_1e5`,
either every vertex has `incompDeg P v ≤ L_BFT_dagger_1e5` or `cBFT + 1 / 100000 < posetBalance P`
(equivalently `π(P) > L†_{1e-5} → δ(P) > C_BFT + 10⁻⁵`). -/
theorem thm7_tightened_large_range_1e5 {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2))) :
    (∀ v : V, incompDeg P v ≤ L_BFT_dagger_1e5) ∨ cBFT + 1 / 100000 < (posetBalance P : ℝ) := by
  by_cases hgt : cBFT + 1 / 100000 < (posetBalance P : ℝ)
  · exact Or.inr hgt
  · left
    have hle_r : (posetBalance P : ℝ) ≤ cBFT + 1 / 100000 := le_of_not_gt hgt
    have hc_518 : cBFT + (1 : ℝ) / 100000 ≤ (5 : ℝ) / 18 := by
      have hc_hi := cBFT_rat_bracket.2
      unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; linarith
    have hle_q : posetBalance P ≤ (5 : ℚ) / 18 := by
      have hcast : ((posetBalance P : ℚ) : ℝ) ≤ ((5 / 18 : ℚ) : ℝ) := by push_cast; linarith
      exact Rat.cast_le.mp hcast
    have hw : posetWidthLe P K_BFT_dagger_1e5 :=
      (tightened_large_width_1e5_aux P hOP hHaqi).resolve_right hgt
    exact fun v => ((ak25b_range_bridge_specializations P).2.2.2 hw hle_q hAK v).1

private theorem rat_cast_inv_two_pow_add_lt' (n : ℕ) {q : ℚ} {c x : ℝ}
    (h : (1 : ℚ) / (2 : ℚ) ^ n < q) (hcx : c + (q : ℝ) < x) :
    c + (1 : ℝ) / (2 : ℝ) ^ n < x := by
  have h' : (((1 : ℚ) / (2 : ℚ) ^ n : ℚ) : ℝ) < (q : ℝ) := Rat.cast_strictMono h
  push_cast at h'
  linarith

private theorem inv_two_pow_lt_100000 (n : ℕ) (hn : 17 ≤ n) :
    (1 : ℚ) / (2 : ℚ) ^ n < (1 : ℚ) / 100000 := by
  have hlt : (100000 : ℚ) < (2 : ℚ) ^ n := by
    have h17 : (100000 : ℚ) < (2 : ℚ) ^ 17 := by norm_num
    exact lt_of_lt_of_le h17 (pow_le_pow_right₀ (by norm_num) hn)
  exact one_div_lt_one_div_of_lt (by norm_num) hlt

private theorem seven_le_akRangeL_E_BFT_at' (K2 : ℕ) :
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

/-- **Corollary 6 Base Global Assembly for Any Finite Non-Chain Poset (No `hmin2`)**:
For any finite non-chain poset `P` (including unique-minimum posets `1 ⊕ P₀`), assuming the
extremal-case disjunction `(1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)`,
`ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and
`AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT`, proves
`cBFT + etaStar L_BFT < posetBalance P` and `cBFT + 1 / 2^(2^(2^79)) < posetBalance P`.
Unique-minimum stripping (`min2Core_reduction`) discharges the two-minima condition
`2 ≤ (minElems (min2Core P)).card` on the core so `ACPPExtremalTripleCoreHyp` requires no
`hmin2` premise. -/
theorem global_base_bft_tower_any_nonchain {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hnc : ∃ x y : V, P.incomp x y)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P))
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT) :
    cBFT + (etaStar L_BFT : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 79)) < (posetBalance P : ℝ) := by
  suffices hstar : cBFT + (etaStar L_BFT : ℝ) < (posetBalance P : ℝ) by
    exact ⟨hstar, rat_cast_inv_two_pow_add_lt' (2 ^ (2 ^ 79))
      eps_star_three_level_tower_and_refute_two_level.2.1 hstar⟩
  have heta_lt_100k : etaStar L_BFT < (1 : ℚ) / 100000 :=
    lt_trans eps_star_three_level_tower_and_refute_two_level.2.2.1
      (lt_trans eps_star_three_level_tower_and_refute_two_level.2.2.2
        (inv_two_pow_lt_100000 80 (by decide)))
  have heta_lt_r : (etaStar L_BFT : ℝ) < (1 : ℝ) / 100000 := by
    have h : (etaStar L_BFT : ℝ) < ((1 / 100000 : ℚ) : ℝ) := Rat.cast_strictMono heta_lt_100k
    push_cast at h; exact h
  have hc_518 : cBFT + (1 : ℝ) / 100000 < (5 : ℝ) / 18 := by
    have hc_hi := cBFT_rat_bracket.2
    unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; linarith
  rcases base_large_width_bft_aux P hOP hHaqi with hw | hgt
  · by_cases h518 : (5 : ℚ) / 18 < posetBalance P
    · have h518_r : (5 : ℝ) / 18 < (posetBalance P : ℝ) := by
        have h : ((5 / 18 : ℚ) : ℝ) < (posetBalance P : ℝ) := Rat.cast_strictMono h518
        push_cast at h; exact h
      linarith
    · have hdeg_L : ∀ v : V, incompDeg P v ≤ L_BFT := fun v =>
        ((ak25b_range_bridge_specializations P).2.1 hw (le_of_not_gt h518) hAK v).1
      exact (acpp_small_range_poset_bridge_any_nonchain P L_BFT
        (seven_le_akRangeL_E_BFT_at' (K_BFT ^ 2)) hnc hdeg_L hACPP).2
  · linarith

/-- **Theorem 7(2) Tightened BFT Global Assembly for Any Finite Non-Chain Poset (No `hmin2`)**:
For any finite non-chain poset `P` (including unique-minimum posets `1 ⊕ P₀`), assuming the
extremal-case disjunction `(1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)`,
`ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and
`AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))`, proves
`cBFT + etaDagger L_BFT_dagger < posetBalance P` and
`cBFT + 1 / 2^(2^(2^66)) < posetBalance P`. Unique-minimum stripping (`min2Core_reduction`)
discharges the two-minima condition `2 ≤ (minElems (min2Core P)).card` on the core so
`ACPPExtremalTripleCoreHyp` requires no `hmin2` premise. -/
theorem global_bft_tower_any_nonchain {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hnc : ∃ x y : V, P.incomp x y)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P))
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))) :
    cBFT + (etaDagger L_BFT_dagger : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 66)) < (posetBalance P : ℝ) := by
  suffices hdag : cBFT + (etaDagger L_BFT_dagger : ℝ) < (posetBalance P : ℝ) by
    exact ⟨hdag, rat_cast_inv_two_pow_add_lt' (2 ^ (2 ^ 66)) eps_dagger_three_level_tower.1 hdag⟩
  have heta_lt_100k : etaDagger L_BFT_dagger < (1 : ℚ) / 100000 :=
    lt_trans eps_dagger_three_level_tower.2.1 (inv_two_pow_lt_100000 (2 ^ 66)
      (le_trans (by decide : 17 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 66))))
  have heta_lt_r : (etaDagger L_BFT_dagger : ℝ) < (1 : ℝ) / 100000 := by
    have h : (etaDagger L_BFT_dagger : ℝ) < ((1 / 100000 : ℚ) : ℝ) := Rat.cast_strictMono heta_lt_100k
    push_cast at h; exact h
  have hc_518 : cBFT + (1 : ℝ) / 100000 < (5 : ℝ) / 18 := by
    have hc_hi := cBFT_rat_bracket.2
    unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; linarith
  rcases tightened_large_width_bft_aux P hOP hHaqi with hw | hgt
  · by_cases h518 : (5 : ℚ) / 18 < posetBalance P
    · have h518_r : (5 : ℝ) / 18 < (posetBalance P : ℝ) := by
        have h : ((5 / 18 : ℚ) : ℝ) < (posetBalance P : ℝ) := Rat.cast_strictMono h518
        push_cast at h; exact h
      linarith
    · have hdeg_L : ∀ v : V, incompDeg P v ≤ L_BFT_dagger := fun v =>
        ((ak25b_range_bridge_specializations P).2.2.1 hw (le_of_not_gt h518) hAK v).1
      exact (acpp_small_range_poset_bridge_any_nonchain P L_BFT_dagger
        (seven_le_akRangeL_E_BFT_at' (K_BFT_dagger ^ 2)) hnc hdeg_L hACPP).1
  · linarith

/-- **Theorem 7(2) Tightened `+10⁻⁵` Global Assembly for Any Finite Non-Chain Poset (No `hmin2`)**:
For any finite non-chain poset `P` (including unique-minimum posets `1 ⊕ P₀`), assuming the
extremal-case disjunction `(1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)`,
`ACPPOrderPolytopeHyp P`, `HaqiIdealHyp V`, and
`AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2))`, proves
`cBFT + etaDagger L_BFT_dagger_1e5 < posetBalance P` and
`cBFT + 1 / 2^(2^(2^65)) < posetBalance P`. Unique-minimum stripping (`min2Core_reduction`)
discharges the two-minima condition `2 ≤ (minElems (min2Core P)).card` on the core so
`ACPPExtremalTripleCoreHyp` requires no `hmin2` premise. -/
theorem global_bft_tower_1e5_any_nonchain {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V)
    (hnc : ∃ x y : V, P.incomp x y)
    (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P))
    (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V)
    (hAK : AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2))) :
    cBFT + (etaDagger L_BFT_dagger_1e5 : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 65)) < (posetBalance P : ℝ) := by
  suffices hdag : cBFT + (etaDagger L_BFT_dagger_1e5 : ℝ) < (posetBalance P : ℝ) by
    exact ⟨hdag, rat_cast_inv_two_pow_add_lt' (2 ^ (2 ^ 65)) eps_dagger_three_level_tower.2.2.1 hdag⟩
  have heta_lt_100k : etaDagger L_BFT_dagger_1e5 < (1 : ℚ) / 100000 :=
    lt_trans eps_dagger_three_level_tower.2.2.2 (inv_two_pow_lt_100000 (2 ^ 65)
      (le_trans (by decide : 17 ≤ 2 ^ 5)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 65))))
  have heta_lt_r : (etaDagger L_BFT_dagger_1e5 : ℝ) < (1 : ℝ) / 100000 := by
    have h : (etaDagger L_BFT_dagger_1e5 : ℝ) < ((1 / 100000 : ℚ) : ℝ) := Rat.cast_strictMono heta_lt_100k
    push_cast at h; exact h
  have hc_518 : cBFT + (1 : ℝ) / 100000 < (5 : ℝ) / 18 := by
    have hc_hi := cBFT_rat_bracket.2
    unfold cBFTHi sqrt5Lo at hc_hi; push_cast at hc_hi; linarith
  rcases tightened_large_width_1e5_aux P hOP hHaqi with hw | hgt
  · by_cases h518 : (5 : ℚ) / 18 < posetBalance P
    · have h518_r : (5 : ℝ) / 18 < (posetBalance P : ℝ) := by
        have h : ((5 / 18 : ℚ) : ℝ) < (posetBalance P : ℝ) := Rat.cast_strictMono h518
        push_cast at h; exact h
      linarith
    · have hdeg_L : ∀ v : V, incompDeg P v ≤ L_BFT_dagger_1e5 := fun v =>
        ((ak25b_range_bridge_specializations P).2.2.2 hw (le_of_not_gt h518) hAK v).1
      exact (acpp_small_range_poset_bridge_any_nonchain P L_BFT_dagger_1e5
        (seven_le_akRangeL_E_BFT_at' (K_BFT_dagger_1e5 ^ 2)) hnc hdeg_L hACPP).1
  · linarith

end MissingAssemblies

end PosetBalance
