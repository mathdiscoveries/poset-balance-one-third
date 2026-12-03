/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Tactic

/-!
# Finite Posets, Linear Extensions, Pair Balance, and Order-Ideal DP Bridge

Foundational definitions and pure-kernel calibration witnesses for `PosetBalance`
(Kislitsyn–Fredman–Linial $\frac{1}{3}\text{--}\frac{2}{3}$ Poset Balance Conjecture).
Generated and checked by AI systems.

- `FinPoset V`: finite decidable partial orders grounded directly in Mathlib's `PartialOrder V`
  (`FinPoset.ofPartialOrder`), together with induced subposets, vertex deletion, order duality,
  poset isomorphism transport, ordinal sum (`FinPoset.ordinalSum`), parallel sum
  (`FinPoset.parallelSum`), single-pair order extension (`FinPoset.addOrder`), and a pure-kernel
  `Bool`-matrix constructor `FinPoset.ofBoolLt` on `Fin n`.
- `IsLinearExtension`, `linearExtensions`, `LinearExtension`, `extCount`, `pairBefore`,
  `tripleBefore`, `pairProb`, `pairBalance`, and `posetBalance` ($\delta(P)$).
- Non-vacuity theorem `extCount_pos : 0 < extCount P` proved constructively for every finite poset
  via single-vertex linear-extension lifting (`extendLinearExt`), plus exact integer
  cross-multiplied balance characterizations (`pairBalance_ge_one_third_iff`,
  `pairBalance_ge_eight_twentyfirsts_iff`).
- Exact $O(n^2 2^n)$ subset/order-ideal dynamic-programming engine (`dpExtCount_eq_extCount`)
  certified equal to `extCount` via maximal-element fiber decomposition, avoiding $n!$ permutation
  enumeration on `Fin 7`.
- Four non-vacuity calibration witnesses certified in pure kernel (`decide`, zero `native_decide`):
  1. `posetT` ($T = C_1 \sqcup C_2 = \mathbf{1} + \mathbf{2}$ on `Fin 3`): `extCount = 3`,
     tight `pairBefore 2 0 = 1` (`pairBalance = 1 / 3`).
  2. `posetN` ($N$-poset on `Fin 4`): `extCount = 5`, `pairBefore 0 1 = 2` (`pairBalance = 2 / 5`).
  3. `posetF5` ($F_5$ on `Fin 5`, exact $D = 2$ formula calibration witness):
     `extCount = 8 = 2 * (2 + 2) * (2 + 1) ^ (2 - 2)` and `tripleBefore 1 3 2 = 2`
     (note every positive eligible triple in $F_5$ has count $\ge 2$, so $e(F_5)/t \le 4$
     and this certifies the exact value $e(F_5) = \texttt{totalSlotBound } 2$ rather than
     sharpness of the universal $D = 2$ slot factor $8$).
  4. `posetSP7` ($(T \oplus T) + \mathbf{1}$ on `Fin 7`, sharp series-parallel second minimum):
     `extCount = 63`, `pairBefore 6 2 = 24`, and `pairBalance = 8 / 21`.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u v

section CorePoset

/-- A decidable partial order structure on `V` storing the order relations, axioms, and
decidability witnesses directly as fields. Storing the axioms directly (rather than exposing a
project-local `PartialOrder V` projection) allows multiple distinct posets on the same finite
carrier without typeclass diamonds or orphan library-class projections. -/
structure FinPoset (V : Type u) where
  le : V → V → Prop
  lt : V → V → Prop
  le_refl : ∀ x : V, le x x
  le_trans : ∀ {x y z : V}, le x y → le y z → le x z
  le_antisymm : ∀ {x y : V}, le x y → le y x → x = y
  lt_iff_le_not_ge : ∀ x y : V, lt x y ↔ le x y ∧ ¬ le y x
  decLe : DecidableRel le
  decLt : DecidableRel lt

/-- Canonical `FinPoset V` from any Mathlib `PartialOrder V` with decidable relations. -/
def FinPoset.ofPartialOrder (V : Type u) [inst : PartialOrder V]
    [dle : DecidableLE V] [dlt : DecidableLT V] : FinPoset V where
  le := inst.le
  lt := inst.lt
  le_refl := inst.le_refl
  le_trans := fun hxy hyz => inst.le_trans _ _ _ hxy hyz
  le_antisymm := fun hxy hyx => inst.le_antisymm _ _ hxy hyx
  lt_iff_le_not_ge := inst.lt_iff_le_not_ge
  decLe := dle
  decLt := dlt

theorem FinPoset.ofPartialOrder_lt (V : Type u) [inst : PartialOrder V]
    [dle : DecidableLE V] [dlt : DecidableLT V] (x y : V) :
    (FinPoset.ofPartialOrder V).lt x y ↔ x < y := Iff.rfl

variable {V : Type u}

instance instDecidableFinPosetLe (P : FinPoset V) (x y : V) : Decidable (P.le x y) :=
  P.decLe x y

instance instDecidableFinPosetLt (P : FinPoset V) (x y : V) : Decidable (P.lt x y) :=
  P.decLt x y

theorem FinPoset.le_of_lt (P : FinPoset V) {x y : V} (h : P.lt x y) : P.le x y :=
  ((P.lt_iff_le_not_ge x y).mp h).1

theorem FinPoset.not_le_of_lt (P : FinPoset V) {x y : V} (h : P.lt x y) : ¬ P.le y x :=
  ((P.lt_iff_le_not_ge x y).mp h).2

theorem FinPoset.lt_irrefl (P : FinPoset V) (x : V) : ¬ P.lt x x :=
  fun h => ((P.lt_iff_le_not_ge x x).mp h).2 (P.le_refl x)

theorem FinPoset.ne_of_lt (P : FinPoset V) {x y : V} (h : P.lt x y) : x ≠ y := by
  rintro rfl
  exact P.lt_irrefl x h

theorem FinPoset.lt_of_le_of_ne (P : FinPoset V) {x y : V}
    (hle : P.le x y) (hne : x ≠ y) : P.lt x y := by
  rw [P.lt_iff_le_not_ge]
  exact ⟨hle, fun hyx => hne (P.le_antisymm hle hyx)⟩

theorem FinPoset.le_iff_eq_or_lt (P : FinPoset V) {x y : V} :
    P.le x y ↔ x = y ∨ P.lt x y := by
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (P.lt_of_le_of_ne h hxy)
  · rintro (rfl | h)
    · exact P.le_refl x
    · exact P.le_of_lt h

theorem FinPoset.lt_trans (P : FinPoset V) {x y z : V}
    (hxy : P.lt x y) (hyz : P.lt y z) : P.lt x z :=
  (P.lt_iff_le_not_ge x z).mpr
    ⟨P.le_trans ((P.lt_iff_le_not_ge x y).mp hxy).1 ((P.lt_iff_le_not_ge y z).mp hyz).1,
     fun hzx => ((P.lt_iff_le_not_ge y z).mp hyz).2
       (P.le_trans hzx ((P.lt_iff_le_not_ge x y).mp hxy).1)⟩

theorem FinPoset.lt_of_le_of_lt (P : FinPoset V) {x y z : V}
    (hxy : P.le x y) (hyz : P.lt y z) : P.lt x z :=
  (P.lt_iff_le_not_ge x z).mpr
    ⟨P.le_trans hxy (P.le_of_lt hyz),
     fun hzx => P.not_le_of_lt hyz (P.le_trans hzx hxy)⟩

theorem FinPoset.lt_of_lt_of_le (P : FinPoset V) {x y z : V}
    (hxy : P.lt x y) (hyz : P.le y z) : P.lt x z :=
  (P.lt_iff_le_not_ge x z).mpr
    ⟨P.le_trans (P.le_of_lt hxy) hyz,
     fun hzx => P.not_le_of_lt hxy (P.le_trans hyz hzx)⟩

theorem FinPoset.lt_asymm (P : FinPoset V) {x y : V} (h : P.lt x y) : ¬ P.lt y x :=
  fun hyx => P.lt_irrefl x (P.lt_trans h hyx)

/-- Distinct elements $x, y \in V$ are incomparable in $P$ ($x \parallel_P y$). -/
def FinPoset.incomp [DecidableEq V] (P : FinPoset V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ P.lt x y ∧ ¬ P.lt y x

instance instDecidableFinPosetIncomp [DecidableEq V] (P : FinPoset V) (x y : V) :
    Decidable (P.incomp x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ ¬ P.lt x y ∧ ¬ P.lt y x))

theorem FinPoset.incomp_irrefl [DecidableEq V] (P : FinPoset V) (x : V) :
    ¬ P.incomp x x :=
  fun h => h.1 rfl

theorem FinPoset.incomp_symm [DecidableEq V] (P : FinPoset V) {x y : V}
    (h : P.incomp x y) : P.incomp y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem FinPoset.lt_or_gt_or_incomp_of_ne [DecidableEq V] (P : FinPoset V)
    {x y : V} (hne : x ≠ y) : P.lt x y ∨ P.lt y x ∨ P.incomp x y := by
  by_cases hxy : P.lt x y
  · exact Or.inl hxy
  · by_cases hyx : P.lt y x
    · exact Or.inr (Or.inl hyx)
    · exact Or.inr (Or.inr ⟨hne, hxy, hyx⟩)

/-- Construct a `FinPoset V` from any irreflexive, transitive decidable strict relation. -/
def FinPoset.ofStrictRel [DecidableEq V] (r : V → V → Prop) (dr : DecidableRel r)
    (hirr : ∀ x, ¬ r x x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z) : FinPoset V where
  le := fun x y => x = y ∨ r x y
  lt := r
  le_refl := fun _ => Or.inl rfl
  le_trans := fun hxy hyz =>
    hxy.elim (fun h => h ▸ hyz)
      (fun hxy => hyz.elim (fun h => h ▸ Or.inr hxy) (fun hyz => Or.inr (htrans hxy hyz)))
  le_antisymm := fun {x _} hxy hyx =>
    hxy.elim id
      (fun hxy => hyx.elim Eq.symm (fun hyx => False.elim (hirr x (htrans hxy hyx))))
  lt_iff_le_not_ge := fun x _ =>
    ⟨fun h => ⟨Or.inr h, fun hge =>
        hge.elim (fun heq => hirr x (heq ▸ h)) (fun hyx => hirr x (htrans h hyx))⟩,
     fun ⟨hle, hnot⟩ =>
        hle.elim (fun heq => False.elim (hnot (Or.inl heq.symm))) id⟩
  decLe := fun a b => @instDecidableOr (a = b) (r a b) inferInstance (dr a b)
  decLt := dr

@[simp]
theorem FinPoset.ofStrictRel_lt [DecidableEq V] (r : V → V → Prop) (dr : DecidableRel r)
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z) (x y : V) :
    (FinPoset.ofStrictRel r dr hirr htrans).lt x y ↔ r x y := Iff.rfl

/-- Order dual $P^{\mathrm{op}}$ reversing $<_P$. -/
def FinPoset.dual (P : FinPoset V) : FinPoset V where
  le := fun x y => P.le y x
  lt := fun x y => P.lt y x
  le_refl := fun x => P.le_refl x
  le_trans := fun h1 h2 => P.le_trans h2 h1
  le_antisymm := fun h1 h2 => P.le_antisymm h2 h1
  lt_iff_le_not_ge := fun x y => P.lt_iff_le_not_ge y x
  decLe := fun x y => P.decLe y x
  decLt := fun x y => P.decLt y x

@[simp]
theorem FinPoset.dual_lt (P : FinPoset V) (x y : V) :
    P.dual.lt x y ↔ P.lt y x := Iff.rfl

/-- Induced subposet $P[S]$ on a subtype `{x : V // p x}`. -/
def FinPoset.subposet (P : FinPoset V) (p : V → Prop) : FinPoset {x : V // p x} where
  le := fun x y => P.le x.val y.val
  lt := fun x y => P.lt x.val y.val
  le_refl := fun x => P.le_refl x.val
  le_trans := fun h1 h2 => P.le_trans h1 h2
  le_antisymm := fun h1 h2 => Subtype.ext (P.le_antisymm h1 h2)
  lt_iff_le_not_ge := fun x y => P.lt_iff_le_not_ge x.val y.val
  decLe := fun x y => P.decLe x.val y.val
  decLt := fun x y => P.decLt x.val y.val

@[simp]
theorem FinPoset.subposet_lt (P : FinPoset V) (p : V → Prop)
    (x y : {x : V // p x}) : (P.subposet p).lt x y ↔ P.lt x.val y.val := Iff.rfl

/-- Induced subposet on a `Finset V`. -/
abbrev FinPoset.induce (P : FinPoset V) (S : Finset V) : FinPoset {x : V // x ∈ S} :=
  P.subposet (fun x => x ∈ S)

/-- Induced subposet $P \setminus \{t\}$ deleting a single vertex $t \in V$. -/
abbrev FinPoset.deleteVertex (P : FinPoset V) (t : V) : FinPoset {x : V // x ≠ t} :=
  P.subposet (fun x => x ≠ t)

/-- Transport a `FinPoset` across a bijection `e : V₁ ≃ V₂`. -/
def FinPoset.equivCongr {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂) (P : FinPoset V₁) :
    FinPoset V₂ where
  le := fun x y => P.le (e.symm x) (e.symm y)
  lt := fun x y => P.lt (e.symm x) (e.symm y)
  le_refl := fun x => P.le_refl (e.symm x)
  le_trans := fun h1 h2 => P.le_trans h1 h2
  le_antisymm := fun h1 h2 => e.symm.injective (P.le_antisymm h1 h2)
  lt_iff_le_not_ge := fun x y => P.lt_iff_le_not_ge (e.symm x) (e.symm y)
  decLe := fun x y => P.decLe (e.symm x) (e.symm y)
  decLt := fun x y => P.decLt (e.symm x) (e.symm y)

@[simp]
theorem FinPoset.equivCongr_lt {V₁ : Type u} {V₂ : Type v} (e : V₁ ≃ V₂) (P : FinPoset V₁)
    (x y : V₂) : (P.equivCongr e).lt x y ↔ P.lt (e.symm x) (e.symm y) := Iff.rfl

/-- Single-pair order extension $P + (x < y)$ when $\neg(y \le_P x)$:
$a <_{xy} b \iff a <_P b \lor (a \le_P x \land y \le_P b)$. -/
def FinPoset.addOrder [DecidableEq V] (P : FinPoset V) (x y : V)
    (hnot : ¬ P.le y x) : FinPoset V :=
  FinPoset.ofStrictRel
    (fun a b => P.lt a b ∨ (P.le a x ∧ P.le y b))
    (fun _ _ => inferInstance)
    (fun a h => by
      rcases h with hlt | ⟨hax, hya⟩
      · exact P.lt_irrefl a hlt
      · exact hnot (P.le_trans hya hax))
    (fun {a b c} hab hbc => by
      rcases hab with hab | ⟨hax, hyb⟩
      · rcases hbc with hbc | ⟨hbx, hyc⟩
        · exact Or.inl (P.lt_trans hab hbc)
        · exact Or.inr ⟨P.le_trans (P.le_of_lt hab) hbx, hyc⟩
      · rcases hbc with hbc | ⟨hbx, hyc⟩
        · exact Or.inr ⟨hax, P.le_trans hyb (P.le_of_lt hbc)⟩
        · exact False.elim (hnot (P.le_trans hyb hbx)))

@[simp]
theorem FinPoset.addOrder_lt [DecidableEq V] (P : FinPoset V) (x y : V)
    (hnot : ¬ P.le y x) (a b : V) :
    (P.addOrder x y hnot).lt a b ↔ P.lt a b ∨ (P.le a x ∧ P.le y b) := Iff.rfl

/-- Pure-kernel `Bool` check that `ltB : Fin n → Fin n → Bool` is irreflexive and transitive. -/
def isStrictPosetBool {n : ℕ} (ltB : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !(ltB i i)) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      !(ltB i j) || (List.finRange n).all (fun k => !(ltB j k) || ltB i k)))

theorem isStrictPosetBool_irrefl {n : ℕ} {ltB : Fin n → Fin n → Bool}
    (h : isStrictPosetBool ltB = true) (i : Fin n) : ¬ (ltB i i = true) := by
  intro hi
  unfold isStrictPosetBool at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 i (List.mem_finRange i)
  simp [hi] at h1

theorem isStrictPosetBool_trans {n : ℕ} {ltB : Fin n → Fin n → Bool}
    (h : isStrictPosetBool ltB = true) {i j k : Fin n}
    (hij : ltB i j = true) (hjk : ltB j k = true) : ltB i k = true := by
  unfold isStrictPosetBool at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h2 := h.2 i (List.mem_finRange i)
  rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_finRange j)
  rw [hij, Bool.not_true, Bool.false_or, List.all_eq_true] at h3
  have h4 := h3 k (List.mem_finRange k)
  rw [hjk, Bool.not_true, Bool.false_or] at h4
  exact h4

/-- Construct a `FinPoset (Fin n)` from a certified `Bool` strict-order matrix. -/
def FinPoset.ofBoolLt {n : ℕ} (ltB : Fin n → Fin n → Bool)
    (h : isStrictPosetBool ltB = true) : FinPoset (Fin n) :=
  FinPoset.ofStrictRel (fun i j => ltB i j = true) (fun _ _ => inferInstance)
    (isStrictPosetBool_irrefl h) (isStrictPosetBool_trans h)

@[simp]
theorem FinPoset.ofBoolLt_lt {n : ℕ} (ltB : Fin n → Fin n → Bool)
    (h : isStrictPosetBool ltB = true) (i j : Fin n) :
    (FinPoset.ofBoolLt ltB h).lt i j ↔ ltB i j = true := Iff.rfl

end CorePoset

section PermHelpers

/-- Compress `Fin (m + 1) \ {p}` strictly monotonically onto `Fin m`. -/
def compressFin {m : ℕ} (p k : Fin (m + 1)) (hk : k ≠ p) : Fin m :=
  if hlt : k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

theorem val_compressFin {m : ℕ} (p k : Fin (m + 1)) (hk : k ≠ p) :
    (compressFin p k hk).val = if k.val < p.val then k.val else k.val - 1 := by
  unfold compressFin
  split_ifs <;> rfl

theorem compressFin_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    compressFin p (p.succAbove i) (Fin.succAbove_ne p i) = i := by
  ext
  rw [val_compressFin]
  by_cases hlt : i.castSucc < p
  · have hval : (p.succAbove i).val = i.val := by simp [Fin.succAbove_of_castSucc_lt p i hlt]
    have hlt' : i.val < p.val := hlt
    rw [hval]
    simp only [hlt', ↓reduceIte]
  · have hge : p ≤ i.castSucc := le_of_not_gt hlt
    have hval : (p.succAbove i).val = i.val + 1 := by simp [Fin.succAbove_of_le_castSucc p i hge]
    have hge' : p.val ≤ i.val := hge
    rw [hval]
    split_ifs with hbad
    · omega
    · simp

theorem succAbove_compressFin {m : ℕ} (p k : Fin (m + 1)) (hk : k ≠ p) :
    p.succAbove (compressFin p k hk) = k := by
  have hne : k.val ≠ p.val := fun h => hk (Fin.ext h)
  ext
  by_cases hlt : k.val < p.val
  · have h1 : compressFin p k hk = ⟨k.val, by omega⟩ := by simp [compressFin, hlt]
    have h2 : (⟨k.val, by omega⟩ : Fin m).castSucc < p := hlt
    rw [h1, Fin.succAbove_of_castSucc_lt p _ h2]
    rfl
  · have h1 : compressFin p k hk = ⟨k.val - 1, by omega⟩ := by simp [compressFin, hlt]
    have h2 : p ≤ (⟨k.val - 1, by omega⟩ : Fin m).castSucc := by
      change p.val ≤ k.val - 1
      omega
    rw [h1, Fin.succAbove_of_le_castSucc p _ h2]
    change (k.val - 1) + 1 = k.val
    omega

theorem compressFin_strictMono {m : ℕ} (p k₁ k₂ : Fin (m + 1))
    (hk₁ : k₁ ≠ p) (hk₂ : k₂ ≠ p) (hlt : k₁ < k₂) :
    compressFin p k₁ hk₁ < compressFin p k₂ hk₂ := by
  rw [← Fin.succAbove_lt_succAbove_iff (p := p),
    succAbove_compressFin, succAbove_compressFin]
  exact hlt

/-- Equiv `{u : V // u ≠ t} ≃ Fin m` induced by restricting `σ : V ≃ Fin (m + 1)` away from `t`. -/
def restrictEquivAt {V : Type u} [DecidableEq V] {m : ℕ} (t : V) (σ : V ≃ Fin (m + 1)) :
    {u : V // u ≠ t} ≃ Fin m where
  toFun u := compressFin (σ t) (σ u.val) (fun h => u.property (σ.injective h))
  invFun i := ⟨σ.symm ((σ t).succAbove i), fun h =>
    Fin.succAbove_ne (σ t) i (σ.symm_apply_eq.mp h)⟩
  left_inv u := Subtype.ext (by
    change σ.symm ((σ t).succAbove (compressFin (σ t) (σ u.val) _)) = u.val
    rw [succAbove_compressFin, Equiv.symm_apply_apply])
  right_inv i := by
    change compressFin (σ t) (σ (σ.symm ((σ t).succAbove i))) _ = i
    generalize_proofs hne
    revert hne
    rw [Equiv.apply_symm_apply]
    intro hne
    exact compressFin_succAbove (σ t) i

/-- Reconstruct `σ : V ≃ Fin (m + 1)` from its restriction `τ : {u // u ≠ t} ≃ Fin m` and slot `p`. -/
def insertEquivAt {V : Type u} [DecidableEq V] {m : ℕ} (t : V)
    (τ : {u : V // u ≠ t} ≃ Fin m) (p : Fin (m + 1)) :
    V ≃ Fin (m + 1) where
  toFun v := if h : v = t then p else p.succAbove (τ ⟨v, h⟩)
  invFun k := if hk : k = p then t else (τ.symm (compressFin p k hk)).val
  left_inv v := by
    by_cases hv : v = t
    · subst hv; simp
    · simp [hv, Fin.succAbove_ne, compressFin_succAbove]
  right_inv k := by
    by_cases hk : k = p
    · subst hk; simp
    · have hne : (τ.symm (compressFin p k hk)).val ≠ t := (τ.symm _).property
      simp [hk, hne, succAbove_compressFin]

theorem insertEquivAt_restrictEquivAt {V : Type u} [DecidableEq V] {m : ℕ}
    (t : V) (σ : V ≃ Fin (m + 1)) :
    insertEquivAt t (restrictEquivAt t σ) (σ t) = σ := by
  ext v
  simp only [insertEquivAt, restrictEquivAt, Equiv.coe_fn_mk]
  split_ifs with hv
  · subst hv; rfl
  · rw [succAbove_compressFin]

theorem restrictEquivAt_insertEquivAt {V : Type u} [DecidableEq V] {m : ℕ} (t : V)
    (τ : {u : V // u ≠ t} ≃ Fin m) (p : Fin (m + 1)) :
    restrictEquivAt t (insertEquivAt t τ p) = τ := by
  ext u
  have hu : u.val ≠ t := u.property
  have h1 : insertEquivAt t τ p t = p := by simp [insertEquivAt]
  have h2 : insertEquivAt t τ p u.val = p.succAbove (τ u) := by simp [insertEquivAt, hu]
  have hgoal : compressFin (insertEquivAt t τ p t) (insertEquivAt t τ p u.val)
      (fun h => hu ((insertEquivAt t τ p).injective h)) = τ u := by
    generalize_proofs hne
    revert hne
    rw [h1, h2]
    intro hne
    exact compressFin_succAbove p (τ u)
  exact congrArg Fin.val hgoal

end PermHelpers

section LinearExtensions

/-- A bijection `σ : V ≃ Fin (Fintype.card V)` is a linear extension of `P` if every strict
comparability `x <_P y` maps to `σ x < σ y`. -/
def IsLinearExtension {V : Type u} [Fintype V] (P : FinPoset V)
    (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ x y : V, P.lt x y → σ x < σ y

instance instDecidableIsLinearExtension {V : Type u} [Fintype V] (P : FinPoset V)
    (σ : V ≃ Fin (Fintype.card V)) : Decidable (IsLinearExtension P σ) :=
  inferInstanceAs (Decidable (∀ x y : V, P.lt x y → σ x < σ y))

theorem IsLinearExtension.mono_le {V : Type u} [Fintype V] {P : FinPoset V}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsLinearExtension P σ) {x y : V}
    (h : P.le x y) : σ x ≤ σ y := by
  rcases P.le_iff_eq_or_lt.mp h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (hσ x y hlt)

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The `Finset` of all linear extensions of `P`. -/
def linearExtensions (P : FinPoset V) : Finset (V ≃ Fin (Fintype.card V)) :=
  Finset.univ.filter (IsLinearExtension P)

/-- Subtype of linear extensions of `P`. -/
abbrev LinearExtension (P : FinPoset V) : Type u :=
  {σ : V ≃ Fin (Fintype.card V) // IsLinearExtension P σ}

@[simp]
theorem mem_linearExtensions {P : FinPoset V} {σ : V ≃ Fin (Fintype.card V)} :
    σ ∈ linearExtensions P ↔ IsLinearExtension P σ := by
  simp [linearExtensions]

/-- Number of linear extensions $e(P)$ of a finite poset $P$. -/
def extCount (P : FinPoset V) : ℕ :=
  (linearExtensions P).card

theorem card_linearExtension_eq_extCount (P : FinPoset V) :
    Fintype.card (LinearExtension P) = extCount P := by
  simpa [extCount, linearExtensions] using Fintype.card_subtype (IsLinearExtension P)

/-- Number of linear extensions of $P$ in which $x$ precedes $y$ ($\#\{\sigma \mid \sigma x < \sigma y\}$). -/
def pairBefore (P : FinPoset V) (x y : V) : ℕ :=
  ((linearExtensions P).filter (fun σ => σ x < σ y)).card

/-- Number of linear extensions of $P$ in which $y$ precedes $w$ and $w$ precedes $x$. -/
def tripleBefore (P : FinPoset V) (y w x : V) : ℕ :=
  ((linearExtensions P).filter (fun σ => σ y < σ w ∧ σ w < σ x)).card

theorem card_deleteVertex_add_one (t : V) :
    Fintype.card {u : V // u ≠ t} + 1 = Fintype.card V := by
  let eErase : {u : V // u ≠ t} ≃ {u : V // u ∈ (Finset.univ : Finset V).erase t} :=
    { toFun := fun u => ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ u.val⟩⟩
      invFun := fun u => ⟨u.val, (Finset.mem_erase.mp u.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr eErase, Fintype.card_coe,
    Finset.card_erase_add_one (Finset.mem_univ t), Finset.card_univ]

theorem restrictEquivAt_isLinearExtension (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    IsLinearExtension (P.deleteVertex t)
      (restrictEquivAt t (σ.val.trans (finCongr (card_deleteVertex_add_one t).symm))) := by
  let σ' := σ.val.trans (finCongr (card_deleteVertex_add_one t).symm)
  intro x y hxy
  have hlt : σ' x.val < σ' y.val := σ.property x.val y.val hxy
  exact compressFin_strictMono (σ' t) (σ' x.val) (σ' y.val)
    (fun h => x.property (σ'.injective h))
    (fun h => y.property (σ'.injective h)) hlt

/-- Restrict a linear extension of `P` to `P.deleteVertex t`. -/
def restrictLinearExt (P : FinPoset V) (t : V) (σ : LinearExtension P) :
    LinearExtension (P.deleteVertex t) :=
  ⟨restrictEquivAt t (σ.val.trans (finCongr (card_deleteVertex_add_one t).symm)),
   restrictEquivAt_isLinearExtension P t σ⟩

/-- Canonical slot at which `t` can be validly inserted into `τ : LinearExtension (P.deleteVertex t)`:
immediately after all `P`-predecessors of `t`. -/
def canonicalInsertSlot (P : FinPoset V) (t : V)
    (τ : LinearExtension (P.deleteVertex t)) : Fin (Fintype.card {u : V // u ≠ t} + 1) :=
  let preds := (Finset.univ : Finset {u : V // u ≠ t}).filter (fun u => P.lt u.val t)
  if h : preds.Nonempty then
    ⟨(preds.image (fun u => (τ.val u).val)).max' (h.image _) + 1, by
      rcases Finset.mem_image.mp
        (Finset.max'_mem (preds.image (fun u => (τ.val u).val)) (h.image _)) with ⟨u, _, hu_eq⟩
      rw [← hu_eq]
      exact Nat.succ_lt_succ (τ.val u).isLt⟩
  else
    ⟨0, Nat.succ_pos _⟩

theorem insertCanonical_isLinearExtension (P : FinPoset V) (t : V)
    (τ : LinearExtension (P.deleteVertex t)) :
    IsLinearExtension P
      ((insertEquivAt t τ.val (canonicalInsertSlot P t τ)).trans
        (finCongr (card_deleteVertex_add_one t))) := by
  let p := canonicalInsertSlot P t τ
  let σ' := insertEquivAt t τ.val p
  intro x y hxy
  change σ' x < σ' y
  by_cases hx : x = t
  · subst hx
    have hy : y ≠ x := (P.ne_of_lt hxy).symm
    let uy : {u : V // u ≠ x} := ⟨y, hy⟩
    have h1 : σ' x = p := by simp [σ', insertEquivAt]
    have h2 : σ' y = p.succAbove (τ.val uy) := by simp [σ', insertEquivAt, hy, uy]
    rw [h1, h2]
    let preds := (Finset.univ : Finset {u : V // u ≠ x}).filter (fun u => P.lt u.val x)
    by_cases hne : preds.Nonempty
    · have hp : p.val = (preds.image (fun u => (τ.val u).val)).max' (hne.image _) + 1 := by
        simp [p, canonicalInsertSlot, hne, preds]
      rcases Finset.mem_image.mp
        (Finset.max'_mem (preds.image (fun u => (τ.val u).val)) (hne.image _)) with ⟨u0, hu0, hmax⟩
      have hu0_lt : P.lt u0.val x := (Finset.mem_filter.mp hu0).2
      have hu0_uy : P.lt u0.val uy.val := P.lt_trans hu0_lt hxy
      have hτlt : (τ.val u0).val < (τ.val uy).val := τ.property u0 uy hu0_uy
      have hple : p ≤ (τ.val uy).castSucc := by
        change p.val ≤ (τ.val uy).val
        omega
      rw [Fin.succAbove_of_le_castSucc p (τ.val uy) hple]
      change p.val < (τ.val uy).val + 1
      omega
    · have hp0 : p = ⟨0, Nat.succ_pos _⟩ := by simp [p, canonicalInsertSlot, hne, preds]
      rw [hp0]
      have h0le : (⟨0, Nat.succ_pos _⟩ : Fin (Fintype.card {u : V // u ≠ x} + 1)) ≤
          (τ.val uy).castSucc := Fin.zero_le _
      rw [Fin.succAbove_of_le_castSucc _ _ h0le]
      exact Fin.succ_pos _
  · by_cases hy : y = t
    · subst hy
      let ux : {u : V // u ≠ y} := ⟨x, hx⟩
      have h1 : σ' x = p.succAbove (τ.val ux) := by simp [σ', insertEquivAt, hx, ux]
      have h2 : σ' y = p := by simp [σ', insertEquivAt]
      rw [h1, h2]
      let preds := (Finset.univ : Finset {u : V // u ≠ y}).filter (fun u => P.lt u.val y)
      have hux_mem : ux ∈ preds := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hne : preds.Nonempty := ⟨ux, hux_mem⟩
      let fn : {u : V // u ≠ y} → ℕ := fun u => (τ.val u).val
      have hle_max : fn ux ≤ (preds.image fn).max' (hne.image fn) :=
        Finset.le_max' (preds.image fn) (fn ux) (Finset.mem_image_of_mem fn hux_mem)
      have hpval : p.val = (preds.image fn).max' (hne.image fn) + 1 := by
        simp [p, canonicalInsertSlot, hne, preds, fn]
      have hlt_p : (τ.val ux).castSucc < p := by
        change fn ux < p.val
        omega
      rw [Fin.succAbove_of_castSucc_lt p (τ.val ux) hlt_p]
      exact hlt_p
    · let ux : {u : V // u ≠ t} := ⟨x, hx⟩
      let uy : {u : V // u ≠ t} := ⟨y, hy⟩
      have h1 : σ' x = p.succAbove (τ.val ux) := by simp [σ', insertEquivAt, hx, ux]
      have h2 : σ' y = p.succAbove (τ.val uy) := by simp [σ', insertEquivAt, hy, uy]
      rw [h1, h2]
      exact Fin.succAbove_lt_succAbove_iff.mpr (τ.property ux uy hxy)

/-- Every linear extension of `P.deleteVertex t` extends injectively to a linear extension of `P`. -/
def extendLinearExt (P : FinPoset V) (t : V) (τ : LinearExtension (P.deleteVertex t)) :
    LinearExtension P :=
  ⟨(insertEquivAt t τ.val (canonicalInsertSlot P t τ)).trans
     (finCongr (card_deleteVertex_add_one t)),
   insertCanonical_isLinearExtension P t τ⟩

theorem restrictLinearExt_extendLinearExt (P : FinPoset V) (t : V)
    (τ : LinearExtension (P.deleteVertex t)) :
    restrictLinearExt P t (extendLinearExt P t τ) = τ := by
  apply Subtype.ext
  unfold restrictLinearExt extendLinearExt
  dsimp only
  have hcomp :
      ((insertEquivAt t τ.val (canonicalInsertSlot P t τ)).trans
        (finCongr (card_deleteVertex_add_one t))).trans
        (finCongr (card_deleteVertex_add_one t).symm) =
      insertEquivAt t τ.val (canonicalInsertSlot P t τ) := by
    ext v; simp
  rw [hcomp]
  exact restrictEquivAt_insertEquivAt t τ.val (canonicalInsertSlot P t τ)

/-- Deleting a vertex never increases the linear-extension count: $e(P \setminus \{t\}) \le e(P)$. -/
theorem extCount_deleteVertex_le (P : FinPoset V) (t : V) :
    extCount (P.deleteVertex t) ≤ extCount P := by
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount]
  exact Fintype.card_le_of_injective (extendLinearExt P t)
    (Function.LeftInverse.injective (restrictLinearExt_extendLinearExt P t))

/-- **Szpilrajn / Finite Non-Vacuity Theorem**: Every finite poset has at least one linear extension
(`0 < extCount P`). -/
theorem extCount_pos (P : FinPoset V) : 0 < extCount P := by
  suffices ∀ (n : ℕ) (W : Type u) [Fintype W] [DecidableEq W]
      (Q : FinPoset W), Fintype.card W = n → 0 < extCount Q by
    exact this (Fintype.card V) V P rfl
  intro n
  induction n with
  | zero =>
    intro W _ _ Q hcard
    have hempty : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    let e0 : W ≃ Fin (Fintype.card W) :=
      (@Equiv.equivOfIsEmpty W (Fin 0) hempty inferInstance).trans (finCongr hcard.symm)
    have he0 : e0 ∈ linearExtensions Q := by
      rw [mem_linearExtensions]
      intro x
      exact hempty.elim x
    exact Finset.card_pos.mpr ⟨e0, he0⟩
  | succ m ih =>
    intro W _ _ Q hcard
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    let t : W := Classical.choice hne
    have hcard_del : Fintype.card {u : W // u ≠ t} = m := by
      have := card_deleteVertex_add_one t
      omega
    have hpos_del : 0 < extCount (Q.deleteVertex t) :=
      ih {u : W // u ≠ t} (Q.deleteVertex t) hcard_del
    exact lt_of_lt_of_le hpos_del (extCount_deleteVertex_le Q t)

theorem extCount_ne_zero (P : FinPoset V) : extCount P ≠ 0 :=
  Nat.ne_of_gt (extCount_pos P)

/-- Transporting `P` across `e : V₁ ≃ V₂` preserves `extCount`. -/
theorem extCount_equivCongr {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (P : FinPoset V₁) :
    extCount (P.equivCongr e) = extCount P := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount]
  refine Fintype.card_congr
    { toFun := fun σ => ⟨e.trans (σ.val.trans (finCongr hcard.symm)),
        fun x y hxy => by
          have hlt : (P.equivCongr e).lt (e x) (e y) := by simpa using hxy
          exact σ.property (e x) (e y) hlt⟩
      invFun := fun σ => ⟨e.symm.trans (σ.val.trans (finCongr hcard)),
        fun x y hxy => σ.property (e.symm x) (e.symm y) hxy⟩
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }

/-- Inducing onto any subset $S \subseteq V$ satisfies $e(P[S]) \le e(P)$. -/
theorem extCount_subposet_le (P : FinPoset V) (p : V → Prop) [DecidablePred p] :
    extCount (P.subposet p) ≤ extCount P := by
  suffices ∀ (k : ℕ) (W : Type u) [Fintype W] [DecidableEq W]
      (Q : FinPoset W) (q : W → Prop) [DecidablePred q],
      Fintype.card {w : W // ¬ q w} = k → extCount (Q.subposet q) ≤ extCount Q by
    exact this (Fintype.card {w : V // ¬ p w}) V P p rfl
  intro k
  induction k with
  | zero =>
    intro W _ _ Q q _ hk
    have hall : ∀ w : W, q w := by
      intro w
      by_contra hnq
      have hpos : 0 < Fintype.card {w : W // ¬ q w} :=
        Fintype.card_pos_iff.mpr ⟨⟨w, hnq⟩⟩
      omega
    let eSub : {w : W // q w} ≃ W :=
      { toFun := Subtype.val
        invFun := fun w => ⟨w, hall w⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcongr : (Q.subposet q).equivCongr eSub = Q := by
      cases Q
      rfl
    rw [← extCount_equivCongr eSub (Q.subposet q), hcongr]
  | succ m ih =>
    intro W _ _ Q q _ hk
    have hne : Nonempty {w : W // ¬ q w} := Fintype.card_pos_iff.mp (by omega)
    let t := (Classical.choice hne).val
    have ht : ¬ q t := (Classical.choice hne).property
    let q' : {u : W // u ≠ t} → Prop := fun u => q u.val
    have hk' : Fintype.card {u : {u : W // u ≠ t} // ¬ q' u} = m := by
      let eCompl : {u : {u : W // u ≠ t} // ¬ q' u} ≃
          {z : {w : W // ¬ q w} // z ≠ ⟨t, ht⟩} :=
        { toFun := fun z => ⟨⟨z.val.val, z.property⟩, fun h => z.val.property (congrArg Subtype.val h)⟩
          invFun := fun z => ⟨⟨z.val.val, fun h => z.property (Subtype.ext h)⟩, z.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eCompl]
      have := card_deleteVertex_add_one (⟨t, ht⟩ : {w : W // ¬ q w})
      omega
    have hih : extCount ((Q.deleteVertex t).subposet q') ≤ extCount (Q.deleteVertex t) :=
      ih {u : W // u ≠ t} (Q.deleteVertex t) q' hk'
    let eSub : {w : W // q w} ≃ {u : {u : W // u ≠ t} // q' u} :=
      { toFun := fun w => ⟨⟨w.val, fun h => ht (h ▸ w.property)⟩, w.property⟩
        invFun := fun w => ⟨w.val.val, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcongr : (Q.subposet q).equivCongr eSub = (Q.deleteVertex t).subposet q' := by
      cases Q
      rfl
    have heq : extCount (Q.subposet q) = extCount ((Q.deleteVertex t).subposet q') := by
      rw [← hcongr, extCount_equivCongr]
    exact le_trans (heq ▸ hih) (extCount_deleteVertex_le Q t)

/-- Order-duality preserves `extCount`: $e(P^{\mathrm{op}}) = e(P)$. -/
theorem extCount_dual (P : FinPoset V) : extCount P.dual = extCount P := by
  rw [← card_linearExtension_eq_extCount, ← card_linearExtension_eq_extCount]
  refine Fintype.card_congr
    { toFun := fun σ => ⟨σ.val.trans Fin.revPerm, fun x y hxy =>
        Fin.rev_lt_rev.mpr (σ.property y x hxy)⟩
      invFun := fun σ => ⟨σ.val.trans Fin.revPerm, fun x y hxy =>
        Fin.rev_lt_rev.mpr (σ.property y x hxy)⟩
      left_inv := fun σ => by ext x; simp
      right_inv := fun σ => by ext x; simp }

/-- Transporting `P` across `e : V₁ ≃ V₂` preserves `pairBefore`. -/
theorem pairBefore_equivCongr {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (P : FinPoset V₁) (x y : V₁) :
    pairBefore (P.equivCongr e) (e x) (e y) = pairBefore P x y := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e
  unfold pairBefore
  symm
  refine Finset.card_bij
    (fun σ _ => e.symm.trans (σ.trans (finCongr hcard)))
    (fun σ hσ => by
      rw [Finset.mem_filter, mem_linearExtensions] at hσ ⊢
      exact ⟨fun a b hab => hσ.1 (e.symm a) (e.symm b) hab, by simpa using hσ.2⟩)
    (fun σ₁ _ σ₂ _ h => by
      ext z
      have hz := congrArg (fun τ => (τ (e z)).val) h
      simpa using hz)
    (fun τ hτ => by
      rw [Finset.mem_filter, mem_linearExtensions] at hτ
      refine ⟨e.trans (τ.trans (finCongr hcard.symm)), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_linearExtensions]
        refine ⟨fun a b hab => ?_, by simpa using hτ.2⟩
        have hlt : (P.equivCongr e).lt (e a) (e b) := by simpa using hab
        exact hτ.1 (e a) (e b) hlt
      · ext z; simp)

/-- For distinct elements $x \neq y$, every linear extension orders either $x$ before $y$ or
$y$ before $x$: `pairBefore P x y + pairBefore P y x = extCount P`. -/
theorem pairBefore_add_pairBefore_of_ne (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    pairBefore P x y + pairBefore P y x = extCount P := by
  unfold pairBefore extCount
  have hdisj : Disjoint ((linearExtensions P).filter (fun σ => σ x < σ y))
      ((linearExtensions P).filter (fun σ => σ y < σ x)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext σ
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hσ
    rcases lt_trichotomy (σ x) (σ y) with hlt | heq | hgt
    · exact Or.inl ⟨hσ, hlt⟩
    · exact False.elim (hne (σ.injective heq))
    · exact Or.inr ⟨hσ, hgt⟩

theorem pairBefore_le_extCount (P : FinPoset V) (x y : V) :
    pairBefore P x y ≤ extCount P :=
  Finset.card_filter_le _ _

theorem pairBefore_eq_extCount_of_lt (P : FinPoset V) {x y : V} (h : P.lt x y) :
    pairBefore P x y = extCount P := by
  unfold pairBefore extCount
  congr 1
  rw [Finset.filter_eq_self]
  intro σ hσ
  exact (mem_linearExtensions.mp hσ) x y h

theorem pairBefore_eq_zero_of_gt (P : FinPoset V) {x y : V} (h : P.lt y x) :
    pairBefore P x y = 0 := by
  have h1 := pairBefore_add_pairBefore_of_ne P (P.ne_of_lt h).symm
  have h2 := pairBefore_eq_extCount_of_lt P h
  omega

/-- Monotonicity of `pairBefore` in the second argument: $y <_P z \implies \#(x < y) \le \#(x < z)$. -/
theorem pairBefore_mono_right (P : FinPoset V) (x : V) {y z : V} (hyz : P.lt y z) :
    pairBefore P x y ≤ pairBefore P x z := by
  unfold pairBefore
  apply Finset.card_le_card
  intro σ hσ
  rw [Finset.mem_filter] at hσ ⊢
  exact ⟨hσ.1, lt_trans hσ.2 ((mem_linearExtensions.mp hσ.1) y z hyz)⟩

/-- Monotonicity of `pairBefore` in the first argument: $x <_P y \implies \#(y < z) \le \#(x < z)$. -/
theorem pairBefore_mono_left (P : FinPoset V) {x y : V} (hxy : P.lt x y) (z : V) :
    pairBefore P y z ≤ pairBefore P x z := by
  unfold pairBefore
  apply Finset.card_le_card
  intro σ hσ
  rw [Finset.mem_filter] at hσ ⊢
  exact ⟨hσ.1, lt_trans ((mem_linearExtensions.mp hσ.1) x y hxy) hσ.2⟩

/-- Whenever $\neg(y \le_P x)$, `pairBefore P x y = extCount (P.addOrder x y hnot)`. -/
theorem pairBefore_eq_extCount_addOrder (P : FinPoset V) (x y : V)
    (hnot : ¬ P.le y x) :
    pairBefore P x y = extCount (P.addOrder x y hnot) := by
  unfold pairBefore extCount
  congr 1
  ext σ
  simp only [Finset.mem_filter, mem_linearExtensions]
  constructor
  · rintro ⟨hσ, hlt⟩ a b hab
    rcases (P.addOrder_lt x y hnot a b).mp hab with hp | ⟨hax, hyb⟩
    · exact hσ a b hp
    · exact lt_of_le_of_lt (hσ.mono_le hax) (lt_of_lt_of_le hlt (hσ.mono_le hyb))
  · intro hσ
    refine ⟨fun a b hab => hσ a b (Or.inl hab), ?_⟩
    exact hσ x y (Or.inr ⟨P.le_refl x, P.le_refl y⟩)

end LinearExtensions

section PairBalance

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Exact rational pair probability $\mathbb{P}_P[x \prec y] = \text{pairBefore } P\, x\, y / e(P)$. -/
def pairProb (P : FinPoset V) (x y : V) : ℚ :=
  (pairBefore P x y : ℚ) / (extCount P : ℚ)

/-- Exact rational pair balance $\delta(P; x, y) = \min(\mathbb{P}[x \prec y], \mathbb{P}[y \prec x])$. -/
def pairBalance (P : FinPoset V) (x y : V) : ℚ :=
  min (pairProb P x y) (pairProb P y x)

/-- Boolean incomparability test (canonical `Decidable` instance for `Finset.filter`). -/
def incompBool (P : FinPoset V) (x y : V) : Bool :=
  decide (x ≠ y) && !decide (P.lt x y) && !decide (P.lt y x)

omit [Fintype V] in
theorem incompBool_eq_true_iff (P : FinPoset V) (x y : V) :
    incompBool P x y = true ↔ P.incomp x y := by
  simp only [incompBool, FinPoset.incomp, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, and_assoc]

/-- Ordered incomparable pairs of $P$. -/
def incompPairs (P : FinPoset V) : Finset (V × V) :=
  Finset.univ.filter (fun p => incompBool P p.1 p.2 = true)

theorem mem_incompPairs_iff (P : FinPoset V) (p : V × V) :
    p ∈ incompPairs P ↔ P.incomp p.1 p.2 := by
  rw [incompPairs, Finset.mem_filter, incompBool_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ p, h⟩⟩

/-- Maximum pair balance $\delta(P) = \max_{x \parallel_P y} \delta(P; x, y)$ (`0` if $P$ is a chain). -/
def posetBalance (P : FinPoset V) : ℚ :=
  if h : (incompPairs P).Nonempty then
    (incompPairs P).sup' h (fun p => pairBalance P p.1 p.2)
  else 0

theorem pairBalance_symm (P : FinPoset V) (x y : V) :
    pairBalance P x y = pairBalance P y x :=
  min_comm _ _

theorem pairBalance_eq_min_div (P : FinPoset V) (x y : V) :
    pairBalance P x y = ((min (pairBefore P x y) (pairBefore P y x) : ℕ) : ℚ) / (extCount P : ℚ) := by
  have hpos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  unfold pairBalance pairProb
  rcases le_total (pairBefore P x y) (pairBefore P y x) with h | h
  · have hq : (pairBefore P x y : ℚ) / (extCount P : ℚ) ≤
        (pairBefore P y x : ℚ) / (extCount P : ℚ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (le_of_lt hpos)
    have hm : min (pairBefore P x y) (pairBefore P y x) = pairBefore P x y := min_eq_left h
    rw [min_eq_left hq, hm]
  · have hq : (pairBefore P y x : ℚ) / (extCount P : ℚ) ≤
        (pairBefore P x y : ℚ) / (extCount P : ℚ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (le_of_lt hpos)
    have hm : min (pairBefore P x y) (pairBefore P y x) = pairBefore P y x := min_eq_right h
    rw [min_eq_right hq, hm]

/-- Cross-multiplied integer characterization of $(a : \mathbb{Q}) / b \le \delta(P; x, y)$. -/
theorem pairBalance_ge_iff (P : FinPoset V) (x y : V) (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ pairBalance P x y ↔
      a * extCount P ≤ b * pairBefore P x y ∧ a * extCount P ≤ b * pairBefore P y x := by
  have he : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
  have hbq : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  unfold pairBalance pairProb
  rw [le_min_iff, div_le_div_iff₀ hbq he, div_le_div_iff₀ hbq he,
    mul_comm (pairBefore P x y : ℚ) (b : ℚ), mul_comm (pairBefore P y x : ℚ) (b : ℚ)]
  exact_mod_cast Iff.rfl

/-- Exact cross-multiplied $\frac{1}{3}$ pair-balance equivalence:
$\frac{1}{3} \le \delta(P; x, y) \iff e(P) \le 3 \cdot \#(x < y) \land e(P) \le 3 \cdot \#(y < x)$. -/
theorem pairBalance_ge_one_third_iff (P : FinPoset V) (x y : V) :
    (1 : ℚ) / 3 ≤ pairBalance P x y ↔
      extCount P ≤ 3 * pairBefore P x y ∧ extCount P ≤ 3 * pairBefore P y x := by
  simpa using pairBalance_ge_iff P x y 1 3 (by decide)

/-- Exact cross-multiplied $\frac{8}{21}$ pair-balance equivalence:
$\frac{8}{21} \le \delta(P; x, y) \iff 8 e(P) \le 21 \cdot \#(x < y) \land 8 e(P) \le 21 \cdot \#(y < x)$. -/
theorem pairBalance_ge_eight_twentyfirsts_iff (P : FinPoset V) (x y : V) :
    (8 : ℚ) / 21 ≤ pairBalance P x y ↔
      8 * extCount P ≤ 21 * pairBefore P x y ∧ 8 * extCount P ≤ 21 * pairBefore P y x := by
  simpa using pairBalance_ge_iff P x y 8 21 (by decide)

theorem le_posetBalance_of_incomp (P : FinPoset V) {x y : V} (h : P.incomp x y) :
    pairBalance P x y ≤ posetBalance P := by
  have hmem : (x, y) ∈ incompPairs P := (mem_incompPairs_iff P (x, y)).mpr h
  have hne : (incompPairs P).Nonempty := ⟨(x, y), hmem⟩
  unfold posetBalance
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : V × V => pairBalance P p.1 p.2) hmem

theorem posetBalance_nonneg (P : FinPoset V) : 0 ≤ posetBalance P := by
  unfold posetBalance
  by_cases hne : (incompPairs P).Nonempty
  · simp only [hne, ↓reduceDIte]
    rcases hne with ⟨p, hp⟩
    have h0 : 0 ≤ pairBalance P p.1 p.2 := by
      unfold pairBalance pairProb
      positivity
    exact le_trans h0 (Finset.le_sup' (fun q : V × V => pairBalance P q.1 q.2) hp)
  · simp only [hne, ↓reduceDIte, le_rfl]

theorem posetBalance_le_iff (P : FinPoset V) {q : ℚ} (hq : 0 ≤ q) :
    posetBalance P ≤ q ↔ ∀ x y : V, P.incomp x y → pairBalance P x y ≤ q := by
  constructor
  · intro hle x y hinc
    exact le_trans (le_posetBalance_of_incomp P hinc) hle
  · intro hall
    unfold posetBalance
    by_cases hne : (incompPairs P).Nonempty
    · simp only [hne, ↓reduceDIte]
      exact Finset.sup'_le hne (fun p : V × V => pairBalance P p.1 p.2) fun p hp =>
        hall p.1 p.2 ((mem_incompPairs_iff P p).mp hp)
    · simp only [hne, ↓reduceDIte]
      exact hq

theorem posetBalance_equivCongr {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (e : V₁ ≃ V₂) (P : FinPoset V₁) :
    posetBalance (P.equivCongr e) = posetBalance P := by
  have hbal : ∀ x y : V₁, pairBalance (P.equivCongr e) (e x) (e y) = pairBalance P x y := by
    intro x y
    simp [pairBalance, pairProb, pairBefore_equivCongr, extCount_equivCongr]
  apply le_antisymm
  · rw [posetBalance_le_iff (P.equivCongr e) (posetBalance_nonneg P)]
    intro x' y' hinc
    have hincP : P.incomp (e.symm x') (e.symm y') :=
      ⟨fun h => hinc.1 (e.symm.injective h), hinc.2.1, hinc.2.2⟩
    have hb := hbal (e.symm x') (e.symm y')
    simp only [Equiv.apply_symm_apply] at hb
    rw [hb]
    exact le_posetBalance_of_incomp P hincP
  · rw [posetBalance_le_iff P (posetBalance_nonneg (P.equivCongr e))]
    intro x y hinc
    have hincE : (P.equivCongr e).incomp (e x) (e y) :=
      ⟨fun h => hinc.1 (e.injective h), by simpa using hinc.2.1, by simpa using hinc.2.2⟩
    rw [← hbal x y]
    exact le_posetBalance_of_incomp (P.equivCongr e) hincE

end PairBalance

section SubsetDPEngine

/-- Subset bitmask $\sum_{i \in S} 2^i < 2^n$ of a `Finset (Fin n)`. -/
def finsetMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.val

theorem sum_two_pow_range_add_one (k : ℕ) :
    (∑ i ∈ Finset.range k, 2 ^ i) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem finsetMask_lt_two_pow {n : ℕ} (S : Finset (Fin n)) :
    finsetMask S < 2 ^ n := by
  have hsub : S ⊆ Finset.univ := Finset.subset_univ S
  have hle : finsetMask S ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_sum_of_subset (f := fun i : Fin n => 2 ^ i.val) hsub
  have hgeom : (∑ i : Fin n, 2 ^ i.val) + 1 = 2 ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]
    exact sum_two_pow_range_add_one n
  omega

theorem testBit_finsetMask {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    (finsetMask S).testBit j.val = decide (j ∈ S) := by
  let sLo := S.filter (fun i => i.val < j.val)
  let sEq := S.filter (fun i => i.val = j.val)
  let sHi := S.filter (fun i => j.val < i.val)
  have hlo_lt : finsetMask sLo < 2 ^ j.val := by
    have hsub : (sLo.image Fin.val) ⊆ Finset.range j.val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hsum_eq : finsetMask sLo = ∑ k ∈ sLo.image Fin.val, 2 ^ k := by
      unfold finsetMask
      exact (Finset.sum_image (f := fun k => 2 ^ k) (fun x _ y _ h => Fin.ext h)).symm
    have hle := Finset.sum_le_sum_of_subset (f := fun k => 2 ^ k) hsub
    have hgeom := sum_two_pow_range_add_one j.val
    omega
  have hhi_dvd : 2 ^ (j.val + 1) ∣ finsetMask sHi := by
    unfold finsetMask
    apply Finset.dvd_sum
    intro i hi
    exact Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hi).2
  rcases hhi_dvd with ⟨q, hq⟩
  have hpart : finsetMask S = finsetMask sLo + finsetMask sEq + finsetMask sHi := by
    have hu1 : Disjoint sLo sEq := by
      rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_filter] at h1 h2; omega
    have hu2 : Disjoint (sLo ∪ sEq) sHi := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_union] at h1
      rw [Finset.mem_filter] at h2
      rcases h1 with h1 | h1 <;> (rw [Finset.mem_filter] at h1; omega)
    have hcov : S = (sLo ∪ sEq) ∪ sHi := by
      ext i; simp only [sLo, sEq, sHi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact Or.inl (Or.inl ⟨hi, h⟩)
        · exact Or.inl (Or.inr ⟨hi, h⟩)
        · exact Or.inr ⟨hi, h⟩
      · rintro ((h | h) | h) <;> exact h.1
    unfold finsetMask
    conv_lhs => rw [hcov]
    rw [Finset.sum_union hu2, Finset.sum_union hu1]
  have hpow_pos : 0 < 2 ^ j.val := Nat.two_pow_pos j.val
  by_cases hjS : j ∈ S
  · have hseq : sEq = {j} := by
      ext i
      simp only [sEq, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext h.2, fun h => by subst h; exact ⟨hjS, rfl⟩⟩
    have hmeq : finsetMask sEq = 2 ^ j.val := by
      rw [hseq]; simp [finsetMask]
    have hsum : finsetMask S = finsetMask sLo + 2 ^ j.val * (1 + 2 * q) := by
      rw [hpart, hmeq, hq, pow_succ]; ring
    have hdiv : finsetMask S / 2 ^ j.val = 1 + 2 * q := by
      rw [hsum, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
    simp [hjS, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · have hseq : sEq = ∅ := by
      ext i
      simp only [sEq, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hij⟩
      exact hjS (Fin.ext hij ▸ hi)
    have hmeq : finsetMask sEq = 0 := by
      rw [hseq]; simp [finsetMask]
    have hsum : finsetMask S = finsetMask sLo + 2 ^ j.val * (2 * q) := by
      rw [hpart, hmeq, hq, pow_succ]; ring
    have hdiv : finsetMask S / 2 ^ j.val = 2 * q := by
      rw [hsum, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo_lt, zero_add]
    simp [hjS, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

/-- Boolean predicate testing whether $y$ is $P$-maximal in $S$ (gives a single canonical
`Decidable` instance across `Finset` and `Fintype`). -/
def isMaxInSubsetBool {V : Type u} [DecidableEq V] (P : FinPoset V) (S : Finset V) (y : V) : Bool :=
  (S.filter (fun z => P.lt y z)).card == 0

/-- Maximal elements of a subset $S \subseteq V$ in $P$. -/
def maxInSubset {V : Type u} [DecidableEq V] (P : FinPoset V) (S : Finset V) : Finset V :=
  S.filter (fun y => isMaxInSubsetBool P S y = true)

theorem mem_maxInSubset_iff {V : Type u} [DecidableEq V] (P : FinPoset V) (S : Finset V) (y : V) :
    y ∈ maxInSubset P S ↔ y ∈ S ∧ ∀ z ∈ S, ¬ P.lt y z := by
  rw [maxInSubset, Finset.mem_filter, isMaxInSubsetBool, beq_iff_eq,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨hyS, hall⟩
    exact ⟨hyS, fun z hz hlt => hall z (Finset.mem_filter.mpr ⟨hz, hlt⟩)⟩
  · rintro ⟨hyS, hmax⟩
    refine ⟨hyS, fun z hz => ?_⟩
    rcases Finset.mem_filter.mp hz with ⟨hzS, hlt⟩
    exact hmax z hzS hlt

/-- **Maximal-Element Fiber Decomposition**: For every nonempty subset $S \subseteq V$,
partitioning linear extensions of $P[S]$ by their top element ($\sigma^{-1}(|S| - 1)$) gives
$e(P[S]) = \sum_{y \in \max_P(S)} e(P[S \setminus \{y\}])$. -/
theorem extCount_induce_eq_sum_maxInSubset {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (S : Finset V) (hne : S.Nonempty) :
    extCount (P.induce S) = ∑ y ∈ maxInSubset P S, extCount (P.induce (S.erase y)) := by
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  have hcardS : Fintype.card {x : V // x ∈ S} = m + 1 := by
    rw [Fintype.card_coe]; exact hm
  let topElem (σ : {x : V // x ∈ S} ≃ Fin (Fintype.card {x : V // x ∈ S})) : V :=
    (σ.symm ((finCongr hcardS.symm) (Fin.last m))).val
  have htop_mem : ∀ σ ∈ linearExtensions (P.induce S), topElem σ ∈ maxInSubset P S := by
    intro σ hσ
    rw [mem_linearExtensions] at hσ
    let uTop := σ.symm ((finCongr hcardS.symm) (Fin.last m))
    refine (mem_maxInSubset_iff P S _).mpr ⟨uTop.property, ?_⟩
    intro z hz hlt
    have hσlt := hσ uTop ⟨z, hz⟩ hlt
    have hu : (σ uTop).val = m := by simp [uTop]
    have hz_lt : (σ ⟨z, hz⟩).val < m + 1 := by
      have := (σ ⟨z, hz⟩).isLt
      omega
    have hlt_val : (σ uTop).val < (σ ⟨z, hz⟩).val := hσlt
    omega
  have hpart : (linearExtensions (P.induce S)).card =
      ∑ y ∈ maxInSubset P S,
        ((linearExtensions (P.induce S)).filter (fun σ => topElem σ = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun h => ⟨topElem σ, htop_mem σ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro y₁ _ y₂ _ h12
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h12 (h1.2.symm.trans h2.2)
  unfold extCount
  rw [hpart]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyS : y ∈ S := ((mem_maxInSubset_iff P S y).mp hy).1
  have hyMax : ∀ z ∈ S, ¬ P.lt y z := ((mem_maxInSubset_iff P S y).mp hy).2
  have hcardE : Fintype.card {x : V // x ∈ S.erase y} = m := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hyS]
    omega
  let uy : {x : V // x ∈ S} := ⟨y, hyS⟩
  refine Finset.card_bij
    (fun σ hσ =>
      let σ' : {x : V // x ∈ S} ≃ Fin (m + 1) := σ.trans (finCongr hcardS)
      { toFun := fun u =>
          let uS : {x : V // x ∈ S} := ⟨u.val, Finset.mem_of_mem_erase u.property⟩
          (finCongr hcardE.symm) ⟨(σ' uS).val, by
            have htop : topElem σ = y := (Finset.mem_filter.mp hσ).2
            have h1 : σ.symm ((finCongr hcardS.symm) (Fin.last m)) = uy := Subtype.ext htop
            have h2 := (congrArg σ h1).symm
            simp only [Equiv.apply_symm_apply] at h2
            have hσy : σ' uy = Fin.last m := by
              ext; simpa [σ'] using congrArg Fin.val h2
            have hne_u : uS ≠ uy := fun h =>
              (Finset.mem_erase.mp u.property).1 (congrArg Subtype.val h)
            have hne_f : σ' uS ≠ Fin.last m := hσy ▸ (fun h => hne_u (σ'.injective h))
            have hne_val : (σ' uS).val ≠ m := fun h => hne_f (Fin.ext h)
            have hle_val : (σ' uS).val ≤ m := Fin.le_last (σ' uS)
            omega⟩
        invFun := fun i =>
          let i' : Fin m := (finCongr hcardE) i
          let uS := σ'.symm i'.castSucc
          ⟨uS.val, Finset.mem_erase.mpr ⟨by
            intro heq
            have htop : topElem σ = y := (Finset.mem_filter.mp hσ).2
            have h1 : σ.symm ((finCongr hcardS.symm) (Fin.last m)) = uy := Subtype.ext htop
            have h2 : uS = uy := Subtype.ext heq
            have h3 : σ' uS = i'.castSucc := by simp [uS]
            have h4 : σ' uy = Fin.last m := by
              have hc := (congrArg σ h1).symm
              simp only [Equiv.apply_symm_apply] at hc
              ext; simpa [σ'] using congrArg Fin.val hc
            have : i'.castSucc = Fin.last m := h3.symm.trans (h2 ▸ h4)
            exact absurd (congrArg Fin.val this) (Nat.ne_of_lt i'.isLt), uS.property⟩⟩
        left_inv := fun u => by ext; simp [σ']
        right_inv := fun i => by ext; simp [σ'] })
    (fun σ hσ => by
      rw [mem_linearExtensions]
      intro a b hab
      have hσ1 := mem_linearExtensions.mp (Finset.mem_filter.mp hσ).1
      have hlt := hσ1 ⟨a.val, Finset.mem_of_mem_erase a.property⟩
        ⟨b.val, Finset.mem_of_mem_erase b.property⟩ hab
      change (σ ⟨a.val, Finset.mem_of_mem_erase a.property⟩).val <
        (σ ⟨b.val, Finset.mem_of_mem_erase b.property⟩).val
      exact hlt)
    (fun σ₁ hσ₁ σ₂ hσ₂ heq => by
      have ht1 : topElem σ₁ = y := (Finset.mem_filter.mp hσ₁).2
      have ht2 : topElem σ₂ = y := (Finset.mem_filter.mp hσ₂).2
      ext u : 2
      by_cases huy : u.val = y
      · have hu_eq : u = uy := Subtype.ext huy
        subst hu_eq
        have h1 : σ₁.symm ((finCongr hcardS.symm) (Fin.last m)) = uy := Subtype.ext ht1
        have h2 : σ₂.symm ((finCongr hcardS.symm) (Fin.last m)) = uy := Subtype.ext ht2
        have c1 := congrArg σ₁ h1; simp only [Equiv.apply_symm_apply] at c1
        have c2 := congrArg σ₂ h2; simp only [Equiv.apply_symm_apply] at c2
        rw [← c1, ← c2]
      · let ue : {x : V // x ∈ S.erase y} := ⟨u.val, Finset.mem_erase.mpr ⟨huy, u.property⟩⟩
        have hc := congrArg (fun τ => (τ ue).val) heq
        simpa using hc)
    (fun τ hτ => by
      let τ' : {x : V // x ∈ S.erase y} ≃ Fin m := τ.trans (finCongr hcardE)
      let σ' : {x : V // x ∈ S} ≃ Fin (m + 1) :=
        { toFun := fun u =>
            if huy : u.val = y then Fin.last m
            else (τ' ⟨u.val, Finset.mem_erase.mpr ⟨huy, u.property⟩⟩).castSucc
          invFun := fun k =>
            if hk : k = Fin.last m then uy
            else
              let uE := τ'.symm ⟨k.val, lt_of_le_of_ne (Fin.le_last k)
                (fun h => hk (Fin.ext h))⟩
              ⟨uE.val, Finset.mem_of_mem_erase uE.property⟩
          left_inv := fun u => by
            by_cases huy : u.val = y
            · simp [huy]; exact Subtype.ext huy.symm
            · have hne : (τ' ⟨u.val, Finset.mem_erase.mpr ⟨huy, u.property⟩⟩).castSucc ≠ Fin.last m :=
                Fin.ne_of_lt (Fin.castSucc_lt_last _)
              ext; simp [huy, hne]
          right_inv := fun k => by
            by_cases hk : k = Fin.last m
            · subst hk; simp [uy]
            · have hk_lt : k.val < m := lt_of_le_of_ne (Fin.le_last k) (fun h => hk (Fin.ext h))
              have hne : (τ'.symm ⟨k.val, hk_lt⟩).val ≠ y :=
                (Finset.mem_erase.mp (τ'.symm ⟨k.val, hk_lt⟩).property).1
              ext; simp [hk, hne] }
      let σ : {x : V // x ∈ S} ≃ Fin (Fintype.card {x : V // x ∈ S}) :=
        σ'.trans (finCongr hcardS.symm)
      refine ⟨σ, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_linearExtensions]
        refine ⟨fun a b hab => ?_, ?_⟩
        · change σ' a < σ' b
          have hay : a.val ≠ y := fun h => hyMax b.val b.property (h ▸ hab)
          by_cases hby : b.val = y
          · simp [σ', hay, hby, Fin.castSucc_lt_last]
          · have ha_eq : σ' a = (τ' ⟨a.val, Finset.mem_erase.mpr ⟨hay, a.property⟩⟩).castSucc := by
              simp [σ', hay]
            have hb_eq : σ' b = (τ' ⟨b.val, Finset.mem_erase.mpr ⟨hby, b.property⟩⟩).castSucc := by
              simp [σ', hby]
            rw [ha_eq, hb_eq, Fin.castSucc_lt_castSucc_iff]
            have hτ1 := mem_linearExtensions.mp hτ
            exact hτ1 ⟨a.val, Finset.mem_erase.mpr ⟨hay, a.property⟩⟩
              ⟨b.val, Finset.mem_erase.mpr ⟨hby, b.property⟩⟩ hab
        · have hsymm : σ'.symm (Fin.last m) = uy := by simp [σ']
          simp [topElem, σ, hsymm, uy]
      · ext u
        have huy : u.val ≠ y := (Finset.mem_erase.mp u.property).1
        simp [σ, σ', τ', huy])

/-- Single DP transition step over `n`-bit masks for `ltB : Fin n → Fin n → Bool`. -/
def dpStepBool {n : ℕ} (ltB : Fin n → Fin n → Bool) (prev : List ℕ) (m : ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i =>
    if m.testBit i.val &&
       (List.finRange n).all (fun j => !(m.testBit j.val) || !(ltB i j)) then
      acc + prev.getD (m - 2 ^ i.val) 0
    else acc) 0

/-- $k$-th layer of the subset/order-ideal DP table of size $2^n$. -/
def dpLayerBool {n : ℕ} (ltB : Fin n → Fin n → Bool) : ℕ → List ℕ
  | 0 => List.ofFn (fun m : Fin (2 ^ n) => if m.val == 0 then 1 else 0)
  | k + 1 =>
    let prev := dpLayerBool ltB k
    List.ofFn (fun m : Fin (2 ^ n) => dpStepBool ltB prev m.val)

/-- Fast $O(n^2 2^n)$ linear-extension count of `FinPoset.ofBoolLt ltB h`. -/
def dpExtCount {n : ℕ} (ltB : Fin n → Fin n → Bool) : ℕ :=
  (dpLayerBool ltB n).getD (2 ^ n - 1) 0

theorem dpLayerBool_getD_finsetMask {n : ℕ} (ltB : Fin n → Fin n → Bool)
    (h : isStrictPosetBool ltB = true) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k →
      (dpLayerBool ltB k).getD (finsetMask S) 0 = extCount ((FinPoset.ofBoolLt ltB h).induce S) := by
  let P := FinPoset.ofBoolLt ltB h
  intro k
  induction k with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp hS
    subst hSe
    have hm0 : finsetMask (∅ : Finset (Fin n)) = 0 := by simp [finsetMask]
    have hlt0 : 0 < 2 ^ n := Nat.two_pow_pos n
    have hget : (dpLayerBool ltB 0).getD 0 0 = 1 := by
      simp [dpLayerBool, hlt0]
    rw [hm0, hget]
    have hle1 : extCount (P.induce ∅) ≤ 1 := by
      rw [← card_linearExtension_eq_extCount]
      refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun σ₁ σ₂ => ?_⟩
      ext x
      exact False.elim (Finset.notMem_empty x.val x.property)
    have hpos : 1 ≤ extCount (P.induce ∅) := extCount_pos (P.induce ∅)
    exact (Nat.le_antisymm hle1 hpos).symm
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hm_lt : finsetMask S < 2 ^ n := finsetMask_lt_two_pow S
    have hget : (dpLayerBool ltB (k + 1)).getD (finsetMask S) 0 =
        dpStepBool ltB (dpLayerBool ltB k) (finsetMask S) := by
      simp [dpLayerBool, hm_lt]
    rw [hget, extCount_induce_eq_sum_maxInSubset P S hne]
    have hfold : ∀ (L : List (Fin n)) (init : ℕ),
        L.foldl (fun acc i =>
          if (finsetMask S).testBit i.val &&
             (List.finRange n).all (fun j => !((finsetMask S).testBit j.val) || !(ltB i j)) then
            acc + (dpLayerBool ltB k).getD (finsetMask S - 2 ^ i.val) 0
          else acc) init =
        init + (L.map (fun i =>
          if i ∈ maxInSubset P S then
            (dpLayerBool ltB k).getD (finsetMask S - 2 ^ i.val) 0
          else 0)).sum := by
      intro L
      induction L with
      | nil => intro init; simp
      | cons i tl ihtl =>
        intro init
        have hcond : (((finsetMask S).testBit i.val &&
            (List.finRange n).all (fun j => !((finsetMask S).testBit j.val) || !(ltB i j))) = true) ↔
            i ∈ maxInSubset P S := by
          rw [mem_maxInSubset_iff]
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            testBit_finsetMask, decide_eq_true_eq, decide_eq_false_iff_not,
            P, FinPoset.ofBoolLt_lt]
          constructor
          · rintro ⟨hiS, hall⟩
            refine ⟨hiS, fun z hz hlt => ?_⟩
            rcases hall z (List.mem_finRange z) with hnz | hnl
            · exact hnz hz
            · simp [hlt] at hnl
          · rintro ⟨hiS, hmax⟩
            refine ⟨hiS, fun z _ => ?_⟩
            by_cases hz : z ∈ S
            · right; exact Bool.eq_false_iff.mpr (hmax z hz)
            · left; exact hz
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases him : i ∈ maxInSubset P S
        · have hb : ((finsetMask S).testBit i.val &&
              (List.finRange n).all (fun j => !((finsetMask S).testBit j.val) || !(ltB i j))) = true :=
            hcond.mpr him
          rw [hb, ihtl]
          simp only [ ↓reduceIte, him]
          omega
        · have hb : ((finsetMask S).testBit i.val &&
              (List.finRange n).all (fun j => !((finsetMask S).testBit j.val) || !(ltB i j))) = false :=
            Bool.eq_false_iff.mpr (fun ht => him (hcond.mp ht))
          rw [hb, ihtl]
          simp only [Bool.false_eq_true, ↓reduceIte, him]
          omega
    unfold dpStepBool
    rw [hfold (List.finRange n) 0, zero_add]
    have hsum_univ : ((List.finRange n).map (fun i =>
        if i ∈ maxInSubset P S then
          (dpLayerBool ltB k).getD (finsetMask S - 2 ^ i.val) 0
        else 0)).sum =
        ∑ i : Fin n, (if i ∈ maxInSubset P S then
          (dpLayerBool ltB k).getD (finsetMask S - 2 ^ i.val) 0 else 0) := by
      rw [Fin.sum_univ_def]
    rw [hsum_univ, ← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun i => i ∈ maxInSubset P S) = maxInSubset P S := by
      ext i; simp
    rw [hfilter]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hmask_erase : finsetMask S - 2 ^ y.val = finsetMask (S.erase y) := by
      have : finsetMask S = 2 ^ y.val + finsetMask (S.erase y) := by
        unfold finsetMask
        conv_lhs => rw [← Finset.insert_erase hyS]
        rw [Finset.sum_insert (Finset.notMem_erase y S)]
      omega
    rw [hmask_erase, ih (S.erase y) (by rw [Finset.card_erase_of_mem hyS]; omega)]

/-- **Exact Order-Ideal DP Bridge**: `dpExtCount ltB = extCount (FinPoset.ofBoolLt ltB h)`. -/
theorem dpExtCount_eq_extCount {n : ℕ} (ltB : Fin n → Fin n → Bool)
    (h : isStrictPosetBool ltB = true) :
    dpExtCount ltB = extCount (FinPoset.ofBoolLt ltB h) := by
  let P := FinPoset.ofBoolLt ltB h
  have hmask_univ : finsetMask (Finset.univ : Finset (Fin n)) = 2 ^ n - 1 := by
    unfold finsetMask
    have h1 := Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) n
    have h2 := sum_two_pow_range_add_one n
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hdp := dpLayerBool_getD_finsetMask ltB h n Finset.univ (Finset.card_fin n)
  rw [hmask_univ] at hdp
  unfold dpExtCount
  rw [hdp]
  let eUniv : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  have heq : (P.induce Finset.univ).equivCongr eUniv = P := by
    cases P
    rfl
  calc extCount (P.induce Finset.univ)
      = extCount ((P.induce Finset.univ).equivCongr eUniv) :=
        (extCount_equivCongr eUniv (P.induce Finset.univ)).symm
    _ = extCount P := by rw [heq]

/-- `Bool` strict relation after adding $x < y$ ($a <_{xy} b \iff a < b \lor (a \le x \land y \le b)$). -/
def addOrderBool {n : ℕ} (ltB : Fin n → Fin n → Bool) (x y : Fin n) (a b : Fin n) : Bool :=
  ltB a b || ((decide (a = x) || ltB a x) && (decide (y = b) || ltB y b))

/-- Exact `pairBefore` via the $O(n^2 2^n)$ subset DP whenever $\neg(y \le_P x)$. -/
theorem dpPairBefore_eq_pairBefore {n : ℕ} (ltB : Fin n → Fin n → Bool)
    (h : isStrictPosetBool ltB = true) (x y : Fin n)
    (hnot : ¬ (FinPoset.ofBoolLt ltB h).le y x)
    (hxy : isStrictPosetBool (addOrderBool ltB x y) = true) :
    dpExtCount (addOrderBool ltB x y) = pairBefore (FinPoset.ofBoolLt ltB h) x y := by
  rw [dpExtCount_eq_extCount (addOrderBool ltB x y) hxy,
    pairBefore_eq_extCount_addOrder (FinPoset.ofBoolLt ltB h) x y hnot]
  let P := FinPoset.ofBoolLt ltB h
  let Q₁ := FinPoset.ofBoolLt (addOrderBool ltB x y) hxy
  let Q₂ := P.addOrder x y hnot
  have hlt_eq : ∀ a b : Fin n, Q₁.lt a b ↔ Q₂.lt a b := by
    intro a b
    simp only [Q₁, Q₂, P, FinPoset.ofBoolLt_lt, FinPoset.addOrder_lt, FinPoset.le_iff_eq_or_lt,
      addOrderBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold extCount
  congr 1
  ext σ
  simp only [mem_linearExtensions, IsLinearExtension]
  exact forall₂_congr fun a b => imp_congr_left (hlt_eq a b)

/-- Pure-`Bool` global upper-bound check $\delta(P) \le a / b$ across all unordered incomparable pairs
using the $O(n^2 2^n)$ subset DP. -/
def checkPosetBalanceLeBool {n : ℕ} (ltB : Fin n → Fin n → Bool) (a b : ℕ) : Bool :=
  let e := dpExtCount ltB
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      if decide (x.val < y.val) && !ltB x y && !ltB y x then
        isStrictPosetBool (addOrderBool ltB x y) &&
        (let pxy := dpExtCount (addOrderBool ltB x y)
         decide (b * min pxy (e - pxy) ≤ a * e))
      else true

theorem posetBalance_ofBoolLt_le_of_check {n : ℕ} (ltB : Fin n → Fin n → Bool)
    (h : isStrictPosetBool ltB = true) (a b : ℕ) (hb : 0 < b)
    (hchk : checkPosetBalanceLeBool ltB a b = true) :
    posetBalance (FinPoset.ofBoolLt ltB h) ≤ (a : ℚ) / (b : ℚ) := by
  let P := FinPoset.ofBoolLt ltB h
  have hq0 : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := by positivity
  rw [posetBalance_le_iff P hq0]
  have hpair : ∀ u v : Fin n, u.val < v.val → P.incomp u v →
      pairBalance P u v ≤ (a : ℚ) / (b : ℚ) := by
    intro u v huv hinc
    unfold checkPosetBalanceLeBool at hchk
    rw [List.all_eq_true] at hchk
    have hu := hchk u (List.mem_finRange u)
    rw [List.all_eq_true] at hu
    have hv := hu v (List.mem_finRange v)
    have hcond : (decide (u.val < v.val) && !ltB u v && !ltB v u) = true := by
      have hn1 : ltB u v = false := Bool.eq_false_iff.mpr hinc.2.1
      have hn2 : ltB v u = false := Bool.eq_false_iff.mpr hinc.2.2
      simp [huv, hn1, hn2]
    simp only [hcond, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨huv_poset, hmul⟩
    have hnot : ¬ P.le v u := by
      rw [P.le_iff_eq_or_lt]
      rintro (hvu | hlt)
      · exact False.elim (hinc.1 hvu.symm)
      · exact hinc.2.2 hlt
    have he : dpExtCount ltB = extCount P := dpExtCount_eq_extCount ltB h
    have hp1 : dpExtCount (addOrderBool ltB u v) = pairBefore P u v :=
      dpPairBefore_eq_pairBefore ltB h u v hnot huv_poset
    have hsum := pairBefore_add_pairBefore_of_ne P hinc.1
    have hp2 : extCount P - pairBefore P u v = pairBefore P v u := by omega
    rw [he, hp1, hp2] at hmul
    have he_pos : (0 : ℚ) < (extCount P : ℚ) := Nat.cast_pos.mpr (extCount_pos P)
    have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
    rw [pairBalance_eq_min_div, div_le_div_iff₀ he_pos hb_pos]
    have hmulq : ((b : ℚ) * ((min (pairBefore P u v) (pairBefore P v u) : ℕ) : ℚ)) ≤
        (a : ℚ) * (extCount P : ℚ) := by exact_mod_cast hmul
    linarith
  intro x y hinc
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact hpair x y hlt hinc
  · exact False.elim (hinc.1 (Fin.ext heq))
  · rw [pairBalance_symm]
    exact hpair y x hgt (P.incomp_symm hinc)

end SubsetDPEngine

section OrdinalAndParallelSum

variable {V₁ : Type u} {V₂ : Type v}

/-- **Ordinal sum** $P \oplus Q$ on `V₁ ⊕ V₂`: all of `V₁` lies strictly below all of `V₂`. -/
def FinPoset.ordinalSum [DecidableEq V₁] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) : FinPoset (V₁ ⊕ V₂) :=
  FinPoset.ofStrictRel
    (fun u v => match u, v with
      | Sum.inl x, Sum.inl y => P.lt x y
      | Sum.inr x, Sum.inr y => Q.lt x y
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => False)
    (fun u v => match u, v with
      | Sum.inl x, Sum.inl y => P.decLt x y
      | Sum.inr x, Sum.inr y => Q.decLt x y
      | Sum.inl _, Sum.inr _ => instDecidableTrue
      | Sum.inr _, Sum.inl _ => instDecidableFalse)
    (fun u => match u with
      | Sum.inl x => P.lt_irrefl x
      | Sum.inr x => Q.lt_irrefl x)
    (fun {u v w} => match u, v, w with
      | Sum.inl _, Sum.inl _, Sum.inl _ => P.lt_trans
      | Sum.inl _, Sum.inl _, Sum.inr _ => fun _ _ => trivial
      | Sum.inl _, Sum.inr _, Sum.inr _ => fun _ _ => trivial
      | Sum.inr _, Sum.inr _, Sum.inr _ => Q.lt_trans
      | Sum.inr _, Sum.inl _, _ => fun h _ => False.elim h
      | _, Sum.inr _, Sum.inl _ => fun _ h => False.elim h)

/-- **Parallel (disjoint) sum** $P + Q$ on `V₁ ⊕ V₂`: elements of `V₁` and `V₂` are incomparable. -/
def FinPoset.parallelSum [DecidableEq V₁] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) : FinPoset (V₁ ⊕ V₂) :=
  FinPoset.ofStrictRel
    (fun u v => match u, v with
      | Sum.inl x, Sum.inl y => P.lt x y
      | Sum.inr x, Sum.inr y => Q.lt x y
      | Sum.inl _, Sum.inr _ => False
      | Sum.inr _, Sum.inl _ => False)
    (fun u v => match u, v with
      | Sum.inl x, Sum.inl y => P.decLt x y
      | Sum.inr x, Sum.inr y => Q.decLt x y
      | Sum.inl _, Sum.inr _ => instDecidableFalse
      | Sum.inr _, Sum.inl _ => instDecidableFalse)
    (fun u => match u with
      | Sum.inl x => P.lt_irrefl x
      | Sum.inr x => Q.lt_irrefl x)
    (fun {u v w} => match u, v, w with
      | Sum.inl _, Sum.inl _, Sum.inl _ => P.lt_trans
      | Sum.inr _, Sum.inr _, Sum.inr _ => Q.lt_trans
      | Sum.inl _, Sum.inr _, _ => fun h _ => False.elim h
      | Sum.inr _, Sum.inl _, _ => fun h _ => False.elim h
      | Sum.inl _, Sum.inl _, Sum.inr _ => fun _ h => False.elim h
      | Sum.inr _, Sum.inr _, Sum.inl _ => fun _ h => False.elim h)

/-- Singleton poset $\mathbf{1}$ on `Fin 1`. -/
def FinPoset.singleton : FinPoset (Fin 1) :=
  FinPoset.ofPartialOrder (Fin 1)

/-- $n$-element chain poset $C_n$ ($0 < 1 < \dots < n - 1$) on `Fin n`. -/
def FinPoset.chain (n : ℕ) : FinPoset (Fin n) :=
  FinPoset.ofPartialOrder (Fin n)

end OrdinalAndParallelSum

section CalibrationWitnesses

/-- Tight $\frac{1}{3}$ witness $T = C_1 \sqcup C_2 = \mathbf{1} + \mathbf{2}$ on `Fin 3`
(`1 < 2`, `0` isolated). -/
def ltBoolT : Fin 3 → Fin 3 → Bool :=
  fun i j => decide (i.val = 1 ∧ j.val = 2)

theorem isStrictPosetBool_T : isStrictPosetBool ltBoolT = true := by decide

def posetT : FinPoset (Fin 3) := FinPoset.ofBoolLt ltBoolT isStrictPosetBool_T

theorem extCount_posetT : extCount posetT = 3 := by
  unfold posetT
  rw [← dpExtCount_eq_extCount ltBoolT isStrictPosetBool_T]
  decide

theorem pairBefore_posetT_2_0 : pairBefore posetT 2 0 = 1 := by
  have hnot : ¬ posetT.le 0 2 := by decide
  have hxy : isStrictPosetBool (addOrderBool ltBoolT 2 0) = true := by decide
  unfold posetT at hnot ⊢
  rw [← dpPairBefore_eq_pairBefore ltBoolT isStrictPosetBool_T 2 0 hnot hxy]
  decide

theorem pairBefore_posetT_0_2 : pairBefore posetT 0 2 = 2 := by
  have h := pairBefore_add_pairBefore_of_ne posetT (show (2 : Fin 3) ≠ 0 by decide)
  rw [extCount_posetT, pairBefore_posetT_2_0] at h
  omega

theorem pairBefore_posetT_0_1 : pairBefore posetT 0 1 = 1 := by
  have hnot : ¬ posetT.le 1 0 := by decide
  have hxy : isStrictPosetBool (addOrderBool ltBoolT 0 1) = true := by decide
  unfold posetT at hnot ⊢
  rw [← dpPairBefore_eq_pairBefore ltBoolT isStrictPosetBool_T 0 1 hnot hxy]
  decide

theorem pairBefore_posetT_1_0 : pairBefore posetT 1 0 = 2 := by
  have h := pairBefore_add_pairBefore_of_ne posetT (show (0 : Fin 3) ≠ 1 by decide)
  rw [extCount_posetT, pairBefore_posetT_0_1] at h
  omega

theorem pairBalance_posetT_0_2 : pairBalance posetT 0 2 = (1 : ℚ) / 3 := by
  rw [pairBalance_eq_min_div, extCount_posetT, pairBefore_posetT_0_2, pairBefore_posetT_2_0]
  norm_num

/-- $N$-poset witness on `Fin 4` (`0 < 2`, `1 < 2`, `1 < 3`). -/
def ltBoolN : Fin 4 → Fin 4 → Bool :=
  fun i j => decide ((i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 3))

theorem isStrictPosetBool_N : isStrictPosetBool ltBoolN = true := by decide

def posetN : FinPoset (Fin 4) := FinPoset.ofBoolLt ltBoolN isStrictPosetBool_N

theorem extCount_posetN : extCount posetN = 5 := by
  unfold posetN
  rw [← dpExtCount_eq_extCount ltBoolN isStrictPosetBool_N]
  decide

theorem pairBefore_posetN_0_1 : pairBefore posetN 0 1 = 2 := by
  have hnot : ¬ posetN.le 1 0 := by decide
  have hxy : isStrictPosetBool (addOrderBool ltBoolN 0 1) = true := by decide
  unfold posetN at hnot ⊢
  rw [← dpPairBefore_eq_pairBefore ltBoolN isStrictPosetBool_N 0 1 hnot hxy]
  decide

theorem pairBefore_posetN_1_0 : pairBefore posetN 1 0 = 3 := by
  have h := pairBefore_add_pairBefore_of_ne posetN (show (0 : Fin 4) ≠ 1 by decide)
  rw [extCount_posetN, pairBefore_posetN_0_1] at h
  omega

theorem pairBalance_posetN_0_1 : pairBalance posetN 0 1 = (2 : ℚ) / 5 := by
  rw [pairBalance_eq_min_div, extCount_posetN, pairBefore_posetN_0_1, pairBefore_posetN_1_0]
  norm_num

theorem pairBalance_posetN_gt_one_third : (1 : ℚ) / 3 < pairBalance posetN 0 1 := by
  rw [pairBalance_posetN_0_1]
  norm_num

/-- $F_5$ Fibonacci poset on `Fin 5` ($i < j \iff i + 2 \le j$), exact $D = 2$ calibration witness
evaluating $e(F_5) = 8 = 2 \cdot (2 + 2) \cdot (2 + 1)^{2 - 2} = \texttt{totalSlotBound } 2$
(every positive eligible triple in $F_5$ has count $\ge 2$, so $e(F_5)/t \le 4$; this does not
assert sharpness of the universal $D = 2$ slot factor $8$). -/
def ltBoolF5 : Fin 5 → Fin 5 → Bool :=
  fun i j => decide (i.val + 2 ≤ j.val)

theorem isStrictPosetBool_F5 : isStrictPosetBool ltBoolF5 = true := by decide

def posetF5 : FinPoset (Fin 5) := FinPoset.ofBoolLt ltBoolF5 isStrictPosetBool_F5

theorem extCount_posetF5 : extCount posetF5 = 8 := by
  unfold posetF5
  rw [← dpExtCount_eq_extCount ltBoolF5 isStrictPosetBool_F5]
  decide

theorem extCount_posetF5_eq_slot_formula :
    extCount posetF5 = 2 * (2 + 2) * (2 + 1) ^ (2 - 2) := by
  rw [extCount_posetF5]
  rfl

theorem tripleBefore_posetF5_1_3_2 : tripleBefore posetF5 1 3 2 = 2 := by
  have h13 : posetF5.lt 1 3 := by decide
  have heq : tripleBefore posetF5 1 3 2 = pairBefore posetF5 3 2 := by
    unfold tripleBefore pairBefore
    apply congrArg Finset.card
    ext σ
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hσ, _, h32⟩ => ⟨hσ, h32⟩,
      fun ⟨hσ, h32⟩ => ⟨hσ, (mem_linearExtensions.mp hσ) 1 3 h13, h32⟩⟩
  rw [heq]
  have hnot : ¬ posetF5.le 2 3 := by decide
  have hxy : isStrictPosetBool (addOrderBool ltBoolF5 3 2) = true := by decide
  unfold posetF5 at hnot ⊢
  rw [← dpPairBefore_eq_pairBefore ltBoolF5 isStrictPosetBool_F5 3 2 hnot hxy]
  decide

/-- $(T \oplus T) + \mathbf{1}$ on `Fin 7` (`{0,1,2}` first $T$ with `1 < 2`, `{3,4,5}` second $T$
with `4 < 5` and all `{0,1,2}` below `{3,4,5}`, plus isolated singleton `6`):
sharp series-parallel second-minimum witness achieving `24 / 63 = 8 / 21` via the $2^7 = 128$-state
order-ideal DP (zero $7!$ permutation enumeration). -/
def ltBoolSP7 : Fin 7 → Fin 7 → Bool :=
  fun i j =>
    decide ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 5) ∨ (i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 6))

theorem isStrictPosetBool_SP7 : isStrictPosetBool ltBoolSP7 = true := by decide

def posetSP7 : FinPoset (Fin 7) := FinPoset.ofBoolLt ltBoolSP7 isStrictPosetBool_SP7

theorem extCount_posetSP7 : extCount posetSP7 = 63 := by
  unfold posetSP7
  rw [← dpExtCount_eq_extCount ltBoolSP7 isStrictPosetBool_SP7]
  decide

theorem pairBefore_posetSP7_6_2 : pairBefore posetSP7 6 2 = 24 := by
  have hnot : ¬ posetSP7.le 2 6 := by decide
  have hxy : isStrictPosetBool (addOrderBool ltBoolSP7 6 2) = true := by decide
  unfold posetSP7 at hnot ⊢
  rw [← dpPairBefore_eq_pairBefore ltBoolSP7 isStrictPosetBool_SP7 6 2 hnot hxy]
  decide

theorem pairBefore_posetSP7_2_6 : pairBefore posetSP7 2 6 = 39 := by
  have h := pairBefore_add_pairBefore_of_ne posetSP7 (show (6 : Fin 7) ≠ 2 by decide)
  rw [extCount_posetSP7, pairBefore_posetSP7_6_2] at h
  omega

theorem pairBalance_posetSP7_6_2 : pairBalance posetSP7 6 2 = (8 : ℚ) / 21 := by
  rw [pairBalance_eq_min_div, extCount_posetSP7, pairBefore_posetSP7_6_2, pairBefore_posetSP7_2_6]
  norm_num

theorem pairBalance_posetSP7_6_2_eight_twentyfirsts :
    8 * extCount posetSP7 ≤ 21 * pairBefore posetSP7 6 2 ∧
    8 * extCount posetSP7 ≤ 21 * pairBefore posetSP7 2 6 :=
  (pairBalance_ge_eight_twentyfirsts_iff posetSP7 6 2).mp (le_of_eq pairBalance_posetSP7_6_2.symm)

theorem posetBalance_posetT : posetBalance posetT = (1 : ℚ) / 3 := by
  apply le_antisymm
  · exact posetBalance_ofBoolLt_le_of_check ltBoolT isStrictPosetBool_T 1 3 (by decide) (by decide)
  · rw [← pairBalance_posetT_0_2]
    exact le_posetBalance_of_incomp posetT ⟨by decide, by decide, by decide⟩

theorem posetBalance_posetSP7 : posetBalance posetSP7 = (8 : ℚ) / 21 := by
  apply le_antisymm
  · exact posetBalance_ofBoolLt_le_of_check ltBoolSP7 isStrictPosetBool_SP7 8 21 (by decide) (by decide)
  · rw [← pairBalance_posetSP7_6_2]
    exact le_posetBalance_of_incomp posetSP7 ⟨by decide, by decide, by decide⟩

end CalibrationWitnesses

end PosetBalance
