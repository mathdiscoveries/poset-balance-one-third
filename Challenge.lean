/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Defs.PartialOrder
set_option autoImplicit false
/-!
# Palomar Challenge Specification: `PosetBalance`

Self-contained mathematical specification (Mathlib imports only) of 89 compared declarations
(74 structural/parametric entries and 15 closed numerical, finite-witness, or definitional checks)
for the 1/3-2/3 poset balance conjecture package.
Generated and checked by AI systems.
-/
@[expose] public section
namespace PosetBalance
open Finset
universe u v
/-! ## Core Finite Posets, Linear Extensions, and Pair Balance -/
section CorePoset
structure FinPoset (V : Type u) where
  le : V → V → Prop
  lt : V → V → Prop
  le_refl : ∀ x : V, le x x
  le_trans : ∀ {x y z : V}, le x y → le y z → le x z
  le_antisymm : ∀ {x y : V}, le x y → le y x → x = y
  lt_iff_le_not_ge : ∀ x y : V, lt x y ↔ le x y ∧ ¬ le y x
  decLe : DecidableRel le
  decLt : DecidableRel lt
def FinPoset.ofPartialOrder (V : Type u) [inst : PartialOrder V] [dle : DecidableLE V] [dlt : DecidableLT V] : FinPoset V where
  le := inst.le
  lt := inst.lt
  le_refl := inst.le_refl
  le_trans := fun hxy hyz => inst.le_trans _ _ _ hxy hyz
  le_antisymm := fun hxy hyx => inst.le_antisymm _ _ hxy hyx
  lt_iff_le_not_ge := inst.lt_iff_le_not_ge
  decLe := dle
  decLt := dlt
variable {V : Type u}
instance instDecidableFinPosetLe (P : FinPoset V) (x y : V) : Decidable (P.le x y) :=
  P.decLe x y
instance instDecidableFinPosetLt (P : FinPoset V) (x y : V) : Decidable (P.lt x y) :=
  P.decLt x y
theorem FinPoset.lt_irrefl (P : FinPoset V) (x : V) : ¬ P.lt x x :=
  fun h => ((P.lt_iff_le_not_ge x x).mp h).2 (P.le_refl x)
theorem FinPoset.lt_trans (P : FinPoset V) {x y z : V} (hxy : P.lt x y) (hyz : P.lt y z) : P.lt x z :=
  (P.lt_iff_le_not_ge x z).mpr
    ⟨P.le_trans ((P.lt_iff_le_not_ge x y).mp hxy).1 ((P.lt_iff_le_not_ge y z).mp hyz).1,
     fun hzx => ((P.lt_iff_le_not_ge y z).mp hyz).2
       (P.le_trans hzx ((P.lt_iff_le_not_ge x y).mp hxy).1)⟩
def FinPoset.incomp [DecidableEq V] (P : FinPoset V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ P.lt x y ∧ ¬ P.lt y x
instance instDecidableFinPosetIncomp [DecidableEq V] (P : FinPoset V) (x y : V) :
    Decidable (P.incomp x y) :=
  inferInstanceAs (Decidable (x ≠ y ∧ ¬ P.lt x y ∧ ¬ P.lt y x))
def FinPoset.ofStrictRel [DecidableEq V] (r : V → V → Prop) (dr : DecidableRel r) (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z) : FinPoset V where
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
def isStrictPosetBool {n : ℕ} (ltB : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !(ltB i i)) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      !(ltB i j) || (List.finRange n).all (fun k => !(ltB j k) || ltB i k)))
theorem isStrictPosetBool_irrefl {n : ℕ} {ltB : Fin n → Fin n → Bool} (h : isStrictPosetBool ltB = true) (i : Fin n) : ¬ (ltB i i = true) := by
  intro hi
  unfold isStrictPosetBool at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 i (List.mem_finRange i)
  simp [hi] at h1
theorem isStrictPosetBool_trans {n : ℕ} {ltB : Fin n → Fin n → Bool} (h : isStrictPosetBool ltB = true) {i j k : Fin n} (hij : ltB i j = true) (hjk : ltB j k = true) : ltB i k = true := by
  unfold isStrictPosetBool at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h2 := h.2 i (List.mem_finRange i)
  rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_finRange j)
  rw [hij, Bool.not_true, Bool.false_or, List.all_eq_true] at h3
  have h4 := h3 k (List.mem_finRange k)
  rw [hjk, Bool.not_true, Bool.false_or] at h4
  exact h4
def FinPoset.ofBoolLt {n : ℕ} (ltB : Fin n → Fin n → Bool) (h : isStrictPosetBool ltB = true) : FinPoset (Fin n) :=
  FinPoset.ofStrictRel (fun i j => ltB i j = true) (fun _ _ => inferInstance)
    (isStrictPosetBool_irrefl h) (isStrictPosetBool_trans h)
def FinPoset.subposet (P : FinPoset V) (p : V → Prop) : FinPoset {x : V // p x} where
  le := fun x y => P.le x.val y.val
  lt := fun x y => P.lt x.val y.val
  le_refl := fun x => P.le_refl x.val
  le_trans := fun h1 h2 => P.le_trans h1 h2
  le_antisymm := fun h1 h2 => Subtype.ext (P.le_antisymm h1 h2)
  lt_iff_le_not_ge := fun x y => P.lt_iff_le_not_ge x.val y.val
  decLe := fun x y => P.decLe x.val y.val
  decLt := fun x y => P.decLt x.val y.val
end CorePoset
section LinearExtensions
def IsLinearExtension {V : Type u} [Fintype V] (P : FinPoset V) (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ x y : V, P.lt x y → σ x < σ y
instance instDecidableIsLinearExtension {V : Type u} [Fintype V] (P : FinPoset V)
    (σ : V ≃ Fin (Fintype.card V)) : Decidable (IsLinearExtension P σ) :=
  inferInstanceAs (Decidable (∀ x y : V, P.lt x y → σ x < σ y))
variable {V : Type u} [Fintype V] [DecidableEq V]
def linearExtensions (P : FinPoset V) : Finset (V ≃ Fin (Fintype.card V)) :=
  Finset.univ.filter (IsLinearExtension P)
def extCount (P : FinPoset V) : ℕ :=
  (linearExtensions P).card
def pairBefore (P : FinPoset V) (x y : V) : ℕ :=
  ((linearExtensions P).filter (fun σ => σ x < σ y)).card
def tripleBefore (P : FinPoset V) (y w x : V) : ℕ :=
  ((linearExtensions P).filter (fun σ => σ y < σ w ∧ σ w < σ x)).card
def pairProb (P : FinPoset V) (x y : V) : ℚ :=
  (pairBefore P x y : ℚ) / (extCount P : ℚ)
def pairBalance (P : FinPoset V) (x y : V) : ℚ :=
  min (pairProb P x y) (pairProb P y x)
def incompBool (P : FinPoset V) (x y : V) : Bool :=
  decide (x ≠ y) && !decide (P.lt x y) && !decide (P.lt y x)
def incompPairs (P : FinPoset V) : Finset (V × V) :=
  Finset.univ.filter (fun p => incompBool P p.1 p.2 = true)
def posetBalance (P : FinPoset V) : ℚ :=
  if h : (incompPairs P).Nonempty then
    (incompPairs P).sup' h (fun p => pairBalance P p.1 p.2)
  else 0
end LinearExtensions
section OrdinalAndParallelSum
variable {V₁ : Type u} {V₂ : Type v}
def FinPoset.ordinalSum [DecidableEq V₁] [DecidableEq V₂] (P : FinPoset V₁) (Q : FinPoset V₂) : FinPoset (V₁ ⊕ V₂) :=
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
def FinPoset.parallelSum [DecidableEq V₁] [DecidableEq V₂] (P : FinPoset V₁) (Q : FinPoset V₂) : FinPoset (V₁ ⊕ V₂) :=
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
def FinPoset.singleton : FinPoset (Fin 1) :=
  FinPoset.ofPartialOrder (Fin 1)
end OrdinalAndParallelSum
section ConcreteWitnessDefs
def ltBoolF5 : Fin 5 → Fin 5 → Bool :=
  fun i j => decide (i.val + 2 ≤ j.val)
theorem isStrictPosetBool_F5 : isStrictPosetBool ltBoolF5 = true := by decide
def posetF5 : FinPoset (Fin 5) := FinPoset.ofBoolLt ltBoolF5 isStrictPosetBool_F5
def ltBoolSP7 : Fin 7 → Fin 7 → Bool :=
  fun i j =>
    decide ((i.val = 1 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 5) ∨ (i.val < 3 ∧ 3 ≤ j.val ∧ j.val < 6))
theorem isStrictPosetBool_SP7 : isStrictPosetBool ltBoolSP7 = true := by decide
def posetSP7 : FinPoset (Fin 7) := FinPoset.ofBoolLt ltBoolSP7 isStrictPosetBool_SP7
end ConcreteWitnessDefs
/-! ## Neighborhoods, Minimal Displacement, and One-Neighborhood Deletion -/
section NeighborhoodDefs
variable {V : Type u} [Fintype V] [DecidableEq V]
def incompNbhd (P : FinPoset V) (x : V) : Finset V :=
  Finset.univ.filter (P.incomp x)
def incompDeg (P : FinPoset V) (x : V) : ℕ :=
  (incompNbhd P x).card
def lowerSet (P : FinPoset V) (x : V) : Finset V :=
  Finset.univ.filter (fun u => P.lt u x)
def upperSet (P : FinPoset V) (x : V) : Finset V :=
  Finset.univ.filter (fun v => P.lt x v)
def minElems (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun x => ∀ y : V, ¬ P.lt y x)
def avgRank0 (P : FinPoset V) (x : V) : ℚ :=
  (∑ σ ∈ linearExtensions P, ((σ x).val : ℚ)) / (extCount P : ℚ)
def totalSlotBound (D : ℕ) : ℕ :=
  D * (D + 2) * (D + 1) ^ (D - 2)
def oneNbhdDeletionSet (P : FinPoset V) (x y w : V) : Finset V :=
  if P.lt y w then
    insert w (Finset.univ.filter (fun u => P.lt u w ∧ P.incomp u x))
  else if P.lt w x then
    insert w (Finset.univ.filter (fun v => P.lt w v ∧ P.incomp v y))
  else
    insert x (insert y
      ((Finset.univ.filter (fun u => P.lt u y ∧ P.incomp u w)) ∪
       (Finset.univ.filter (fun v => P.lt x v ∧ P.incomp v w))))
theorem min_incomparability_average (P : FinPoset V) (D : ℕ) (hmin_card : 2 ≤ (minElems P).card) (hdeg : ∀ w ∈ minElems P, incompDeg P w ≤ D) (v₁ : V) : (((minElems P).card - 1 : ℕ) : ℚ) / (D + 1 : ℚ) ≤ avgRank0 P v₁ ∧ (1 : ℚ) / (D + 1 : ℚ) ≤ avgRank0 P v₁ := by sorry
end NeighborhoodDefs
theorem one_neighborhood_deletion_bound {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (D : ℕ) (hD : 2 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D) {x y w : V} (hxy : P.incomp x y) (htriple : 0 < tripleBefore P y w x) : (oneNbhdDeletionSet P x y w).card ≤ D ∧
    extCount P ≤ totalSlotBound D * tripleBefore P y w x ∧ (1 : ℚ) / (totalSlotBound D : ℚ) ≤
      (tripleBefore P y w x : ℚ) / (extCount P : ℚ) := by sorry
theorem one_neighborhood_deletion_subset_incompNbhd {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) {x y w : V} (hxy : P.incomp x y) (htriple : 0 < tripleBefore P y w x) :
    ∃ v ∈ ({x, y, w} : Set V), oneNbhdDeletionSet P x y w ⊆ incompNbhd P v := by sorry
theorem extCount_posetF5_eq_slot_formula :
    extCount posetF5 = 2 * (2 + 2) * (2 + 1) ^ (2 - 2) := by sorry
/-! ## Barrier Constants, Five-Branch Envelope, and Three-Level Towers -/
section BarrierDefs
def rOneNbhd (D : ℕ) : ℚ :=
  1 / (totalSlotBound D : ℚ)
def etaStar (D : ℕ) : ℚ :=
  309 / (2500 * (totalSlotBound D : ℚ))
def etaACPP (D : ℕ) : ℚ :=
  1 / (12 * ((D + 1 : ℚ) ^ (3 * (D + 1))))
noncomputable def cBFT : ℝ :=
  (5 - Real.sqrt 5) / 10
def caseDQuad (R S : ℚ) : ℚ :=
  5 * S ^ 2 - 2 * (5 - R) * S + (4 - R ^ 2)
inductive Theorem11Case (D : ℕ) (δ : ℝ) : Prop where
  | caseA (h : (1 : ℝ) / 3 ≤ δ)
  | caseB (h : (1 : ℝ) / 3 ≤ δ)
  | caseC (h : (67 : ℝ) / 242 ≤ δ)
  | caseD_nonrigid (R S : ℚ) (hR_lo : rOneNbhd D ≤ R) (hR_hi : R ≤ 1)
      (hS_hi : S < 4 / 5) (hquad : caseDQuad R S ≤ 0) (hδ : (S : ℝ) / 2 ≤ δ)
  | caseD_rigid (M : ℚ) (hM : (1 : ℚ) / (D + 1 : ℚ) ≤ M) (hδ : cBFT + (M : ℝ) / 6 ≤ δ)
def K_one_third : ℕ := 7071323883878
def K_BFT : ℕ := 133588924745
def akKBL2 (E : ℕ) : ℕ := 256 * E ^ 2
def akS0 (E : ℕ) : ℕ := 2 * E + 1
def akK0 (E : ℕ) : ℕ := Nat.clog 2 (16 * akS0 E * E)
def akD (E : ℕ) : ℕ := akS0 E * akK0 E
def akC (E : ℕ) : ℕ := 6000 * (4 * akKBL2 E + 5) * akD E
def akTUpper (E : ℕ) : ℕ := 2 + (4 * akKBL2 E + 5) * Nat.clog 2 (18000 * E)
def akKML (E : ℕ) : ℕ := 1280 * E * akC E * akTUpper E
def akRangeL (E : ℕ) : ℕ := 16 * (akKML E) ^ 2
noncomputable def E_one_third_at (K2 : ℕ) : ℕ := 1680 * 3 ^ K2
noncomputable def E_one_third : ℕ := E_one_third_at (K_one_third ^ 2)
noncomputable def L_one_third : ℕ := akRangeL E_one_third
noncomputable def E_BFT_at (K2 : ℕ) : ℕ :=
  (1680 * 9 ^ K2 + 4 ^ K2 - 1) / 4 ^ K2
noncomputable def E_BFT : ℕ := E_BFT_at (K_BFT ^ 2)
noncomputable def L_BFT : ℕ := akRangeL E_BFT
theorem acpp_sharpened_eta_bound (D : ℕ) (hD : 7 ≤ D) (δ : ℝ) (hbranch : Theorem11Case D δ) :
    cBFT + (etaStar D : ℝ) < δ := by sorry
theorem L_one_third_lt_pow :
    L_one_third < 3 ^ (13 * K_one_third ^ 2) ∧
    13 * K_one_third ^ 2 < 651 * 10 ^ 24 := by sorry
theorem L_BFT_tower_bounds :
    2 ^ (2 ^ 77) < 2 ^ (14 * K_BFT ^ 2) ∧
    2 ^ (14 * K_BFT ^ 2) < L_BFT ∧
    L_BFT < 2 ^ (16 * K_BFT ^ 2) ∧
    2 ^ (16 * K_BFT ^ 2) < 2 ^ (2 ^ 78) := by sorry
theorem eps_star_three_level_tower_and_refute_two_level : (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 80)) < (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 79)) ∧ (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 79)) < etaStar L_BFT ∧
    etaStar L_BFT < (1 : ℚ) / (2 : ℚ) ^ (2 ^ 80) ∧ (1 : ℚ) / (2 : ℚ) ^ (2 ^ 80) < (1 : ℚ) / (2 : ℚ) ^ 80 := by sorry
end BarrierDefs
/-! ## Theorem 7: Tightened Turán–Karamata–Chain Bound, Canopy, and $2^{-2^{2^{66}}}$ Tower -/
section TightenedTowerDefs
def turanChainLen (D m : ℕ) : ℕ :=
  (D * D + D + 2 * m - 1) / (D + 2 * m)
def karamataBound (D m : ℕ) : ℕ :=
  (D + 1 - m / D) ^ (D - m % D) * (D - m / D) ^ (m % D)
def chainTupleCount (D h : ℕ) (s : Fin h → Fin D) : ℕ :=
  (Finset.univ.filter (fun x : Fin h → Fin (2 * D) =>
    (∀ i j : Fin h, i ≤ j → (x i).val ≤ (x j).val) ∧
    (∀ i : Fin h, (s i).val ≤ (x i).val ∧ (x i).val ≤ (s i).val + D))).card
def chainGapBound (D h : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin h → Fin D =>
    ∀ i j : Fin h, i ≤ j → (s i).val ≤ (s j).val)).sup (chainTupleCount D h)
def turanChainBound (D m : ℕ) : ℕ :=
  chainGapBound D (turanChainLen D m) * (D + 1) ^ (D - turanChainLen D m)
def sDagger (D : ℕ) : ℕ :=
  if D ≤ 2 then
    totalSlotBound D
  else if D = 3 then
    42
  else
    max (D * (D + 2) * (D + 1) ^ (D - 3))
      ((Finset.range (D * (D - 1) / 2 + 1)).sup (fun m =>
        min (karamataBound D m) (turanChainBound D m)))
def rDagger (D : ℕ) : ℚ :=
  1 / (sDagger D : ℚ)
def etaDagger (D : ℕ) : ℚ :=
  309 / (2500 * (sDagger D : ℚ))
inductive Theorem11CaseDagger (D : ℕ) (δ : ℝ) : Prop where
  | caseA (h : (1 : ℝ) / 3 ≤ δ)
  | caseB (h : (1 : ℝ) / 3 ≤ δ)
  | caseC (h : (67 : ℝ) / 242 ≤ δ)
  | caseD_nonrigid (R S : ℚ) (hR_lo : rDagger D ≤ R) (hR_hi : R ≤ 1)
      (hS_hi : S < 4 / 5) (hquad : caseDQuad R S ≤ 0) (hδ : (S : ℝ) / 2 ≤ δ)
  | caseD_rigid (M : ℚ) (hM : (1 : ℚ) / (D + 1 : ℚ) ≤ M) (hδ : cBFT + (M : ℝ) / 6 ≤ δ)
def K_one_third_dagger : ℕ := 98470091648
def K_BFT_dagger : ℕ := 1569398780
def K_BFT_dagger_1e5 : ℕ := 1473102812
noncomputable def L_BFT_dagger : ℕ := akRangeL (E_BFT_at (K_BFT_dagger ^ 2))
noncomputable def L_BFT_dagger_1e5 : ℕ := akRangeL (E_BFT_at (K_BFT_dagger_1e5 ^ 2))
noncomputable def canopyConcentration (G₀ τ c_ell : ℝ) : ℝ :=
  2 * Real.exp 1 * G₀ * Real.log G₀ * (1 / G₀ + Real.sqrt 3 / τ) *
    (1 / Real.log G₀ + 2 * Real.sqrt c_ell / τ ^ 2 + 2 / (τ ^ 2 * Real.log G₀)) *
    Real.exp (-Real.sqrt (c_ell - (τ / Real.log G₀) ^ 2) * Real.log G₀)
noncomputable def canopyDeficit (G₀ τ c_ell η : ℝ) : ℝ :=
  8 * Real.sqrt 3 * c_ell * G₀ * (Real.log G₀) ^ 2 /
    (τ ^ 2 * ((1 - η) ^ 2 * G₀ ^ 2 - 1))
theorem turan_karamata_chain_slot_bound {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (D : ℕ) (hD : 3 ≤ D) (hdeg : ∀ v : V, incompDeg P v ≤ D) {x y w : V} (hxy : P.incomp x y) (htriple : 0 < tripleBefore P y w x) :
    extCount P ≤ sDagger D * tripleBefore P y w x ∧
    rDagger D ≤ (tripleBefore P y w x : ℚ) / (extCount P : ℚ) := by sorry
theorem sDagger_strict_lt_totalSlotBound (D : ℕ) (hD : 3 ≤ D) :
    sDagger D < totalSlotBound D := by sorry
theorem etaDagger_strictAnti {D₁ D₂ : ℕ} (hD₁ : 3 ≤ D₁) (hlt : D₁ < D₂) :
    etaDagger D₂ < etaDagger D₁ := by sorry
theorem sDagger_three : sDagger 3 = 42 := by sorry
theorem sDagger_seven : sDagger 7 = 1075648 := by sorry
theorem sDagger_eight : sDagger 8 = 18874368 := by sorry
theorem sDagger_nine : sDagger 9 = 387420489 := by sorry
theorem sDagger_ten : sDagger 10 = 9775473598 := by sorry
theorem etaDagger_seven_ratios : (totalSlotBound 7 : ℚ) / (sDagger 7 : ℚ) = 4608 / 2401 ∧
    etaDagger 7 = 309 / 2689120000 ∧ (6511622731034927 : ℚ) < etaDagger 7 / etaACPP 7 ∧
    etaDagger 7 / etaACPP 7 < 6511622731034928 := by sorry
theorem acpp_sharpened_eta_dagger_bound (D : ℕ) (hD : 7 ≤ D) (δ : ℝ) (hbranch : Theorem11CaseDagger D δ) :
    cBFT + (etaDagger D : ℝ) < δ := by sorry
theorem weighted_telescoping_antichain_sum {b : ℕ} (hb : 2 ≤ b) (a : Fin b → ℝ) : ((b - 1 : ℕ) : ℝ) / (b : ℝ) * (∑ i : Fin b, a i) ≤
      ∑ i : Fin (b - 1),
        max (a ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le b 1)⟩)
            (a ⟨i.val + 1,
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 1)
                (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hb)))⟩) := by sorry
theorem eps_dagger_three_level_tower : (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 66)) < etaDagger L_BFT_dagger ∧
    etaDagger L_BFT_dagger < (1 : ℚ) / (2 : ℚ) ^ (2 ^ 66) ∧ (1 : ℚ) / (2 : ℚ) ^ (2 ^ (2 ^ 65)) < etaDagger L_BFT_dagger_1e5 ∧
    etaDagger L_BFT_dagger_1e5 < (1 : ℚ) / (2 : ℚ) ^ (2 ^ 65) := by sorry
/-! ## Quantitative AK25b Range Bridge & Uniform Canopy / Adapted ACPP Glue -/
def rankProb {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x : V) (k : Fin (Fintype.card V)) : ℚ :=
  (((linearExtensions P).filter (fun σ => σ x = k)).card : ℚ) / (extCount P : ℚ)
def rankVar {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x : V) : ℚ :=
  ∑ k : Fin (Fintype.card V), rankProb P x k * ((k.val : ℚ) - avgRank0 P x) ^ 2
def IsLogConcaveSeq {n : ℕ} (p : Fin n → ℚ) : Prop :=
  (∀ k : Fin n, 0 ≤ p k) ∧
  (∀ (i : ℕ) (hi : i + 2 < n),
    p ⟨i, Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi)⟩ *
      p ⟨i + 2, hi⟩ ≤
    p ⟨i + 1, Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi⟩ ^ 2) ∧
  (∀ (i j k : Fin n), i.val ≤ j.val → j.val ≤ k.val →
    0 < p i → 0 < p k → 0 < p j)
def posetWidthLe {V : Type u} [DecidableEq V] (P : FinPoset V) (K : ℕ) : Prop :=
  ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → P.incomp x y) → A.card ≤ K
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
theorem rankVar_le_of_logConcave_mode {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x : V) (m : Fin (Fintype.card V)) {ε₁ : ℚ} (hε : 0 < ε₁) (hm : ε₁ ≤ rankProb P x m) (hmode : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ rankProb P x m) (hlc : IsLogConcaveSeq (rankProb P x)) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      (2 : ℚ) ≤ rankProb P x m * (r₀ : ℚ) ∧
      (r₀ : ℚ) ≤ 2 / rankProb P x m + 1 ∧
      rankVar P x ≤ (r₀ : ℚ) ^ 2 + 22 * rankProb P x m * (r₀ : ℚ) ^ 3 ∧
      rankVar P x ≤ 67 * (r₀ : ℚ) ^ 2 ∧
      rankVar P x ≤ 603 / ε₁ ^ 2 := by sorry
theorem rankVar_gt_of_max_rankProb_le {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x : V) {ε₂ : ℚ} (hε_pos : 0 < ε₂) (hε_hi : ε₂ ≤ (1 : ℚ) / 12) (hmax : ∀ k : Fin (Fintype.card V), rankProb P x k ≤ ε₂) :
    1 / (288 * ε₂ ^ 2) < rankVar P x := by sorry
theorem variance_averaging_exists_heavy_mode {V : Type u} [Fintype V] [DecidableEq V] (Q : FinPoset V) (A₀ A' : Finset V) {ε₁ : ℚ} {E : ℕ} (hε_pos : 0 < ε₁) (hε_le : ε₁ ≤ 1) (hE : (1680 : ℚ) / ε₁ ≤ (E : ℚ)) (hA'_ne : A'.Nonempty) (hcard : A₀.card ≤ 2 * A'.card) (hvar : (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ (A₀.card : ℚ) * (603 / ε₁ ^ 2)) :
    2 * (4 * (603 / ε₁ ^ 2) + 4) < 1 / (288 * (ε₁ / 1680) ^ 2) ∧
    2 * (A'.filter (fun x => ∀ k : Fin (Fintype.card V),
        rankProb Q x k ≤ 1 / (E : ℚ))).card < A'.card := by sorry
theorem ak_constants_quantitative_bounds (E : ℕ) (hE : 1 ≤ E) : (1 - 1 / (8 * (E : ℚ)) <
      4 * (8 * (E : ℚ)) * (4 * (8 * (E : ℚ)) - 1) / (4 * (8 * (E : ℚ)) + 1) ^ 2) ∧ ((1 / 4 : ℚ) ≤ (1 - 1 / (8 * (E : ℚ))) ^ (8 * E)) ∧ (4 / (8 * (E : ℚ)) ≤ (1 / (E : ℚ)) / 2) ∧ (4 * (akS0 E : ℚ) / (2 : ℚ) ^ (akK0 E) ≤ (1 / (E : ℚ)) / 4) ∧ (∀ t : ℕ, (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ (t - 2) < (18000 * E : ℚ) →
      t < akTUpper E) ∧ (16 * akC E * akTUpper E ≤ akKML E) ∧ (∀ E' : ℕ, E ≤ E' → akRangeL E ≤ akRangeL E') := by sorry
theorem E_BFT_at_exact_ceil (K2 : ℕ) : (E_one_third_at K2 : ℚ) = 1680 / (2 * (1 / 6 : ℚ)) ^ K2 ∧ ((E_BFT_at K2 - 1 : ℕ) : ℚ) < 1680 / (2 * (2 / 9 : ℚ)) ^ K2 ∧
    1680 / (2 * (2 / 9 : ℚ)) ^ K2 ≤ (E_BFT_at K2 : ℚ) := by sorry
theorem ak25b_slope_growth_cap (E : ℕ) (hE : 1 ≤ E) (t : ℕ) (r : ℕ → ℚ) (hr0 : (1 / 6000 : ℚ) ≤ r 0) (hstep : ∀ k : ℕ, k + 2 < t →
      (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) * r k ≤ r (k + 1)) (hhi : ∀ k : ℕ, k + 1 < t → r k < (3 * E : ℚ)) : (1 + 1 / (4 * (akKBL2 E : ℚ) + 5)) ^ (t - 2) < (18000 * E : ℚ) ∧
    t < akTUpper E := by sorry
theorem ak25b_quarter_pair_range_bound {V : Type u} [Fintype V] [DecidableEq V] (P Q : FinPoset V) (A₀ B₀ A' B' I_A I_B : Finset V) {ε₁ : ℚ} {E : ℕ} (hε₁_pos : 0 < ε₁) (hε₁_le : ε₁ ≤ 1) (hE : (1680 : ℚ) / ε₁ ≤ (E : ℚ)) (hA₀_ne : A₀.Nonempty) (hA₀_le_B₀ : A₀.card ≤ B₀.card) (hA'_sub : A' ⊆ A₀) (hA_guard : A₀.card ≤ 2 * A'.card) (hB_guard : B₀.card ≤ 2 * B'.card) (hIB_sub : B' ⊆ I_B) (hqpair : I_A.card * I_B.card ≤ 4 * (A'.card * B'.card)) (hvar_P : ∀ x ∈ A₀, rankVar P x ≤ 603 / ε₁ ^ 2) (hvar_cond : (1 / 2 : ℚ) * (∑ x ∈ A', rankVar Q x) ≤ ∑ x ∈ A', rankVar P x) (hsec4 : 2 * akKML E < B'.card →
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
    B₀.card ≤ 2 * I_B.card ∧ B₀.card ≤ 4 * akKML E := by sorry
theorem ak25b_quantitative_range_bridge {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (K : ℕ) {ε₀ : ℚ} (E : ℕ) (hε₀_pos : 0 < ε₀) (hε₀_hi : ε₀ ≤ (1 : ℚ) / 2) (hE : (1680 : ℚ) / (2 * ε₀) ^ (K ^ 2) ≤ (E : ℚ)) (hw : posetWidthLe P K) (hbal : posetBalance P ≤ (1 : ℚ) / 2 - ε₀) (hAK : AK25bQuantitativeHyp P K ε₀ E) :
    ∀ v : V, incompDeg P v ≤ akRangeL E := by sorry
theorem ak25b_range_bridge_specializations {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) : (posetWidthLe P K_one_third → posetBalance P ≤ (1 : ℚ) / 3 →
      AK25bQuantitativeHyp P K_one_third (1 / 6) E_one_third →
      ∀ v : V, incompDeg P v ≤ L_one_third ∧ incompDeg P v < 3 ^ (13 * K_one_third ^ 2)) ∧ (posetWidthLe P K_BFT → posetBalance P ≤ (5 : ℚ) / 18 →
      AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT →
      ∀ v : V, incompDeg P v ≤ L_BFT ∧ incompDeg P v < 2 ^ (2 ^ 78)) ∧ (posetWidthLe P K_BFT_dagger → posetBalance P ≤ (5 : ℚ) / 18 →
      AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2)) →
      ∀ v : V, incompDeg P v ≤ L_BFT_dagger ∧ incompDeg P v < 2 ^ (2 ^ 66)) ∧ (posetWidthLe P K_BFT_dagger_1e5 → posetBalance P ≤ (5 : ℚ) / 18 →
      AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2)) →
      ∀ v : V, incompDeg P v ≤ L_BFT_dagger_1e5 ∧ incompDeg P v < 2 ^ (2 ^ 65)) := by sorry
noncomputable def canopyConcentrationAt (G τ : ℝ) (j₀ : ℕ) : ℝ :=
  2 * Real.exp 1 * (1 + Real.sqrt 3 * G / τ) *
    (1 + 2 * Real.sqrt (j₀ : ℝ) / τ + 2 / τ ^ 2) *
    Real.exp (-τ * Real.sqrt (j₀ : ℝ))
theorem tightened_canopy_uniform : (∀ G : ℝ, 982000000 ≤ G →
      (∃ j₀ : ℕ,
        (31 / 5 : ℝ) * (Real.log G) ^ 2 / (17273 / 500000 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (31 / 5 : ℝ) * (Real.log G) ^ 2 / (17273 / 500000 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (17273 / 500000) j₀ ≤ canopyConcentration G (17273 / 500000) (31 / 5)) ∧
      canopyConcentration G (17273 / 500000) (31 / 5) <
        (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2 / (1 + (1 / 25 : ℝ) ^ 2 * (17273 / 500000 : ℝ) ^ 2) ∧
      canopyDeficit G (17273 / 500000) (31 / 5) (1 / 25) < 17273 / 500000 ∧
      (1 / 3 : ℝ) < Real.exp (-1) - 17273 / 500000) ∧ (∀ G : ℝ, 40800000 ≤ G →
      (∃ j₀ : ℕ,
        (59 / 10 : ℝ) * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (59 / 10 : ℝ) * (Real.log G) ^ 2 / (90057 / 1000000 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (90057 / 1000000) j₀ ≤ canopyConcentration G (90057 / 1000000) (59 / 10)) ∧
      canopyConcentration G (90057 / 1000000) (59 / 10) <
        (1 / 22 : ℝ) ^ 2 * (90057 / 1000000 : ℝ) ^ 2 / (1 + (1 / 22 : ℝ) ^ 2 * (90057 / 1000000 : ℝ) ^ 2) ∧
      canopyDeficit G (90057 / 1000000) (59 / 10) (1 / 22) < 90057 / 1000000 ∧
      cBFT + 1 / 700 < Real.exp (-1) - 90057 / 1000000) ∧ (∀ G : ℝ, 38900000 ≤ G →
      (∃ j₀ : ℕ,
        (59 / 10 : ℝ) * (Real.log G) ^ 2 / (22869 / 250000 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (59 / 10 : ℝ) * (Real.log G) ^ 2 / (22869 / 250000 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (22869 / 250000) j₀ ≤ canopyConcentration G (22869 / 250000) (59 / 10)) ∧
      canopyConcentration G (22869 / 250000) (59 / 10) <
        (1 / 22 : ℝ) ^ 2 * (22869 / 250000 : ℝ) ^ 2 / (1 + (1 / 22 : ℝ) ^ 2 * (22869 / 250000 : ℝ) ^ 2) ∧
      canopyDeficit G (22869 / 250000) (59 / 10) (1 / 22) < 22869 / 250000 ∧
      cBFT + 1 / 100000 < Real.exp (-1) - 22869 / 250000) := by sorry
theorem canopy_deficit_from_antichain_telescoping {b : ℕ} (hb : 2 ≤ b) (h a : Fin b → ℝ) {G τ c_ell η δ : ℝ} (hτ : 0 < τ) (hη_lt : η < 1) (hG : 1 < G) (hden_pos : 0 < (1 - η) ^ 2 * G ^ 2 - 1) (hspan_nn : h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ ≤
      h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩) (hspan_ub : h ⟨b - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb) Nat.zero_lt_one⟩ -
      h ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hb⟩ ≤
      c_ell * G * (Real.log G) ^ 2 / τ ^ 2) (ha_pos : ∀ i, 0 < a i) (ha_sum : (b : ℝ) ^ 2 / 2 ≤ ∑ i : Fin b, a i) (hb_ge : (1 - η) * G ≤ 2 * (b : ℝ) - 1) (hbal : ∀ j : Fin (b - 1),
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
    Real.exp (-1) - canopyDeficit G τ c_ell η ≤ δ := by sorry
noncomputable def acppClaim25F (s : ℝ) : ℝ :=
  max ((7 / 2 : ℝ) * Real.sqrt (s ^ 2 + 1 / 4) - 1 / 4) ((7 / 2 : ℝ) * s)
theorem acppClaim25F_strictMono_and_antitone_R : (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ → acppClaim25F s₁ < acppClaim25F s₂) ∧ (∀ R₁ R₂ S : ℝ, 0 < S → 0 ≤ R₁ → R₁ ≤ R₂ → R₂ ≤ S →
      acppClaim25F (1 - R₂ / S) ≤ acppClaim25F (1 - R₁ / S)) := by sorry
theorem acpp_claim25_imp_caseDQuad {R S : ℚ} (hS_pos : 0 < S) (hS_hi : S < (4 : ℚ) / 5) (hR_nn : 0 ≤ R) (hR_le : R ≤ S) (hclaim : (7 : ℝ) ≤ (S : ℝ) * (9 + acppClaim25F (1 - (R : ℝ) / (S : ℝ)))) :
    acppClaim25F (1 - (R : ℝ) / (S : ℝ)) =
      (7 / 2 : ℝ) * Real.sqrt ((1 - (R : ℝ) / (S : ℝ)) ^ 2 + 1 / 4) - 1 / 4 ∧
    caseDQuad R S ≤ 0 ∧ (1 : ℝ) / (5 + 3 * Real.sqrt 5) < (309 / 2500 : ℝ) := by sorry
theorem adjacent_inversions_imp_rigid_structure {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) {x y z : V} (hxz : P.lt x z) (hxy : P.incomp x y) (hyz : P.incomp y z) (hcov : ∀ w : V, ¬ (P.lt x w ∧ P.lt w z)) (htrip : ∀ w : V, tripleBefore P y w x = 0 ∧ tripleBefore P z w y = 0) : (∀ w : V, P.lt y w → P.lt x w) ∧ (∀ w : V, P.lt w x → P.lt w y) ∧ (∀ w : V, P.lt z w → P.lt y w) ∧ (∀ w : V, P.lt w y → P.lt w z) ∧
    incompNbhd P y = {x, z} ∧
    avgRank0 P y = ((lowerSet P y).card : ℚ) + 1 - pairProb P y x + pairProb P z y := by sorry
theorem acpp_rigid_displacement_imp_M_div_six {a M : ℚ} (ha : a < (1 : ℚ) / 3) (hM_pos : 0 < M) (hM_le : M ≤ a - (1 - a) * (1 - 3 * a) / (1 - 2 * a)) :
    cBFT + (M : ℝ) / 6 < (a : ℝ) := by sorry
theorem acpp_rigid_claim43_displacement_bound {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (v : Fin (Fintype.card V) ≃ V) (i₀ k₀ k₁ k₂ : Fin (Fintype.card V)) (hi₀ : i₀.val = 0) (hk₁ : k₁.val = k₀.val + 1) (hk₂ : k₂.val = k₀.val + 2) (hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v i) ≤ avgRank0 P (v j)) (hxz : P.lt (v k₀) (v k₂)) (hxy : P.incomp (v k₀) (v k₁)) (hyz : P.incomp (v k₁) (v k₂)) (hcov : ∀ w : V, ¬ (P.lt (v k₀) w ∧ P.lt w (v k₂))) (htrip : ∀ w : V,
      tripleBefore P (v k₁) w (v k₀) = 0 ∧ tripleBefore P (v k₂) w (v k₁) = 0) (hspan : avgRank0 P (v k₂) ≤ avgRank0 P (v k₀) + 2) (hext : ∀ i : Fin (Fintype.card V),
      |avgRank0 P (v i) - (i.val : ℚ)| ≤
        max |avgRank0 P (v k₀) - (k₀.val : ℚ)|
            |avgRank0 P (v k₂) - (k₂.val : ℚ)|) (hbal_le : posetBalance P ≤ (1 : ℚ) / 3) :
    k₀.val = (lowerSet P (v k₁)).card ∧
    pairProb P (v k₁) (v k₀) ≤ posetBalance P ∧
    pairProb P (v k₂) (v k₁) ≤ posetBalance P ∧ ((1 - posetBalance P) * (1 - 3 * posetBalance P) / (1 - 2 * posetBalance P) - posetBalance P ≤
        avgRank0 P (v k₂) - (k₂.val : ℚ) ∧
      avgRank0 P (v k₀) - (k₀.val : ℚ) ≤
        posetBalance P -
          (1 - posetBalance P) * (1 - 3 * posetBalance P) / (1 - 2 * posetBalance P)) ∧
    avgRank0 P (v i₀) ≤
      max |avgRank0 P (v k₀) - (k₀.val : ℚ)| |avgRank0 P (v k₂) - (k₂.val : ℚ)| ∧
    avgRank0 P (v i₀) ≤
      posetBalance P -
        (1 - posetBalance P) * (1 - 3 * posetBalance P) / (1 - 2 * posetBalance P) := by sorry
def rankDiffVar {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x y : V) : ℚ :=
  (∑ σ ∈ linearExtensions P,
    ((((σ x).val : ℚ) - ((σ y).val : ℚ)) - (avgRank0 P x - avgRank0 P y)) ^ 2) /
    (extCount P : ℚ)
def orderPolytopeVar {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x y : V) : ℚ :=
  rankDiffVar P x y +
    (∑ σ ∈ linearExtensions P,
      |((σ x).val : ℚ) - ((σ y).val : ℚ)| *
        ((Fintype.card V : ℚ) + 1 - |((σ x).val : ℚ) - ((σ y).val : ℚ)|) /
        ((Fintype.card V : ℚ) + 2)) /
      (extCount P : ℚ)
noncomputable def orderPolytopeDev {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x y : V) : ℝ :=
  Real.sqrt (orderPolytopeVar P x y : ℝ)
def acppWindow {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x : V) : ℚ :=
  (∑ σ ∈ linearExtensions P,
    ((((σ x).val + 1 : ℕ) : ℚ) -
      (((Finset.univ.filter (fun y : V => P.lt y x)).sup (fun y => (σ y).val + 1) : ℕ) : ℚ))) /
    (extCount P : ℚ)
structure ACPPOrderPolytopeHyp {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) : Prop where
  log_concave_balance :
    ∀ x y : V, x ≠ y →
      Real.exp (-1) - |(avgRank0 P x : ℝ) - (avgRank0 P y : ℝ)| / orderPolytopeDev P x y ≤
        (pairBalance P x y : ℝ)
  log_concave_tail :
    ∀ x y : V, avgRank0 P x < avgRank0 P y →
      (pairProb P y x : ℝ) ≤
        Real.exp (1 - ((avgRank0 P y : ℝ) - (avgRank0 P x : ℝ)) / orderPolytopeDev P x y)
  window_antichain_sum :
    ∀ B : Finset V, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y) →
      (B.card : ℝ) ^ 2 / 2 ≤ ∑ x ∈ B, (acppWindow P x : ℝ)
  shepp_correlation :
    ∀ x y z : V, avgRank0 P x ≤ avgRank0 P y → avgRank0 P y ≤ avgRank0 P z →
      orderPolytopeDev P x z ^ 2 ≤ orderPolytopeDev P x y ^ 2 + orderPolytopeDev P y z ^ 2
def HaqiIdealHyp (V : Type u) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (Q : FinPoset V) (I : Finset V), I.Nonempty →
    (∀ x y : V, y ∈ I → Q.lt x y → x ∈ I) →
    ∃ x ∈ I, (∀ y ∈ I, ¬ Q.lt x y) ∧
      (I.card : ℝ) - ((I.filter (fun u => ∀ v ∈ I, ¬ Q.lt u v)).card : ℝ) ≤ (avgRank0 Q x : ℝ)
theorem orderPolytopeDev_symm {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x y : V) :
    orderPolytopeDev P x y = orderPolytopeDev P y x := by sorry
theorem orderPolytopeDev_pos {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    0 < orderPolytopeDev P x y := by sorry
theorem acppWindow_ge_one {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (x : V) :
    (1 : ℝ) ≤ (acppWindow P x : ℝ) := by sorry
theorem acppWindow_div_sqrt3_le_orderPolytopeDev {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) {x y : V} (hne : x ≠ y) :
    (acppWindow P x : ℝ) / Real.sqrt 3 ≤ orderPolytopeDev P x y := by sorry
theorem cond_height_cauchy_schwarz {V : Type u} [Fintype V] [DecidableEq V] (P Q : FinPoset V) (hQ_ext : ∀ x y : V, P.lt x y → Q.lt x y) (s t : V) :
    |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
      ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))| ≤
      Real.sqrt (rankDiffVar P s t : ℝ) *
        Real.sqrt ((1 - (extCount Q : ℝ) / (extCount P : ℝ)) /
          ((extCount Q : ℝ) / (extCount P : ℝ))) ∧
    |((avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ)) -
      ((avgRank0 P t : ℝ) - (avgRank0 P s : ℝ))| ≤
      orderPolytopeDev P s t *
        Real.sqrt ((1 - (extCount Q : ℝ) / (extCount P : ℝ)) /
          ((extCount Q : ℝ) / (extCount P : ℝ))) := by sorry
theorem haqi_ideal_gap_bound {V : Type u} [Fintype V] [DecidableEq V] (hHaqi : HaqiIdealHyp V) (Q : FinPoset V) (I : Finset V) (hI_ne : I.Nonempty) (hJ_ne : (Finset.univ \ I).Nonempty) (hI_ideal : ∀ x y : V, y ∈ I → Q.lt x y → x ∈ I) :
    ∃ s ∈ I, ∃ t ∈ Finset.univ \ I,
      (avgRank0 Q t : ℝ) - (avgRank0 Q s : ℝ) ≤
        ((I.filter (fun x => ∀ y ∈ I, ¬ Q.lt x y)).card : ℝ) +
        (((Finset.univ \ I).filter (fun y => ∀ x ∈ Finset.univ \ I, ¬ Q.lt x y)).card : ℝ) - 1 := by sorry
theorem acpp_canopy_cond_height_loss {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (v_ord : Fin (Fintype.card V) ≃ V) (hmono : ∀ i j : Fin (Fintype.card V), i ≤ j → avgRank0 P (v_ord i) ≤ avgRank0 P (v_ord j)) (k₀ : ℕ) (hk₀ : k₀ + 1 < Fintype.card V) {G τ η ℓ : ℝ} {j₀ : ℕ} (hG_eq : G = (avgRank0 P (v_ord ⟨k₀ + 1, hk₀⟩) : ℝ) -
      (avgRank0 P (v_ord ⟨k₀, Nat.lt_of_succ_lt hk₀⟩) : ℝ)) (hG_pos : 0 < G) (hG_max : ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
      (avgRank0 P (v_ord ⟨i + 1, hi⟩) : ℝ) -
        (avgRank0 P (v_ord ⟨i, Nat.lt_of_succ_lt hi⟩) : ℝ) ≤ G) (hτ_pos : 0 < τ) (hη_pos : 0 < η) (hη_lt : η < 1) (hℓ_pos : 0 < ℓ) (hbal : (posetBalance P : ℝ) ≤ Real.exp (-1) - τ) (hj₀ : (j₀ : ℝ) * G ≤ ℓ) (hconc : canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)) :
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
      (∀ x ∈ B, ∀ y ∈ B, (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ ℓ) := by sorry
theorem acpp_canopy_antichain_pair_transfer {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (B : Finset V) (hB_anti : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → P.incomp x y) (hB_card : 2 ≤ B.card) {G τ c_ell η : ℝ} (hτ : 0 < τ) (hη_lt : η < 1) (hG : 1 < G) (hden_pos : 0 < (1 - η) ^ 2 * G ^ 2 - 1) (hB_ge : (1 - η) * G ≤ 2 * (B.card : ℝ) - 1) (hB_span : ∀ x ∈ B, ∀ y ∈ B,
      (avgRank0 P y : ℝ) - (avgRank0 P x : ℝ) ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2) :
    ∃ x ∈ B, ∃ y ∈ B,
      P.incomp x y ∧
      Real.exp (-1) - canopyDeficit G τ c_ell η ≤ (pairBalance P x y : ℝ) ∧
      Real.exp (-1) - canopyDeficit G τ c_ell η ≤ (posetBalance P : ℝ) := by sorry
theorem acpp_large_width_canopy_lower_bound {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (K : ℕ) (hK : 1 ≤ K) {G₀ τ c_ell η : ℝ} (hτ_pos : 0 < τ) (hτ_lt : τ < Real.exp (-1)) (hη_pos : 0 < η) (hη_lt : η < 1) (hc_pos : 0 < c_ell) (hG₀ : 1 < G₀) (hK_ge : 2 * Real.sqrt 3 * G₀ / τ ≤ (K : ℝ)) (hcert : ∀ G : ℝ, G₀ ≤ G →
      (∃ j₀ : ℕ, (j₀ : ℝ) * G ≤ c_ell * G * (Real.log G) ^ 2 / τ ^ 2 ∧
        canopyConcentrationAt G τ j₀ < η ^ 2 * τ ^ 2 / (1 + η ^ 2 * τ ^ 2)) ∧
      canopyDeficit G τ c_ell η < τ ∧
      1 < (1 - η) * G) :
    posetWidthLe P K ∨ Real.exp (-1) - τ < (posetBalance P : ℝ) := by sorry
theorem base_canopy_uniform : (∀ G : ℝ, (19 / 7 : ℝ) ^ 25 ≤ G →
      (∃ j₀ : ℕ,
        (25 : ℝ) * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (25 : ℝ) * (Real.log G) ^ 2 / (17 / 500 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (17 / 500) j₀ ≤ canopyConcentration G (17 / 500) 25) ∧
      canopyConcentration G (17 / 500) 25 <
        (1 / 2 : ℝ) ^ 2 * (17 / 500 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (17 / 500 : ℝ) ^ 2) ∧
      canopyDeficit G (17 / 500) 25 (1 / 2) < 17 / 500 ∧
      (1 / 3 : ℝ) < Real.exp (-1) - 17 / 500) ∧ (∀ G : ℝ, (19 / 7 : ℝ) ^ 22 ≤ G →
      (∃ j₀ : ℕ,
        (25 : ℝ) * (Real.log G) ^ 2 / (9 / 100 : ℝ) ^ 2 - 1 < (j₀ : ℝ) ∧
        (j₀ : ℝ) ≤ (25 : ℝ) * (Real.log G) ^ 2 / (9 / 100 : ℝ) ^ 2 ∧
        canopyConcentrationAt G (9 / 100) j₀ ≤ canopyConcentration G (9 / 100) 25) ∧
      canopyConcentration G (9 / 100) 25 <
        (1 / 2 : ℝ) ^ 2 * (9 / 100 : ℝ) ^ 2 / (1 + (1 / 2 : ℝ) ^ 2 * (9 / 100 : ℝ) ^ 2) ∧
      canopyDeficit G (9 / 100) 25 (1 / 2) < 9 / 100 ∧
      cBFT + 1 / 700 < Real.exp (-1) - 9 / 100) := by sorry
def strictLowerChain {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun u => ∀ x y : V, P.incomp x y → P.lt u x)
def min2Core {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) :
    FinPoset {z : V // z ∉ strictLowerChain P} :=
  P.subposet (fun z => z ∉ strictLowerChain P)
theorem min2Core_reduction {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hnc : ∃ x y : V, P.incomp x y) :
    (∃ x y : {z : V // z ∉ strictLowerChain P}, (min2Core P).incomp x y) ∧
    2 ≤ (minElems (min2Core P)).card ∧
    posetBalance (min2Core P) = posetBalance P ∧
    (∀ z : {z : V // z ∉ strictLowerChain P}, incompDeg (min2Core P) z = incompDeg P z.val) ∧
    (∀ K : ℕ, 1 ≤ K → (posetWidthLe (min2Core P) K ↔ posetWidthLe P K)) := by sorry
theorem strip_unique_min_reduction {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (m : V) (hmin : minElems P = {m}) (hnc : ∃ x y : V, P.incomp x y) :
    (∀ z : V, z ≠ m → P.lt m z) ∧
    (∃ x y : {z : V // z ≠ m}, (P.subposet (· ≠ m)).incomp x y) ∧
    posetBalance (P.subposet (· ≠ m)) = posetBalance P ∧
    (∀ z : {z : V // z ≠ m}, incompDeg (P.subposet (· ≠ m)) z = incompDeg P z.val) ∧
    (∀ K : ℕ, 1 ≤ K → (posetWidthLe (P.subposet (· ≠ m)) K ↔ posetWidthLe P K)) := by sorry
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
theorem acpp_small_range_poset_bridge_any_nonchain {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (D : ℕ) (hD : 7 ≤ D) (hnc : ∃ x y : V, P.incomp x y) (hdeg : ∀ v : V, incompDeg P v ≤ D) (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)) :
    cBFT + (etaDagger D : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (etaStar D : ℝ) < (posetBalance P : ℝ) := by sorry
theorem cor6_large_width_one_third {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_one_third ∨
      (Real.exp (-1) - 17 / 500 < (posetBalance P : ℝ) ∧ (1 : ℝ) / 3 < (posetBalance P : ℝ)) := by sorry
theorem cor6_large_width_bft {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT ∨
      (Real.exp (-1) - 9 / 100 < (posetBalance P : ℝ) ∧ cBFT + 1 / 700 < (posetBalance P : ℝ)) := by sorry
theorem cor6_large_range_one_third {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_one_third (1 / 6) E_one_third) :
    (∀ v : V, incompDeg P v ≤ L_one_third) ∨ (1 : ℝ) / 3 < (posetBalance P : ℝ) := by sorry
theorem cor6_large_range_bft {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT) :
    (∀ v : V, incompDeg P v ≤ L_BFT) ∨ (5 : ℚ) / 18 < posetBalance P := by sorry
theorem thm7_antichain_pair_balance_bound {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (B : Finset V) (hB_anti : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → P.incomp u v) (hB_card : 2 ≤ B.card) (x : Fin B.card → V) (hx_inj : Function.Injective x) (hx_mem : ∀ i : Fin B.card, x i ∈ B) (hx_mono : ∀ i j : Fin B.card, i ≤ j → avgRank0 P (x i) ≤ avgRank0 P (x j)) :
    ∃ j : Fin (B.card - 1),
      Real.exp (-1) -
        2 * Real.sqrt 3 *
          ((avgRank0 P (x ⟨B.card - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card) Nat.zero_lt_one⟩) : ℝ) -
           (avgRank0 P (x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hB_card⟩) : ℝ)) /
          ((B.card : ℝ) * ((B.card : ℝ) - 1)) ≤
      (pairBalance P
        (x ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le B.card 1)⟩)
        (x ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt 1)
          (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_succ_le hB_card)))⟩) : ℝ) := by sorry
theorem thm7_tightened_large_width_one_third {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_one_third_dagger ∨ (1 : ℝ) / 3 < (posetBalance P : ℝ) := by sorry
theorem thm7_tightened_large_width_bft {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT_dagger ∨ cBFT + 1 / 700 < (posetBalance P : ℝ) := by sorry
theorem thm7_tightened_large_width_1e5 {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) :
    posetWidthLe P K_BFT_dagger_1e5 ∨ cBFT + 1 / 100000 < (posetBalance P : ℝ) := by sorry
theorem thm7_tightened_large_range_bft {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))) :
    (∀ v : V, incompDeg P v ≤ L_BFT_dagger) ∨ (5 : ℚ) / 18 < posetBalance P := by sorry
theorem thm7_tightened_large_range_1e5 {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2))) :
    (∀ v : V, incompDeg P v ≤ L_BFT_dagger_1e5) ∨ cBFT + 1 / 100000 < (posetBalance P : ℝ) := by sorry
theorem global_base_bft_tower_any_nonchain {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hnc : ∃ x y : V, P.incomp x y) (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_BFT (2 / 9) E_BFT) :
    cBFT + (etaStar L_BFT : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 79)) < (posetBalance P : ℝ) := by sorry
theorem global_bft_tower_any_nonchain {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hnc : ∃ x y : V, P.incomp x y) (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_BFT_dagger (2 / 9) (E_BFT_at (K_BFT_dagger ^ 2))) :
    cBFT + (etaDagger L_BFT_dagger : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 66)) < (posetBalance P : ℝ) := by sorry
theorem global_bft_tower_1e5_any_nonchain {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (hnc : ∃ x y : V, P.incomp x y) (hACPP : (1 : ℚ) / 3 ≤ posetBalance P ∨ ACPPExtremalTripleCoreHyp (min2Core P)) (hOP : ACPPOrderPolytopeHyp P) (hHaqi : HaqiIdealHyp V) (hAK : AK25bQuantitativeHyp P K_BFT_dagger_1e5 (2 / 9) (E_BFT_at (K_BFT_dagger_1e5 ^ 2))) :
    cBFT + (etaDagger L_BFT_dagger_1e5 : ℝ) < (posetBalance P : ℝ) ∧
    cBFT + (1 : ℝ) / (2 : ℝ) ^ (2 ^ (2 ^ 65)) < (posetBalance P : ℝ) := by sorry
end TightenedTowerDefs
/-! ## Series-Parallel Posets, $W_7$ Witness, Beta-Mode Bound, Gap Theorem, and Accumulation Point -/
section SeriesParallelDefs
inductive SPPoset : Type where
  | atom : SPPoset
  | parallelSum : SPPoset → SPPoset → SPPoset
  | ordinalSum : SPPoset → SPPoset → SPPoset
  deriving DecidableEq, Repr
def SPPoset.size : SPPoset → ℕ
  | .atom => 1
  | .parallelSum P Q => P.size + Q.size
  | .ordinalSum P Q => P.size + Q.size
def SPPoset.Carrier : SPPoset → Type
  | .atom => Fin 1
  | .parallelSum P Q => P.Carrier ⊕ Q.Carrier
  | .ordinalSum P Q => P.Carrier ⊕ Q.Carrier
instance instFintypeSPCarrier : (S : SPPoset) → Fintype S.Carrier
  | .atom => inferInstanceAs (Fintype (Fin 1))
  | .parallelSum P Q =>
      letI := instFintypeSPCarrier P
      letI := instFintypeSPCarrier Q
      inferInstanceAs (Fintype (P.Carrier ⊕ Q.Carrier))
  | .ordinalSum P Q =>
      letI := instFintypeSPCarrier P
      letI := instFintypeSPCarrier Q
      inferInstanceAs (Fintype (P.Carrier ⊕ Q.Carrier))
instance instDecidableEqSPCarrier : (S : SPPoset) → DecidableEq S.Carrier
  | .atom => inferInstanceAs (DecidableEq (Fin 1))
  | .parallelSum P Q =>
      letI := instDecidableEqSPCarrier P
      letI := instDecidableEqSPCarrier Q
      inferInstanceAs (DecidableEq (P.Carrier ⊕ Q.Carrier))
  | .ordinalSum P Q =>
      letI := instDecidableEqSPCarrier P
      letI := instDecidableEqSPCarrier Q
      inferInstanceAs (DecidableEq (P.Carrier ⊕ Q.Carrier))
def SPPoset.toFinPoset : (S : SPPoset) → FinPoset S.Carrier
  | .atom => FinPoset.singleton
  | .parallelSum P Q => P.toFinPoset.parallelSum Q.toFinPoset
  | .ordinalSum P Q => P.toFinPoset.ordinalSum Q.toFinPoset
def spT : SPPoset :=
  .parallelSum .atom (.ordinalSum .atom .atom)
def spWitness7 : SPPoset :=
  .parallelSum (.ordinalSum spT spT) .atom
def narayanaA : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => narayanaA (n + 2) + narayanaA n
def betaMode (n r : ℕ) : ℚ :=
  (n.choose r : ℚ) * ((r : ℚ) / (n : ℚ)) ^ r * (((n - r : ℕ) : ℚ) / (n : ℚ)) ^ (n - r)
inductive SPPoset.IsChain : SPPoset → Prop where
  | atom : SPPoset.IsChain .atom
  | ordinalSum {P Q : SPPoset} : SPPoset.IsChain P → SPPoset.IsChain Q →
      SPPoset.IsChain (.ordinalSum P Q)
def SPPoset.IsT : SPPoset → Prop
  | .parallelSum P Q =>
      (P.size = 1 ∧ Q.size = 2 ∧ Q.IsChain) ∨ (Q.size = 1 ∧ P.size = 2 ∧ P.IsChain)
  | _ => False
inductive SPPoset.IsInTFamilyOrChain : SPPoset → Prop where
  | atom : SPPoset.IsInTFamilyOrChain .atom
  | tBlock {P : SPPoset} : P.IsT → SPPoset.IsInTFamilyOrChain P
  | ordinalSum {P Q : SPPoset} : SPPoset.IsInTFamilyOrChain P → SPPoset.IsInTFamilyOrChain Q →
      SPPoset.IsInTFamilyOrChain (.ordinalSum P Q)
def SPPoset.IsInTFamily (P : SPPoset) : Prop :=
  P.IsInTFamilyOrChain ∧ ¬ P.IsChain
def tCompositionsTriple : ℕ → List (List Bool) × List (List Bool) × List (List Bool)
  | 0 => ([[]], [[false]], [[false, false]])
  | n + 1 =>
      let p := tCompositionsTriple n
      (p.2.1, p.2.2, p.2.2.map (false :: ·) ++ p.1.map (true :: ·))
def tCompositions (n : ℕ) : List (List Bool) :=
  (tCompositionsTriple n).1
def KahnSaksRangeBound : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ L : ℕ, ∀ (n : ℕ) (P : FinPoset (Fin n)),
    posetBalance P ≤ (1 : ℚ) / 2 - ε → ∀ v : Fin n, incompDeg P v ≤ L
theorem extCount_posetSP7 : extCount posetSP7 = 63 := by sorry
theorem posetBalance_posetSP7 : posetBalance posetSP7 = (8 : ℚ) / 21 := by sorry
theorem extCount_spWitness7 : extCount spWitness7.toFinPoset = 63 := by sorry
theorem posetBalance_spWitness7 : posetBalance spWitness7.toFinPoset = (8 : ℚ) / 21 := by sorry
section SumFormulaStatements
variable {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
theorem extCount_ordinalSum (P : FinPoset V₁) (Q : FinPoset V₂) :
    extCount (P.ordinalSum Q) = extCount P * extCount Q := by sorry
theorem extCount_parallelSum (P : FinPoset V₁) (Q : FinPoset V₂) :
    extCount (P.parallelSum Q) =
      (Fintype.card V₁ + Fintype.card V₂).choose (Fintype.card V₁) *
      extCount P * extCount Q := by sorry
theorem pairBalance_ordinalSum_inl (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    pairBalance (P.ordinalSum Q) (Sum.inl x) (Sum.inl y) = pairBalance P x y := by sorry
theorem pairBalance_parallelSum_inl (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    pairBalance (P.parallelSum Q) (Sum.inl x) (Sum.inl y) = pairBalance P x y := by sorry
end SumFormulaStatements
theorem all_a_ge_4_beta_mode_bound {a b i : ℕ} (ha : 4 ≤ a) (hb : max a 31 ≤ b) (hi_lo : max 2 ((a + 1) / 2 - 2) ≤ i) (hi_hi : i ≤ min (a - 1) ((a + 1) / 2 + 2)) :
    7 * (a : ℚ) * betaMode (a - 1) (i - 1) ≤ (b + 1 : ℚ) := by sorry
theorem series_parallel_gap_theorem (P : SPPoset) (hnc : ¬ P.IsChain) : (1 : ℚ) / 3 ≤ posetBalance P.toFinPoset ∧ (posetBalance P.toFinPoset = (1 : ℚ) / 3 ↔ P.IsInTFamily) ∧ (¬ P.IsInTFamily → (8 : ℚ) / 21 ≤ posetBalance P.toFinPoset) := by sorry
theorem tFamilyCompositions_count_eq_narayanaA_sub_one (n : ℕ) : ((tCompositions n).filter (fun bs => bs.any id)).length = narayanaA n - 1 := by sorry
theorem sp_half_is_accumulation_point :
    ∀ ε : ℚ, 0 < ε → ∃ P : SPPoset,
      (1 : ℚ) / 2 - ε < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset < 1 / 2 := by sorry
theorem series_parallel_unique_accumulation_point (hKS : KahnSaksRangeBound) : (∀ ε : ℚ, 0 < ε → ∃ P : SPPoset,
      (1 : ℚ) / 2 - ε < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset < 1 / 2) ∧ (∀ ε : ℚ, 0 < ε →
      Set.Finite {q : ℚ | ∃ P : SPPoset,
        0 < posetBalance P.toFinPoset ∧ posetBalance P.toFinPoset ≤ (1 : ℚ) / 2 - ε ∧
        posetBalance P.toFinPoset = q}) := by sorry
structure FinPoset.Iso {V₁ : Type u} {V₂ : Type v} (P : FinPoset V₁) (Q : FinPoset V₂) where
  toEquiv : V₁ ≃ V₂
  map_le_iff' : ∀ x y : V₁, P.le x y ↔ Q.le (toEquiv x) (toEquiv y)
def FinPoset.Iso.refl {V₁ : Type u} (P : FinPoset V₁) : FinPoset.Iso P P where
  toEquiv := Equiv.refl V₁
  map_le_iff' := fun _ _ => Iff.rfl
def FinPoset.Iso.symm {V₁ : Type u} {V₂ : Type v} {P : FinPoset V₁} {Q : FinPoset V₂} (e : FinPoset.Iso P Q) : FinPoset.Iso Q P where
  toEquiv := e.toEquiv.symm
  map_le_iff' := fun x y =>
    let hEq : Q.le (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) = Q.le x y :=
      congr (congrArg Q.le (e.toEquiv.apply_symm_apply x)) (e.toEquiv.apply_symm_apply y)
    ⟨fun h => (e.map_le_iff' (e.toEquiv.symm x) (e.toEquiv.symm y)).mpr (Eq.mpr hEq h),
     fun h => Eq.mp hEq ((e.map_le_iff' (e.toEquiv.symm x) (e.toEquiv.symm y)).mp h)⟩
def FinPoset.Iso.trans {V₁ : Type u} {V₂ : Type v} {V₃ : Type*} {P : FinPoset V₁} {Q : FinPoset V₂} {R : FinPoset V₃} (e₁ : FinPoset.Iso P Q) (e₂ : FinPoset.Iso Q R) : FinPoset.Iso P R where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_le_iff' := fun x y => (e₁.map_le_iff' x y).trans (e₂.map_le_iff' _ _)
def spBlock (b : Bool) : SPPoset :=
  if b then spT else .atom
def spOfNonemptyBlocks : Bool → List Bool → SPPoset
  | b, [] => spBlock b
  | b, b' :: tl => .ordinalSum (spBlock b) (spOfNonemptyBlocks b' tl)
def tFamilyIsoSetoid (n : ℕ) : Setoid {P : SPPoset // P.size = n ∧ P.IsInTFamily} where
  r P Q := Nonempty (FinPoset.Iso P.val.toFinPoset Q.val.toFinPoset)
  iseqv :=
    ⟨fun P => ⟨FinPoset.Iso.refl P.val.toFinPoset⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩
theorem spOfNonemptyBlocks_iso_iff (b₁ b₂ : Bool) (tl₁ tl₂ : List Bool) :
    Nonempty (FinPoset.Iso (spOfNonemptyBlocks b₁ tl₁).toFinPoset
      (spOfNonemptyBlocks b₂ tl₂).toFinPoset) ↔
    b₁ :: tl₁ = b₂ :: tl₂ := by sorry
theorem tFamily_existsUnique_canonical_iso (P : SPPoset) (hF : P.IsInTFamily) :
    ∃! p : Bool × List Bool,
      (p.1 :: p.2) ∈ (tCompositions P.size).filter (fun bs => bs.any id) ∧
      Nonempty (FinPoset.Iso P.toFinPoset (spOfNonemptyBlocks p.1 p.2).toFinPoset) := by sorry
theorem tFamily_unlabeled_iso_classes_equiv_fin (n : ℕ) :
    Nonempty (Quotient (tFamilyIsoSetoid n) ≃ Fin (narayanaA n - 1)) := by sorry
end SeriesParallelDefs
/-! ## Contested-Upset Packing, Majority Cycles, and All-$n$ Fibonacci Posets -/
section PackingCyclesFibonacciDefs
variable {V : Type u} [Fintype V] [DecidableEq V]
def isSlaveBool (P : FinPoset V) (x y z : V) : Bool :=
  (decide (P.lt x z) && !decide (P.lt y z)) ||
  (decide (P.lt z y) && !decide (P.lt z x))
def slaveSet (P : FinPoset V) (x y : V) : Finset V :=
  Finset.univ.filter (fun z => isSlaveBool P x y z = true)
def contestedMin (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun z =>
    (minElems P).biUnion (upperSet P) ≠ ∅ ∧
    decide (∃ x ∈ minElems P, P.lt x z) &&
    decide (∃ y ∈ minElems P, ¬ P.lt y z))
theorem contested_upset_packing_theorem (P : FinPoset V) (hpack : 2 ^ ((contestedMin P).card + 1) < ((contestedMin P).card + 2) * (minElems P).card) :
    ∃ x ∈ minElems P, ∃ y ∈ minElems P,
      P.incomp x y ∧ (slaveSet P x y).card ≤ 1 ∧ (slaveSet P y x).card ≤ 1 ∧
      (1 : ℚ) / 3 ≤ pairBalance P x y ∧ (1 : ℚ) / 3 ≤ posetBalance P := by sorry
def majFull (P : FinPoset V) (x y : V) : Prop :=
  x ≠ y ∧ extCount P < 2 * pairBefore P x y
def majInc (P : FinPoset V) (x y : V) : Prop :=
  P.incomp x y ∧ extCount P < 2 * pairBefore P x y
def cycNext {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk)⟩
def IsDirectedCycle {W : Type*} (R : W → W → Prop) (k : ℕ) (v : Fin k → W) : Prop :=
  ∃ hk : 3 ≤ k, Function.Injective v ∧ ∀ i : Fin k, R (v i) (v (cycNext hk i))
def IsChordlessCycle {W : Type*} (R : W → W → Prop) (k : ℕ) (v : Fin k → W) : Prop :=
  ∃ hk : 3 ≤ k, Function.Injective v ∧
    (∀ i : Fin k, R (v i) (v (cycNext hk i))) ∧
    (∀ i j : Fin k, i ≠ j → j ≠ cycNext hk i → ¬ R (v i) (v j))
theorem chordlessCycle_majInc_iff_majFull (P : FinPoset V) (k : ℕ) (v : Fin k → V) :
    IsChordlessCycle (majInc P) k v ↔ IsChordlessCycle (majFull P) k v := by sorry
theorem exists_directedCycle_majInc_iff_majFull (P : FinPoset V) : (∃ (k : ℕ) (v : Fin k → V), IsDirectedCycle (majInc P) k v) ↔ (∃ (k : ℕ) (v : Fin k → V), IsDirectedCycle (majFull P) k v) := by sorry
def IsChainColoring (P : FinPoset V) (m : ℕ) (c : V → Fin m) : Prop :=
  ∀ x y : V, x ≠ y → c x = c y → (P.lt x y ∨ P.lt y x)
theorem no_four_cycle_majInc_of_three_chain_cover (P : FinPoset V) (hcol : ∃ c : V → Fin 3, IsChainColoring P 3 c) :
    ¬ ∃ v : Fin 4 → V, IsDirectedCycle (majInc P) 4 v := by sorry
end PackingCyclesFibonacciDefs
section FibonacciDefs
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n
def fibPoset (n : ℕ) : FinPoset (Fin n) :=
  FinPoset.ofStrictRel
    (fun i j => i.val + 2 ≤ j.val)
    (fun _ _ => inferInstance)
    (fun i h => Nat.not_succ_le_self i.val (Nat.le_of_succ_le h))
    (fun {i j k} h1 h2 => Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right j.val 2) h2))
theorem extCount_fibPoset (n : ℕ) : extCount (fibPoset n) = Nat.fib (n + 1) := by sorry
theorem vajda_lucas_identity (n i : ℕ) (h : 2 * i + 2 ≤ n) :
    5 * (Nat.fib (i + 1) : ℤ) * (Nat.fib (n - 1 - i) : ℤ) =
      (lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * (lucas (n - 2 - 2 * i) : ℤ) := by sorry
theorem posetBalance_fibPoset {n : ℕ} (hn : 3 ≤ n) :
    posetBalance (fibPoset n) = (Nat.fib (n - 1) : ℚ) / (Nat.fib (n + 1) : ℚ) ∧ (1 : ℚ) / 3 ≤ posetBalance (fibPoset n) ∧ (4 ≤ n → (3 : ℚ) / 8 ≤ posetBalance (fibPoset n)) := by sorry
def lucasInt (k : ℤ) : ℤ :=
  if 0 ≤ k then (lucas k.toNat : ℤ)
  else (-1 : ℤ) ^ k.natAbs * (lucas k.natAbs : ℤ)
def IsOrderIdeal {V : Type u} (P : FinPoset V) (I : Finset V) : Prop :=
  ∀ x y : V, y ∈ I → P.lt x y → x ∈ I
instance instDecidableIsOrderIdeal {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (I : Finset V) : Decidable (IsOrderIdeal P I) :=
  inferInstanceAs (Decidable (∀ x y : V, y ∈ I → P.lt x y → x ∈ I))
def orderIdeals {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (IsOrderIdeal P)
theorem vajda_lucas_identity_signed (n i : ℕ) (hi : i + 1 < n) :
    5 * (Nat.fib (i + 1) : ℤ) * (Nat.fib (n - 1 - i) : ℤ) =
      (lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * lucasInt ((n : ℤ) - 2 - 2 * (i : ℤ)) := by sorry
theorem card_orderIdeals_fibPoset {n : ℕ} (hn : 1 ≤ n) : (orderIdeals (fibPoset n)).card = 2 * n := by sorry
theorem fibPoset_boundary_slaveSets {n : ℕ} (hn : 3 ≤ n) :
    slaveSet (fibPoset n)
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩ =
      {⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hn⟩} ∧ (slaveSet (fibPoset n)
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩).card = 1 ∧
    slaveSet (fibPoset n)
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ = ∅ ∧ (slaveSet (fibPoset n)
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩).card = 0 := by sorry
theorem fibPoset_pairBalance_signed_and_unique_boundary {n : ℕ} (hn : 3 ≤ n) (i : ℕ) (hi : i + 1 < n) :
    pairBalance (fibPoset n)
        ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
      ((Nat.fib (i + 1) * Nat.fib (n - 1 - i) : ℕ) : ℚ) / (Nat.fib (n + 1) : ℚ) ∧
    pairBalance (fibPoset n)
        ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
      (((lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * lucasInt ((n : ℤ) - 2 - 2 * (i : ℤ)) : ℤ) : ℚ) /
        (5 * (Nat.fib (n + 1) : ℚ)) ∧ (pairBalance (fibPoset n)
        ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
      posetBalance (fibPoset n) ↔ i = 0 ∨ i = n - 2) := by sorry
end FibonacciDefs
end PosetBalance
