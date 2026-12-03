/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.SeriesParallelTransport

import Mathlib.Tactic

/-!
# Series-Parallel Small-Pair $O(b)$ Stack DP ($2 \le a \le b \le 19$)

Pure-kernel $O(b)$ 1-D stack DP certifying the strict $\frac{8}{21}$ balance gap across
all $2 \le a \le b \le 19$ pairs of $\{\mathbf{1}, T\}$-block compositions (`small_pair_parallelSum_gap`).
Generated and checked by AI systems.
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u v

/-! ## Section 6: Finite $O(b)$ 1-D Stack DP ($2 \le a \le b \le 19$) -/

section SmallPairDP

/-- Auxiliary loop computing prefix sums of `deltaTerm a b i s` from `tbl`. -/
def shufflePrefixRowGo (tbl : List (List ℕ)) (a b i s acc : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 =>
      let dt := ((tbl.getD (i + s) []).getD i 0) *
        ((tbl.getD (a - 1 - i + (b - s)) []).getD (a - 1 - i) 0)
      let acc' := acc + dt
      acc' :: shufflePrefixRowGo tbl a b i (s + 1) acc' rem

/-- Prefix-sum row `[shufflePrefix a b i 0, ..., shufflePrefix a b i (b - 1)]` computed from `tbl`. -/
def shufflePrefixRow (tbl : List (List ℕ)) (a b i : ℕ) : List ℕ :=
  shufflePrefixRowGo tbl a b i 0 0 b

private theorem shufflePrefixRow_go_getD (tbl : List (List ℕ)) (a b i : ℕ)
    (htbl : ∀ n ≤ a + b, ∀ k, ((tbl.getD n []).getD k 0) = n.choose k)
    (hi : i < a) :
    ∀ (rem s acc j : ℕ), s + rem ≤ b → j < rem →
      (shufflePrefixRowGo tbl a b i s acc rem).getD j 0 =
        acc + ∑ t ∈ Finset.range (j + 1), deltaTerm a b i (s + t)
  | 0, _, _, _, _, hj => by omega
  | rem + 1, s, acc, 0, hsr, _ => by
    simp only [shufflePrefixRowGo, List.getD_cons_zero, Finset.sum_range_one, Nat.add_zero]
    rw [htbl (i + s) (by omega) i, htbl (a - 1 - i + (b - s)) (by omega) (a - 1 - i)]
    rfl
  | rem + 1, s, acc, j + 1, hsr, hj => by
    simp only [shufflePrefixRowGo, List.getD_cons_succ]
    rw [shufflePrefixRow_go_getD tbl a b i htbl hi rem (s + 1) _ j (by omega) (by omega)]
    rw [htbl (i + s) (by omega) i, htbl (a - 1 - i + (b - s)) (by omega) (a - 1 - i)]
    change acc + deltaTerm a b i s + ∑ t ∈ Finset.range (j + 1), deltaTerm a b i (s + 1 + t) =
      acc + ∑ t ∈ Finset.range (j + 2), deltaTerm a b i (s + t)
    conv_rhs => rw [Finset.sum_range_succ']
    have hshift : ∀ t ∈ Finset.range (j + 1), deltaTerm a b i (s + 1 + t) =
        deltaTerm a b i (s + (t + 1)) := fun t _ => by congr 1; omega
    rw [Finset.sum_congr rfl hshift, Nat.add_zero, Nat.add_assoc]
    congr 1
    exact Nat.add_comm _ _

theorem shufflePrefixRow_getD {N a b i j : ℕ} (hN : a + b ≤ N) (hi : i < a) (hj : j < b) :
    (shufflePrefixRow (pascalTable N) a b i).getD j 0 = shufflePrefix a b i j := by
  unfold shufflePrefixRow shufflePrefix
  rw [shufflePrefixRow_go_getD (pascalTable N) a b i
    (fun n hn k => pascalTable_getD_eq_choose (by omega)) hi b 0 0 j (by omega) hj]
  simp

/-- Weighted integer numerator $\sum_{(i, w_x) \in dx, (j, w_y) \in dy} w_x w_y \cdot \text{shufflePrefix}(a, b, i, j)$. -/
def pairDistNum (rows : List (ℕ × List ℕ)) (dx dy : List (ℕ × ℕ)) : ℕ :=
  dx.foldl (fun acc ⟨ix, wx⟩ =>
    let row := ((rows.find? (fun p => p.1 == ix)).map Prod.snd).getD []
    dy.foldl (fun acc2 ⟨jy, wy⟩ => acc2 + wx * wy * row.getD jy 0) acc) 0

def blockDists0 (isT : Bool) (pos : ℕ) : List (List (ℕ × ℕ)) :=
  if !isT then [[(pos, 3)]]
  else [[(pos, 2), (pos + 1, 1)], [(pos, 1), (pos + 1, 1), (pos + 2, 1)], [(pos + 1, 1), (pos + 2, 2)]]

/-- Local pattern set for `{1, T}`-compositions of size $a \ge 2$ (0-indexed ranks). -/
def localPatterns0 (a : ℕ) : List (List (List (ℕ × ℕ))) :=
  if a == 2 then [[[(0, 3)], [(1, 3)]]]
  else if a == 3 then [[[(0, 3)], [(1, 3)], [(2, 3)]], blockDists0 true 0]
  else
    let mid0 := (a - 1) / 2
    let lo := if mid0 ≥ 2 then mid0 - 2 else 0
    let hi := min (a - 3) mid0
    let tPats := (List.range (hi + 1 - lo)).map (fun d => blockDists0 true (lo + d))
    let b1 := [[(mid0, 3)], [(mid0 + 1, 3)]]
    if mid0 + 4 ≤ a then tPats ++ [b1, [(mid0, 3)] :: blockDists0 true (mid0 + 1)]
    else tPats ++ [b1]

/-- Does `dy` hit the strict $(8/21, 13/21)$ interval against at least one `dx ∈ pat`? -/
def patternHits (rows : List (ℕ × List ℕ)) (lo hi : ℕ) (pat : List (List (ℕ × ℕ)))
    (dy : List (ℕ × ℕ)) : Bool :=
  pat.any fun dx =>
    let v := 21 * pairDistNum rows dx dy
    decide (lo < v ∧ v < hi)

/-- Right-to-left $O(b)$ stack DP: `true` iff some `{1, T}`-composition of `[pos .. b-1]` avoids hitting `pat`. -/
def dpAvoidStack (rows : List (ℕ × List ℕ)) (lo hi : ℕ) (pat : List (List (ℕ × ℕ))) :
    ℕ → List Bool → List Bool
  | 0, st => st
  | rem + 1, st =>
      let pos := rem
      let d1 := st.headD false
      let d3 := match st with | _ :: _ :: x :: _ => x | _ => false
      let ok1 := d1 && !(patternHits rows lo hi pat [(pos, 3)])
      let ok3 := d3 && !((blockDists0 true pos).any (patternHits rows lo hi pat))
      dpAvoidStack rows lo hi pat rem ((ok1 || ok3) :: st)

def checkSmallPair (tbl : List (List ℕ)) (a b : ℕ) : Bool :=
  let denom := (tbl.getD (a + b) []).getD a 0
  let lo := 8 * 9 * denom
  let hi := 13 * 9 * denom
  let rows : List (ℕ × List ℕ) :=
    (List.range a).map fun i => (i, shufflePrefixRow tbl a b i)
  (localPatterns0 a).all fun pat =>
    !((dpAvoidStack rows lo hi pat b [true]).headD false)

def checkSmallPairsForA (a : ℕ) : Bool :=
  let tbl := pascalTable 38
  (List.range (20 - a)).all fun db =>
    checkSmallPair tbl a (a + db)

private theorem smallPairsCheck_a2 : checkSmallPairsForA 2 = true := by decide
private theorem smallPairsCheck_a3 : checkSmallPairsForA 3 = true := by decide
private theorem smallPairsCheck_a4 : checkSmallPairsForA 4 = true := by decide
private theorem smallPairsCheck_a5 : checkSmallPairsForA 5 = true := by decide
private theorem smallPairsCheck_a6 : checkSmallPairsForA 6 = true := by decide
private theorem smallPairsCheck_a7 : checkSmallPairsForA 7 = true := by decide
private theorem smallPairsCheck_a8 : checkSmallPairsForA 8 = true := by decide
private theorem smallPairsCheck_a9 : checkSmallPairsForA 9 = true := by decide
private theorem smallPairsCheck_a10 : checkSmallPairsForA 10 = true := by decide
private theorem smallPairsCheck_a11 : checkSmallPairsForA 11 = true := by decide
private theorem smallPairsCheck_a12 : checkSmallPairsForA 12 = true := by decide
private theorem smallPairsCheck_a13 : checkSmallPairsForA 13 = true := by decide
private theorem smallPairsCheck_a14 : checkSmallPairsForA 14 = true := by decide
private theorem smallPairsCheck_a15 : checkSmallPairsForA 15 = true := by decide
private theorem smallPairsCheck_a16 : checkSmallPairsForA 16 = true := by decide
private theorem smallPairsCheck_a17 : checkSmallPairsForA 17 = true := by decide
private theorem smallPairsCheck_a18 : checkSmallPairsForA 18 = true := by decide
private theorem smallPairsCheck_a19 : checkSmallPairsForA 19 = true := by decide

theorem checkSmallPair_all {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 19) :
    checkSmallPair (pascalTable 38) a b = true := by
  have hrun : ∀ k, checkSmallPairsForA k = true → a = k →
      checkSmallPair (pascalTable 38) a b = true := by
    intro k hchk hk
    rw [← hk] at hchk
    unfold checkSmallPairsForA at hchk
    dsimp only at hchk
    rw [List.all_eq_true] at hchk
    have h2 := hchk (b - a) (List.mem_range.mpr (by omega))
    rwa [show a + (b - a) = b by omega] at h2
  have hcases : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨
      a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hrun 2 smallPairsCheck_a2 h
  · exact hrun 3 smallPairsCheck_a3 h
  · exact hrun 4 smallPairsCheck_a4 h
  · exact hrun 5 smallPairsCheck_a5 h
  · exact hrun 6 smallPairsCheck_a6 h
  · exact hrun 7 smallPairsCheck_a7 h
  · exact hrun 8 smallPairsCheck_a8 h
  · exact hrun 9 smallPairsCheck_a9 h
  · exact hrun 10 smallPairsCheck_a10 h
  · exact hrun 11 smallPairsCheck_a11 h
  · exact hrun 12 smallPairsCheck_a12 h
  · exact hrun 13 smallPairsCheck_a13 h
  · exact hrun 14 smallPairsCheck_a14 h
  · exact hrun 15 smallPairsCheck_a15 h
  · exact hrun 16 smallPairsCheck_a16 h
  · exact hrun 17 smallPairsCheck_a17 h
  · exact hrun 18 smallPairsCheck_a18 h
  · exact hrun 19 smallPairsCheck_a19 h

/-- Exact correspondence between a realized rank-distribution list `d` (weight sum $3$) and `rankCount`. -/
def RealizesDist {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) (d : List (ℕ × ℕ)) : Prop :=
  ∃ v : V, ∀ r : ℕ, 3 * rankCount P v r =
    (d.foldl (fun acc p => if p.1 == r then acc + p.2 else acc) 0) * extCount P

private theorem realizesDist_of_hasUnitElem {V : Type u} [Fintype V] [DecidableEq V]
    {P : FinPoset V} {pos : ℕ} (h : HasUnitElem P pos) : RealizesDist P [(pos, 3)] := by
  rcases h with ⟨v, hv⟩
  refine ⟨v, fun r => ?_⟩
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, beq_iff_eq]
  rw [hv r]
  by_cases hr : pos = r
  · rw [if_pos hr, if_pos hr.symm]
  · rw [if_neg hr, if_neg (Ne.symm hr), mul_zero, zero_mul]

private theorem realizesDist_of_hasTElems {V : Type u} [Fintype V] [DecidableEq V]
    {P : FinPoset V} {pos : ℕ} (h : HasTElems P pos) :
    ∀ d ∈ blockDists0 true pos, RealizesDist P d := by
  rcases h with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, ⟨v₃, hv₃⟩⟩
  intro d hd
  simp only [blockDists0, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · refine ⟨v₁, fun r => ?_⟩
    rw [hv₁ r]; congr 1
    simp only [List.foldl_cons, List.foldl_nil, beq_iff_eq]
    by_cases h1 : pos = r
    · subst h1; simp [show ¬(pos + 1 = pos) by omega]
    · by_cases h2 : pos + 1 = r
      · subst h2; simp [show ¬(pos = pos + 1) by omega]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · refine ⟨v₂, fun r => ?_⟩
    rw [hv₂ r]; congr 1
    simp only [List.foldl_cons, List.foldl_nil, beq_iff_eq]
    by_cases h1 : pos = r
    · subst h1; simp [show ¬(pos + 1 = pos) by omega, show ¬(pos + 2 = pos) by omega]
    · by_cases h2 : pos + 1 = r
      · subst h2; simp [show ¬(pos = pos + 1) by omega, show ¬(pos + 2 = pos + 1) by omega]
      · by_cases h3 : pos + 2 = r
        · subst h3; simp [show ¬(pos = pos + 2) by omega, show ¬(pos + 1 = pos + 2) by omega]
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · refine ⟨v₃, fun r => ?_⟩
    rw [hv₃ r]; congr 1
    simp only [List.foldl_cons, List.foldl_nil, beq_iff_eq]
    by_cases h1 : pos + 1 = r
    · subst h1; simp [show ¬(pos + 2 = pos + 1) by omega]
    · by_cases h2 : pos + 2 = r
      · subst h2; simp [show ¬(pos + 1 = pos + 2) by omega]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

private theorem exists_localPattern_realized {V : Type u} [Fintype V] [DecidableEq V]
    {P : FinPoset V} {bs : List Bool} (hbc : HasBlockChain P 0 bs)
    (hsz : tBlockSize bs = Fintype.card V) (ha : 2 ≤ Fintype.card V) :
    ∃ pat ∈ localPatterns0 (Fintype.card V), ∀ dx ∈ pat, RealizesDist P dx := by
  set a := Fintype.card V
  by_cases ha2 : a = 2
  · cases bs with
    | nil => simp [tBlockSize] at hsz; omega
    | cons b1 tl1 =>
      cases b1
      · cases tl1 with
        | nil => simp [tBlockSize] at hsz; omega
        | cons b2 tl2 =>
          cases b2
          · refine ⟨[[(0, 3)], [(1, 3)]], ?_, ?_⟩
            · unfold localPatterns0; simp [ha2]
            · intro dx hdx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
              rcases hdx with rfl | rfl
              · exact realizesDist_of_hasUnitElem hbc.1
              · exact realizesDist_of_hasUnitElem hbc.2.1
          · simp [tBlockSize] at hsz; omega
      · simp [tBlockSize] at hsz; omega
  · by_cases ha3 : a = 3
    · cases bs with
      | nil => simp [tBlockSize] at hsz; omega
      | cons b1 tl1 =>
        cases b1
        · cases tl1 with
          | nil => simp [tBlockSize] at hsz; omega
          | cons b2 tl2 =>
            cases b2
            · cases tl2 with
              | nil => simp [tBlockSize] at hsz; omega
              | cons b3 tl3 =>
                cases b3
                · refine ⟨[[(0, 3)], [(1, 3)], [(2, 3)]], ?_, ?_⟩
                  · unfold localPatterns0; simp [ha2, ha3]
                  · intro dx hdx
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
                    rcases hdx with rfl | rfl | rfl
                    · exact realizesDist_of_hasUnitElem hbc.1
                    · exact realizesDist_of_hasUnitElem hbc.2.1
                    · exact realizesDist_of_hasUnitElem hbc.2.2.1
                · simp [tBlockSize] at hsz; omega
            · simp [tBlockSize] at hsz; omega
        · refine ⟨blockDists0 true 0, ?_, realizesDist_of_hasTElems hbc.1⟩
          unfold localPatterns0; simp [ha2, ha3]
    · have ha4 : 4 ≤ a := by omega
      let mid0 := (a - 1) / 2
      -- Scan `bs` for the block covering `mid0`, and if it is a `false`, also inspect the next block!
      have hscan : ∀ (pos : ℕ) (l : List Bool), HasBlockChain P pos l →
          pos ≤ mid0 → mid0 < pos + tBlockSize l → pos + tBlockSize l = a →
          (∃ L : ℕ, L ≤ mid0 ∧ mid0 ≤ L + 2 ∧ L + 3 ≤ a ∧ HasTElems P L) ∨
          (HasUnitElem P mid0 ∧ HasUnitElem P (mid0 + 1)) ∨
          (mid0 + 4 ≤ a ∧ HasUnitElem P mid0 ∧ HasTElems P (mid0 + 1)) := by
        intro pos l
        induction l generalizing pos with
        | nil => intro _ _ hlt _; simp [tBlockSize] at hlt; omega
        | cons b tl ih =>
          intro hbc' hle hlt htot
          cases b with
          | false =>
            simp only [tBlockSize] at hlt htot
            by_cases hm : mid0 = pos
            · subst hm
              cases tl with
              | nil => simp [tBlockSize] at htot; dsimp [mid0] at htot; omega
              | cons b2 tl2 =>
                cases b2
                · exact Or.inr (Or.inl ⟨hbc'.1, hbc'.2.1⟩)
                · simp only [tBlockSize] at htot
                  exact Or.inr (Or.inr ⟨by omega, hbc'.1, hbc'.2.1⟩)
            · exact ih (pos + 1) hbc'.2 (by omega) (by omega) (by omega)
          | true =>
            simp only [tBlockSize] at hlt htot
            by_cases hm : mid0 ≤ pos + 2
            · exact Or.inl ⟨pos, hle, hm, by omega, hbc'.1⟩
            · exact ih (pos + 3) hbc'.2 (by omega) (by omega) (by omega)
      rcases hscan 0 bs hbc (Nat.zero_le _) (by dsimp [mid0]; omega) (by omega) with
        ⟨L, hL1, hL2, hL3, hT⟩ | ⟨hu0, hu1⟩ | ⟨h4, hu0, hT1⟩
      · refine ⟨blockDists0 true L, ?_, realizesDist_of_hasTElems hT⟩
        unfold localPatterns0
        simp only [beq_iff_eq, ha2, ha3, ite_false]
        have hmem_t : blockDists0 true L ∈
            (List.range (min (a - 3) mid0 + 1 - (if mid0 ≥ 2 then mid0 - 2 else 0))).map
              (fun d => blockDists0 true ((if mid0 ≥ 2 then mid0 - 2 else 0) + d)) := by
          rw [List.mem_map]
          refine ⟨L - (if mid0 ≥ 2 then mid0 - 2 else 0), List.mem_range.mpr ?_, ?_⟩
          · split_ifs <;> omega
          · congr 1; split_ifs <;> omega
        by_cases h4' : (a - 1) / 2 + 4 ≤ a
        · simp only [h4', ↓reduceIte]; exact List.mem_append_left _ hmem_t
        · simp only [h4', ↓reduceIte]; exact List.mem_append_left _ hmem_t
      · refine ⟨[[(mid0, 3)], [(mid0 + 1, 3)]], ?_, ?_⟩
        · unfold localPatterns0
          simp only [beq_iff_eq, ha2, ha3, ite_false]
          split_ifs <;> exact List.mem_append_right _ (List.mem_cons_self ..)
        · intro dx hdx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
          rcases hdx with rfl | rfl
          · exact realizesDist_of_hasUnitElem hu0
          · exact realizesDist_of_hasUnitElem hu1
      · refine ⟨[(mid0, 3)] :: blockDists0 true (mid0 + 1), ?_, ?_⟩
        · unfold localPatterns0
          simp only [beq_iff_eq, ha2, ha3, ite_false]
          have h4' : (a - 1) / 2 + 4 ≤ a := h4
          rw [if_pos h4']
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · intro dx hdx
          rcases List.mem_cons.mp hdx with rfl | hmem
          · exact realizesDist_of_hasUnitElem hu0
          · exact realizesDist_of_hasTElems hT1 dx hmem

private theorem foldl_sum_add {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem foldl_filter_weight {d : List (ℕ × ℕ)} {f : ℕ → ℕ} {bound : ℕ}
    (hb : ∀ p ∈ d, p.1 < bound) :
    ∑ r ∈ Finset.range bound,
      (d.foldl (fun acc p => if p.1 == r then acc + p.2 else acc) 0) * f r =
      d.foldl (fun acc p => acc + p.2 * f p.1) 0 := by
  induction d with
  | nil => simp
  | cons hd tl ih =>
    have htl_b : ∀ p ∈ tl, p.1 < bound := fun p hp => hb p (List.mem_cons_of_mem _ hp)
    have hhd_b : hd.1 < bound := hb hd (List.mem_cons_self ..)
    have hstep : ∀ r, (hd :: tl).foldl (fun acc p => if p.1 == r then acc + p.2 else acc) 0 =
        (if hd.1 == r then hd.2 else 0) +
        tl.foldl (fun acc p => if p.1 == r then acc + p.2 else acc) 0 := by
      intro r
      simp only [List.foldl_cons, Nat.zero_add]
      have hgen : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
          l.foldl (fun acc p => if p.1 == r then acc + p.2 else acc) init =
            init + l.foldl (fun acc p => if p.1 == r then acc + p.2 else acc) 0 := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons x xs ihx =>
          intro init
          simp only [List.foldl_cons, Nat.zero_add]
          split_ifs
          · rw [ihx (init + x.2), ihx x.2, Nat.add_assoc]
          · exact ihx init
      split_ifs with h
      · exact hgen tl hd.2
      · simp
    simp_rw [hstep, Nat.add_mul, Finset.sum_add_distrib]
    rw [ih htl_b]
    have h1 : ∑ r ∈ Finset.range bound, (if hd.1 == r then hd.2 else 0) * f r = hd.2 * f hd.1 := by
      rw [Finset.sum_eq_single hd.1]
      · simp
      · intro r _ hne; simp [beq_iff_eq, Ne.symm hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hhd_b))
    rw [h1]
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_sum_add tl (fun p => p.2 * f p.1) (hd.2 * f hd.1)]

private theorem pairDistNum_eq_sum {N a b : ℕ} (hN : a + b ≤ N)
    (dx dy : List (ℕ × ℕ)) (hdx : ∀ p ∈ dx, p.1 < a) (hdy : ∀ p ∈ dy, p.1 < b) :
    let rows := (List.range a).map fun i => (i, shufflePrefixRow (pascalTable N) a b i)
    pairDistNum rows dx dy =
      dx.foldl (fun acc px => acc +
        dy.foldl (fun acc2 py => acc2 + px.2 * py.2 * shufflePrefix a b px.1 py.1) 0) 0 := by
  intro rows
  have hfind : ∀ ix < a, ((rows.find? (fun p => p.1 == ix)).map Prod.snd).getD [] =
      shufflePrefixRow (pascalTable N) a b ix := by
    intro ix hix
    have haux : ∀ (l : List ℕ), ix ∈ l →
        ((l.map (fun i => (i, shufflePrefixRow (pascalTable N) a b i))).find? (fun p => p.1 == ix)) =
          some (ix, shufflePrefixRow (pascalTable N) a b ix) := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons x xs ih =>
        intro hx
        simp only [List.map_cons, List.find?_cons]
        cases h : (x == ix)
        · exact ih (by
            rcases List.mem_cons.mp hx with heq | hmem
            · rw [heq, beq_self_eq_true] at h; cases h
            · exact hmem)
        · have heq : x = ix := beq_iff_eq.mp h
          subst heq; rfl
    rw [haux (List.range a) (List.mem_range.mpr hix)]
    rfl
  unfold pairDistNum
  have hgen : ∀ (l : List (ℕ × ℕ)) (init : ℕ), (∀ p ∈ l, p.1 < a) →
      l.foldl (fun acc px =>
        let row := ((rows.find? (fun p => p.1 == px.1)).map Prod.snd).getD []
        dy.foldl (fun acc2 py => acc2 + px.2 * py.2 * row.getD py.1 0) acc) init =
      l.foldl (fun acc px => acc +
        dy.foldl (fun acc2 py => acc2 + px.2 * py.2 * shufflePrefix a b px.1 py.1) 0) init := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons px xs ih =>
      intro init hl
      have hpx : px.1 < a := hl px (List.mem_cons_self ..)
      have hxs : ∀ p ∈ xs, p.1 < a := fun p hp => hl p (List.mem_cons_of_mem _ hp)
      simp only [List.foldl_cons]
      rw [hfind px.1 hpx]
      have hdy_eq : ∀ (m : List (ℕ × ℕ)) (acc0 : ℕ), (∀ q ∈ m, q.1 < b) →
          m.foldl (fun acc2 py => acc2 + px.2 * py.2 * (shufflePrefixRow (pascalTable N) a b px.1).getD py.1 0) acc0 =
          acc0 + m.foldl (fun acc2 py => acc2 + px.2 * py.2 * shufflePrefix a b px.1 py.1) 0 := by
        intro m
        induction m with
        | nil => intro acc0 _; simp
        | cons py ys ihy =>
          intro acc0 hm
          have hpy : py.1 < b := hm py (List.mem_cons_self ..)
          simp only [List.foldl_cons, Nat.zero_add]
          rw [shufflePrefixRow_getD hN hpx hpy]
          rw [ihy (acc0 + px.2 * py.2 * shufflePrefix a b px.1 py.1) (fun q hq => hm q (List.mem_cons_of_mem _ hq))]
          rw [foldl_sum_add ys (fun q => px.2 * q.2 * shufflePrefix a b px.1 q.1) (px.2 * py.2 * shufflePrefix a b px.1 py.1)]
          omega
      rw [hdy_eq dy init hdy]
      exact ih _ hxs
  exact hgen dx 0 hdx

private theorem nine_mul_pairBefore_eq_pairDistNum {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (hN : Fintype.card V₁ + Fintype.card V₂ ≤ 38)
    {dx dy : List (ℕ × ℕ)} (hdx : ∀ p ∈ dx, p.1 < Fintype.card V₁)
    (hdy : ∀ p ∈ dy, p.1 < Fintype.card V₂)
    (hrx : RealizesDist P dx) (hry : RealizesDist Q dy) :
    let rows := (List.range (Fintype.card V₁)).map
      fun i => (i, shufflePrefixRow (pascalTable 38) (Fintype.card V₁) (Fintype.card V₂) i)
    ∃ (x : V₁) (y : V₂),
      9 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) =
        extCount P * extCount Q * pairDistNum rows dx dy := by
  intro rows
  rcases hrx with ⟨x, hx⟩
  rcases hry with ⟨y, hy⟩
  refine ⟨x, y, ?_⟩
  rw [pairBefore_parallelSum_cross, pairDistNum_eq_sum hN dx dy hdx hdy]
  rw [Finset.mul_sum]
  have h1 : ∀ i ∈ Finset.range (Fintype.card V₁),
      9 * ∑ j ∈ Finset.range (Fintype.card V₂),
        rankCount P x i * rankCount Q y j * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j =
      (3 * rankCount P x i) * ∑ j ∈ Finset.range (Fintype.card V₂),
        (3 * rankCount Q y j) * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j := by
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ i ∈ Finset.range (Fintype.card V₁),
      ∑ j ∈ Finset.range (Fintype.card V₂),
        (3 * rankCount Q y j) * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j =
      extCount Q * dy.foldl (fun acc2 py => acc2 + py.2 * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i py.1) 0 := by
    intro i _
    have hsub : ∀ j ∈ Finset.range (Fintype.card V₂),
        (3 * rankCount Q y j) * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j =
        extCount Q * ((dy.foldl (fun acc p => if p.1 == j then acc + p.2 else acc) 0) *
          shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j) := by
      intro j _; rw [hy j]; ring
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, foldl_filter_weight hdy]
  have h3 : ∀ i ∈ Finset.range (Fintype.card V₁),
      (3 * rankCount P x i) * ∑ j ∈ Finset.range (Fintype.card V₂),
        (3 * rankCount Q y j) * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i j =
      extCount P * extCount Q *
        ((dx.foldl (fun acc p => if p.1 == i then acc + p.2 else acc) 0) *
          dy.foldl (fun acc2 py => acc2 + py.2 * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) i py.1) 0) := by
    intro i hi
    rw [h2 i hi, hx i]; ring
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, foldl_filter_weight hdx]
  congr 1
  have hmul_dy : ∀ (l : List (ℕ × ℕ)) (c : ℕ) (f : ℕ → ℕ),
      c * l.foldl (fun acc py => acc + py.2 * f py.1) 0 =
        l.foldl (fun acc py => acc + c * py.2 * f py.1) 0 := by
    intro l c f
    induction l with
    | nil => simp
    | cons py ys ihy =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_sum_add ys (fun p => p.2 * f p.1) (py.2 * f py.1),
          foldl_sum_add ys (fun p => c * p.2 * f p.1) (c * py.2 * f py.1),
          Nat.mul_add, ihy, ← Nat.mul_assoc]
  have hgen : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
      l.foldl (fun acc px => acc + px.2 * dy.foldl (fun acc2 py => acc2 + py.2 * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) px.1 py.1) 0) init =
      l.foldl (fun acc px => acc + dy.foldl (fun acc2 py => acc2 + px.2 * py.2 * shufflePrefix (Fintype.card V₁) (Fintype.card V₂) px.1 py.1) 0) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons px xs ih =>
      intro init
      simp only [List.foldl_cons]
      rw [hmul_dy dy px.2 (shufflePrefix (Fintype.card V₁) (Fintype.card V₂) px.1)]
      exact ih _
  exact hgen dx 0

/-- Flatten a `{1, T}`-block list starting at `off` into `(offset, isT)` entries. -/
def blockEntries : ℕ → List Bool → List (ℕ × Bool)
  | _, [] => []
  | off, false :: tl => (off, false) :: blockEntries (off + 1) tl
  | off, true :: tl => (off, true) :: blockEntries (off + 3) tl

private theorem blockEntries_realized {V : Type u} [Fintype V] [DecidableEq V]
    {Q : FinPoset V} : ∀ (pos : ℕ) (bs : List Bool),
    HasBlockChain Q pos bs → pos + tBlockSize bs ≤ Fintype.card V →
    ∀ p isT, (p, isT) ∈ blockEntries pos bs →
      (∀ dy ∈ blockDists0 isT p, RealizesDist Q dy ∧ ∀ q ∈ dy, q.1 < Fintype.card V)
  | _, [], _, _, _, _, hm => by cases hm
  | pos, false :: tl, hbc, hlen, p, isT, hm => by
    simp only [tBlockSize] at hlen
    rcases List.mem_cons.mp hm with heq | hmem
    · have hp : p = pos := congrArg Prod.fst heq
      have ht : isT = false := congrArg Prod.snd heq
      subst hp; subst ht
      intro dy hdy
      simp only [blockDists0, Bool.not_false, ite_true, List.mem_singleton] at hdy
      subst hdy
      refine ⟨realizesDist_of_hasUnitElem hbc.1, fun q hq => ?_⟩
      rw [List.mem_singleton.mp hq]; dsimp; omega
    · exact blockEntries_realized (pos + 1) tl hbc.2 (by omega) p isT hmem
  | pos, true :: tl, hbc, hlen, p, isT, hm => by
    simp only [tBlockSize] at hlen
    rcases List.mem_cons.mp hm with heq | hmem
    · have hp : p = pos := congrArg Prod.fst heq
      have ht : isT = true := congrArg Prod.snd heq
      subst hp; subst ht
      intro dy hdy
      refine ⟨realizesDist_of_hasTElems hbc.1 dy hdy, fun q hq => ?_⟩
      simp only [blockDists0, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_cons,
        List.not_mem_nil, or_false] at hdy
      rcases hdy with rfl | rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> (dsimp; omega))
    · exact blockEntries_realized (pos + 3) tl hbc.2 (by omega) p isT hmem

private theorem localPatterns0_bounds {a : ℕ} (ha : 2 ≤ a) :
    ∀ pat ∈ localPatterns0 a, ∀ dx ∈ pat, ∀ q ∈ dx, q.1 < a := by
  intro pat hpat dx hdx q hq
  unfold localPatterns0 at hpat
  by_cases ha2 : a = 2
  · subst ha2
    simp only [show (2 == 2) = true by decide, ite_true, List.mem_singleton] at hpat
    subst hpat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
    rcases hdx with rfl | rfl <;> (rw [List.mem_singleton.mp hq]; dsimp; omega)
  · by_cases ha3 : a = 3
    · subst ha3
      simp only [show (3 == 2) = false by decide, show (3 == 3) = true by decide,
        Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpat
      rcases hpat with rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
        rcases hdx with rfl | rfl | rfl <;> (rw [List.mem_singleton.mp hq]; dsimp; omega)
      · simp only [blockDists0, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_cons,
          List.not_mem_nil, or_false] at hdx
        rcases hdx with rfl | rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> (dsimp; omega))
    · simp only [beq_iff_eq, ha2, ha3, ite_false] at hpat
      set mid0 := (a - 1) / 2
      have hmid_lt : mid0 + 1 < a := by dsimp [mid0]; omega
      have hmem_t : ∀ L, L + 2 < a → ∀ dx' ∈ blockDists0 true L, ∀ q' ∈ dx', q'.1 < a := by
        intro L hL dx' hdx' q' hq'
        simp only [blockDists0, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_cons,
          List.not_mem_nil, or_false] at hdx'
        rcases hdx' with rfl | rfl | rfl <;>
          (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'; rcases hq' with rfl | rfl | rfl <;> (dsimp; omega))
      by_cases h4 : mid0 + 4 ≤ a
      · rw [if_pos h4] at hpat
        rcases List.mem_append.mp hpat with ht | hb
        · rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
          have hd' := List.mem_range.mp hd
          have hL : (if mid0 ≥ 2 then mid0 - 2 else 0) + d + 2 < a := by split_ifs at hd' ⊢ <;> omega
          exact hmem_t _ hL dx hdx q hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
            rcases hdx with rfl | rfl <;> (rw [List.mem_singleton.mp hq]; dsimp [mid0]; omega)
          · rcases List.mem_cons.mp hdx with rfl | hdx'
            · rw [List.mem_singleton.mp hq]; dsimp [mid0]; omega
            · exact hmem_t (mid0 + 1) (by omega) dx hdx' q hq
      · rw [if_neg h4] at hpat
        rcases List.mem_append.mp hpat with ht | hb
        · rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
          have hd' := List.mem_range.mp hd
          have hL : (if mid0 ≥ 2 then mid0 - 2 else 0) + d + 2 < a := by split_ifs at hd' ⊢ <;> omega
          exact hmem_t _ hL dx hdx q hq
        · rw [List.mem_singleton.mp hb] at hdx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdx
          rcases hdx with rfl | rfl <;> (rw [List.mem_singleton.mp hq]; dsimp [mid0]; omega)

private theorem bool_or_and_not_eq_false (a b c d : Bool)
    (h : ((a && !b) || (c && !d)) = false) :
    (a = false ∨ b = true) ∧ (c = false ∨ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at h ⊢

private theorem dpAvoidStack_invariant (rows : List (ℕ × List ℕ)) (lo hi : ℕ)
    (pat : List (List (ℕ × ℕ))) :
    ∀ (rem : ℕ) (st : List Bool), 1 ≤ st.length →
      (∀ (pos : ℕ) (bs : List Bool), rem ≤ pos → pos + tBlockSize bs = rem + st.length - 1 →
        st.getD (pos - rem) false = false →
        ∃ (p : ℕ) (isT : Bool),
          (p, isT) ∈ blockEntries pos bs ∧
          (blockDists0 isT p).any (patternHits rows lo hi pat) = true) →
      ∀ (pos : ℕ) (bs : List Bool), pos + tBlockSize bs = rem + st.length - 1 →
        (dpAvoidStack rows lo hi pat rem st).getD pos false = false →
        ∃ (p : ℕ) (isT : Bool),
          (p, isT) ∈ blockEntries pos bs ∧
          (blockDists0 isT p).any (patternHits rows lo hi pat) = true := by
  intro rem
  induction rem with
  | zero =>
    intro st _ hst pos bs htot hfalse
    simpa [dpAvoidStack] using hst pos bs (Nat.zero_le _) htot hfalse
  | succ r ih =>
    intro st hst_ne hst pos bs htot hfalse
    simp only [dpAvoidStack] at hfalse
    let d1 := st.headD false
    let d3 := match st with | _ :: _ :: x :: _ => x | _ => false
    let ok1 := d1 && !(patternHits rows lo hi pat [(r, 3)])
    let ok3 := d3 && !((blockDists0 true r).any (patternHits rows lo hi pat))
    let st' := (ok1 || ok3) :: st
    have hst'_ne : 1 ≤ st'.length := by simp [st']
    have hlen' : r + st'.length - 1 = (r + 1) + st.length - 1 := by simp [st']
    refine ih st' hst'_ne ?_ pos bs (by omega) hfalse
    intro p l hp htot' hf'
    by_cases hpr : p = r
    · subst p
      simp only [Nat.sub_self, List.getD_cons_zero, st', ok1, ok3] at hf'
      have hsplit : (d1 = false ∨ patternHits rows lo hi pat [(r, 3)] = true) ∧
          (d3 = false ∨ (blockDists0 true r).any (patternHits rows lo hi pat) = true) :=
        bool_or_and_not_eq_false _ _ _ _ hf'
      cases l with
      | nil =>
        simp only [tBlockSize, Nat.add_zero, st', List.length_cons] at htot'
        omega
      | cons blk tl =>
        cases blk with
        | false =>
          rcases hsplit.1 with hd1 | hhit1
          · have hget0 : st.getD ((r + 1) - (r + 1)) false = false := by
              rw [Nat.sub_self]
              dsimp only [d1] at hd1
              cases st with
              | nil => simp only [List.length_nil] at hst_ne; omega
              | cons h t => simpa using hd1
            simp only [tBlockSize] at htot'
            rcases hst (r + 1) tl le_rfl (by omega) hget0 with ⟨p', isT', hmem', hhit'⟩
            exact ⟨p', isT', List.mem_cons_of_mem _ hmem', hhit'⟩
          · refine ⟨r, false, List.mem_cons_self .., ?_⟩
            simpa [blockDists0] using hhit1
        | true =>
          rcases hsplit.2 with hd3 | hhit3
          · simp only [tBlockSize, st', List.length_cons] at htot'
            have hst3 : 3 ≤ st.length := by omega
            have hget2 : st.getD ((r + 3) - (r + 1)) false = false := by
              rw [show r + 3 - (r + 1) = 2 by omega]
              dsimp only [d3] at hd3
              rcases st with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
              · simp only [List.length_nil] at hst3; omega
              · simp only [List.length_cons, List.length_nil] at hst3; omega
              · simp only [List.length_cons, List.length_nil] at hst3; omega
              · simpa using hd3
            rcases hst (r + 3) tl (by omega) (by omega) hget2 with ⟨p', isT', hmem', hhit'⟩
            exact ⟨p', isT', List.mem_cons_of_mem _ hmem', hhit'⟩
          · exact ⟨r, true, List.mem_cons_self .., hhit3⟩
    · exact hst p l (by omega) (by omega) (by
        have hsub : p - r = (p - (r + 1)) + 1 := by omega
        dsimp only [st'] at hf'
        rw [hsub, List.getD_cons_succ] at hf'
        exact hf')

/-- Finite-range parallel-sum gap theorem ($2 \le a \le b \le 19$):
for all $P, Q \in \mathcal{T} \cup \{\text{chains}\}$, $\frac{8}{21} < \delta(P + Q)$. -/
theorem small_pair_parallelSum_gap {V₁ : Type u} {V₂ : Type v}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) {bs₁ bs₂ : List Bool}
    (hbc₁ : HasBlockChain P 0 bs₁) (hsz₁ : tBlockSize bs₁ = Fintype.card V₁)
    (hbc₂ : HasBlockChain Q 0 bs₂) (hsz₂ : tBlockSize bs₂ = Fintype.card V₂)
    (ha : 2 ≤ Fintype.card V₁) (hab : Fintype.card V₁ ≤ Fintype.card V₂)
    (hb : Fintype.card V₂ ≤ 19) :
    (8 : ℚ) / 21 < posetBalance (P.parallelSum Q) := by
  set a := Fintype.card V₁
  set b := Fintype.card V₂
  rcases exists_localPattern_realized hbc₁ hsz₁ ha with ⟨pat, hpat_mem, hpat_real⟩
  have hchk := checkSmallPair_all ha hab hb
  unfold checkSmallPair at hchk
  dsimp only at hchk
  rw [List.all_eq_true] at hchk
  have hdp := hchk pat hpat_mem
  rw [Bool.not_eq_true'] at hdp
  let denom := ((pascalTable 38).getD (a + b) []).getD a 0
  let lo := 8 * 9 * denom
  let hi := 13 * 9 * denom
  let rows := (List.range a).map fun i => (i, shufflePrefixRow (pascalTable 38) a b i)
  change (dpAvoidStack rows lo hi pat b [true]).headD false = false at hdp
  have hget0 : (dpAvoidStack rows lo hi pat b [true]).getD 0 false = false := by
    cases h : dpAvoidStack rows lo hi pat b [true] with
    | nil => rfl
    | cons hd tl => rw [h] at hdp; simpa using hdp
  have hinv := dpAvoidStack_invariant rows lo hi pat b [true] (by decide) (by
    intro pos bs hge htot hf
    have hpeq : pos = b := by simp at htot; omega
    subst pos
    simp at hf) 0 bs₂ (by simp [hsz₂]) hget0
  rcases hinv with ⟨p, isT, hmem_blk, hhit_any⟩
  rcases List.any_eq_true.mp hhit_any with ⟨dy, hdy_mem, hhit_dy⟩
  rcases List.any_eq_true.mp hhit_dy with ⟨dx, hdx_mem, hv_dec⟩
  dsimp only at hv_dec
  rw [decide_eq_true_eq] at hv_dec
  have hdy_real := blockEntries_realized 0 bs₂ hbc₂ (by omega) p isT hmem_blk dy hdy_mem
  have hdx_bounds := localPatterns0_bounds ha pat hpat_mem dx hdx_mem
  rcases nine_mul_pairBefore_eq_pairDistNum P Q (by omega) hdx_bounds hdy_real.2
    (hpat_real dx hdx_mem) hdy_real.1 with ⟨x, y, h9pb⟩
  change 9 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) =
    extCount P * extCount Q * pairDistNum rows dx dy at h9pb
  have hden_eq : denom = (a + b).choose a := pascalTable_getD_eq_choose (by omega)
  have hP_pos : 0 < extCount P := extCount_pos P
  have hQ_pos : 0 < extCount Q := extCount_pos Q
  have hext_eq : extCount (P.parallelSum Q) = denom * extCount P * extCount Q := by
    rw [hden_eq]; exact extCount_parallelSum P Q
  have hlo_nat : 8 * extCount (P.parallelSum Q) < 21 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) := by
    have hmul : extCount P * extCount Q * (8 * 9 * denom) <
        extCount P * extCount Q * (21 * pairDistNum rows dx dy) :=
      Nat.mul_lt_mul_of_pos_left hv_dec.1 (Nat.mul_pos hP_pos hQ_pos)
    have hlhs : extCount P * extCount Q * (8 * 9 * denom) = 9 * (8 * extCount (P.parallelSum Q)) := by
      rw [hext_eq]; ring
    have hrhs : extCount P * extCount Q * (21 * pairDistNum rows dx dy) =
        9 * (21 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y)) := by
      calc extCount P * extCount Q * (21 * pairDistNum rows dx dy)
          = 21 * (extCount P * extCount Q * pairDistNum rows dx dy) := by ring
        _ = 21 * (9 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y)) := by rw [← h9pb]
        _ = 9 * (21 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y)) := by ring
    rw [hlhs, hrhs] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hhi_nat : 21 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) < 13 * extCount (P.parallelSum Q) := by
    have hmul : extCount P * extCount Q * (21 * pairDistNum rows dx dy) <
        extCount P * extCount Q * (13 * 9 * denom) :=
      Nat.mul_lt_mul_of_pos_left hv_dec.2 (Nat.mul_pos hP_pos hQ_pos)
    have hlhs : extCount P * extCount Q * (21 * pairDistNum rows dx dy) =
        9 * (21 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y)) := by
      calc extCount P * extCount Q * (21 * pairDistNum rows dx dy)
          = 21 * (extCount P * extCount Q * pairDistNum rows dx dy) := by ring
        _ = 21 * (9 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y)) := by rw [← h9pb]
        _ = 9 * (21 * pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y)) := by ring
    have hrhs : extCount P * extCount Q * (13 * 9 * denom) = 9 * (13 * extCount (P.parallelSum Q)) := by
      rw [hext_eq]; ring
    rw [hlhs, hrhs] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hadd := pairBefore_add_pairBefore_of_ne (P.parallelSum Q) (Sum.inl_ne_inr (a := x) (b := y))
  have hlo2_nat : 8 * extCount (P.parallelSum Q) < 21 * pairBefore (P.parallelSum Q) (Sum.inr y) (Sum.inl x) := by
    omega
  have he_pos : (0 : ℚ) < (extCount (P.parallelSum Q) : ℚ) := Nat.cast_pos.mpr (extCount_pos _)
  have hbal : (8 : ℚ) / 21 < pairBalance (P.parallelSum Q) (Sum.inl x) (Sum.inr y) := by
    unfold pairBalance pairProb
    rw [lt_min_iff, div_lt_div_iff₀ (by norm_num) he_pos, div_lt_div_iff₀ (by norm_num) he_pos]
    constructor
    · exact_mod_cast (by linarith : 8 * extCount (P.parallelSum Q) < pairBefore (P.parallelSum Q) (Sum.inl x) (Sum.inr y) * 21)
    · exact_mod_cast (by linarith : 8 * extCount (P.parallelSum Q) < pairBefore (P.parallelSum Q) (Sum.inr y) (Sum.inl x) * 21)
  exact lt_of_lt_of_le hbal (le_posetBalance_of_incomp (P.parallelSum Q) ⟨Sum.inl_ne_inr, id, id⟩)

end SmallPairDP

end PosetBalance
