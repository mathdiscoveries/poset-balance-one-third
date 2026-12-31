/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PosetBalance.OneNeighborhood
public import PosetBalance.SeriesParallelGap
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic

/-!
# Contested-Upset Packing, Chordless Majority Cycles, and All-$n$ Fibonacci Posets

Pure-kernel formalization of contested-upset packing, chordless majority-cycle equivalence,
$3$-chain-cover $4$-cycle obstruction, and exact Fibonacci poset balance.
Generated and checked by AI systems.

1. **Theorem 12 (Hamming $1$-Ball & Contested-Upset Packing + Peczarski $1$-Slave Bound)**:
   - `hammingBall1` and `hamming_one_ball_packing_bound`: for any subset
     $M \subseteq (\mathrm{Fin}(k + 1) \to \mathrm{Bool})$ with pairwise disjoint Hamming $1$-balls,
     $(k + 2) \, |M| \le 2^{k + 1}$.
   - `directed_upset_packing_bound`: in $2^C$ ($|C| = k$), any family $\mathcal{F}$ of subsets of $C$
     with $\max(|A \setminus B|, |B \setminus A|) \ge 2$ for all distinct $A, B \in \mathcal{F}$ has
     pairwise disjoint downward $1$-balls and pairwise disjoint upward $1$-balls, forcing
     $(k + 2) \, |\mathcal{F}| \le 2^{k + 1}$.
   - `pairBefore_le_two_mul_of_slaveSet_card_le_one` and `one_slave_pair_balance_ge_one_third`:
     genuine linear-extension involution/3-cycle proof of Peczarski's $1$-slave lemma on any finite
     poset $P$, combined with `contestedMin` to prove `contested_upset_packing_theorem`.
2. **Theorems 13 and 14 (Chordless Dominance Cycles & Width-$3$ $4$-Cycle Obstruction)**, partial
   results towards Question 14 of Gupta (`arXiv:2607.23926v2`), which asks whether $\mathrm{D}(P)$ and
   $\mathrm{D}_{\mathrm{inc}}(P)$ have the same cycle spectrum for every finite poset $P$:
   - `majFull` ($\mathrm{D}(P)$) and `majInc` ($\mathrm{D}_{\mathrm{inc}}(P)$), comparable-edge chord
     shortcuts `majFull_trans_lt` and `lt_trans_majFull`.
   - `chordlessCycle_majInc_iff_majFull`: exact equivalence of chordless directed cycles between
     $\mathrm{D}_{\mathrm{inc}}(P)$ and $\mathrm{D}(P)$ for every finite poset $P$ and cycle length
     $k \ge 3$ (including the backward-induction cascade on comparable chords), plus
     `exists_directedCycle_majInc_iff_majFull`.
   - `no_four_cycle_majInc_of_three_chain_cover`: any poset covered by at most $3$ chains forbids
     directed $4$-cycles in $\mathrm{D}_{\mathrm{inc}}(P)$.
3. **Theorem 15 (All-$n$ Fibonacci Poset $F_n$ & Vajda–Lucas Identity)**:
   - Inductive proof for **all $n$ and $i$** (`2 * i + 2 ≤ n`) of the exact Vajda–Lucas identity
     $5 F_{i + 1} F_{n - 1 - i} = L_n - (-1)^{i + 1} L_{n - 2 - 2i}$ (`vajda_lucas_identity`) and
     strict interior inequality $F_{i + 1} F_{n - 1 - i} < F_{n - 1}$ for $1 \le i \le n - 3$.
   - Genuine finite poset `fibPoset n` on `Fin n` ($i <_{F_n} j \iff i + 2 \le j$), proving
     `extCount (fibPoset n) = Nat.fib (n + 1)` for all $n \ge 0$, exact adjacent `pairBefore` for
     all $i + 1 < n$, exact order-ideal count $|\mathcal{J}(F_n)| = 2n$ for all $n \ge 1$, and
     for all $n \ge 3$ the exact adjacent `pairBalance` formula (for $i + 1 < n$), boundary slave
     sets $S_{F_n}(0, 1) = \{2\}$ and $S_{F_n}(1, 0) = \varnothing$, and unique boundary extremality
     $\delta(F_n) = \frac{F_{n - 1}}{F_{n + 1}} \ge \frac{1}{3}$ ($\ge \frac{3}{8}$ for $n \ge 4$).
-/

@[expose] public section

namespace PosetBalance

open Finset

universe u

section HammingAndContestedPacking

/-- Flip coordinate `i` of a Boolean vector `x : Fin m → Bool`. -/
def flipBit {m : ℕ} (x : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  fun j => if j = i then !x j else x j

theorem flipBit_ne_self {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    flipBit x i ≠ x := by
  intro h
  have hi := congrFun h i
  simp [flipBit] at hi

theorem flipBit_injective {m : ℕ} (x : Fin m → Bool) :
    Function.Injective (flipBit x) := by
  intro i₁ i₂ h
  by_contra hne
  have hi := congrFun h i₁
  simp [flipBit, hne] at hi

/-- Closed Hamming $1$-ball around `x : Fin (k + 1) → Bool` of size $k + 2$. -/
def hammingBall1 (k : ℕ) (x : Fin (k + 1) → Bool) : Finset (Fin (k + 1) → Bool) :=
  insert x (Finset.univ.image (flipBit x))

theorem card_hammingBall1 (k : ℕ) (x : Fin (k + 1) → Bool) :
    (hammingBall1 k x).card = k + 2 := by
  unfold hammingBall1
  have hx_not : x ∉ Finset.univ.image (flipBit x) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact flipBit_ne_self x i hi
  rw [Finset.card_insert_of_notMem hx_not,
    Finset.card_image_of_injective _ (flipBit_injective x), Finset.card_univ, Fintype.card_fin]

/-- **Hamming $1$-Ball Disjointness Bound (`Theorem 12` Cube Form)**:
Every subset $M \subseteq (\mathrm{Fin}(k + 1) \to \mathrm{Bool})$ whose closed Hamming $1$-balls are
pairwise disjoint satisfies $(k + 2) \, |M| \le 2^{k + 1}$. -/
theorem hamming_one_ball_packing_bound (k : ℕ) (M : Finset (Fin (k + 1) → Bool))
    (hdisj : (M : Set (Fin (k + 1) → Bool)).PairwiseDisjoint (hammingBall1 k)) :
    (k + 2) * M.card ≤ 2 ^ (k + 1) := by
  have hcard_u : (M.biUnion (hammingBall1 k)).card = (k + 2) * M.card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ x ∈ M, (hammingBall1 k x).card = ∑ _x ∈ M, (k + 2) :=
      Finset.sum_congr rfl fun x _ => card_hammingBall1 k x
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle_univ : (M.biUnion (hammingBall1 k)).card ≤ Fintype.card (Fin (k + 1) → Bool) :=
    Finset.card_le_univ _
  have hcube : Fintype.card (Fin (k + 1) → Bool) = 2 ^ (k + 1) := by
    simp
  rw [hcard_u, hcube] at hle_univ
  exact hle_univ

/-- Downward $1$-ball $B^-(A) = \{A\} \cup \{A \setminus \{c\} : c \in A\}$. -/
def downBall1 {α : Type*} [DecidableEq α] (A : Finset α) : Finset (Finset α) :=
  insert A (A.image (fun c => A.erase c))

/-- Upward $1$-ball $B^+(C, A) = \{A\} \cup \{A \cup \{c\} : c \in C \setminus A\}$. -/
def upBall1 {α : Type*} [DecidableEq α] (C A : Finset α) : Finset (Finset α) :=
  insert A ((C \ A).image (fun c => insert c A))

theorem card_downBall1 {α : Type*} [DecidableEq α] (A : Finset α) :
    (downBall1 A).card = A.card + 1 := by
  unfold downBall1
  have hnot : A ∉ A.image (fun c => A.erase c) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, hc, heq⟩
    rw [← heq] at hc
    exact Finset.notMem_erase c A hc
  have hinj : Set.InjOn (fun c => A.erase c) (A : Set α) := by
    intro c₁ hc₁ c₂ hc₂ heq
    dsimp only at heq
    by_contra hne
    have hmem1 : c₁ ∈ A.erase c₂ := Finset.mem_erase.mpr ⟨hne, hc₁⟩
    rw [← heq] at hmem1
    exact Finset.notMem_erase c₁ A hmem1
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]

theorem card_upBall1 {α : Type*} [DecidableEq α] {C A : Finset α} (hsub : A ⊆ C) :
    (upBall1 C A).card = C.card - A.card + 1 := by
  unfold upBall1
  have hnot : A ∉ (C \ A).image (fun c => insert c A) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, hc, heq⟩
    have hcA : c ∈ insert c A := Finset.mem_insert_self c A
    rw [heq] at hcA
    exact (Finset.mem_sdiff.mp hc).2 hcA
  have hinj : Set.InjOn (fun c => insert c A) ((C \ A : Finset α) : Set α) := by
    intro c₁ hc₁ c₂ _ heq
    dsimp only at heq
    have hmem1 : c₁ ∈ insert c₁ A := Finset.mem_insert_self c₁ A
    rw [heq] at hmem1
    rcases Finset.mem_insert.mp hmem1 with rfl | hc₁A
    · rfl
    · exact False.elim ((Finset.mem_sdiff.mp hc₁).2 hc₁A)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

/-- **Directed Two-Ball Contested-Upset Packing Bound (`Theorem 12` Core)**:
In $2^C$, any family $\mathcal{F} \subseteq 2^C$ such that every pair of distinct $A, B \in \mathcal{F}$
satisfies $\max(|A \setminus B|, |B \setminus A|) \ge 2$ satisfies
$(|C| + 2) \, |\mathcal{F}| \le 2^{|C| + 1}$. -/
theorem directed_upset_packing_bound {α : Type*} [DecidableEq α]
    (C : Finset α) (F : Finset (Finset α))
    (hsub : ∀ A ∈ F, A ⊆ C)
    (hsep : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 2 ≤ max (A \ B).card (B \ A).card) :
    (C.card + 2) * F.card ≤ 2 ^ (C.card + 1) := by
  have hdisj_down : (F : Set (Finset α)).PairwiseDisjoint downBall1 := by
    intro A hA B hB hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro X hXA hXB
    have h2 := hsep A hA B hB hAB
    unfold downBall1 at hXA hXB
    rcases Finset.mem_insert.mp hXA with hXA_eq | hXA'
    · rw [hXA_eq] at hXB
      rcases Finset.mem_insert.mp hXB with hEq | hXB'
      · exact hAB hEq
      · rcases Finset.mem_image.mp hXB' with ⟨c, _, hEq⟩
        have hAB0 : A \ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
          rw [← hEq] at hzA
          exact hzB (Finset.mem_of_mem_erase hzA)
        have hBA1 : B \ A ⊆ {c} := by
          intro z hz
          rw [Finset.mem_singleton]
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
          rw [← hEq] at hzA
          by_contra hzc
          exact hzA (Finset.mem_erase.mpr ⟨hzc, hzB⟩)
        have hc1 : (A \ B).card = 0 := by rw [hAB0]; simp
        have hc2 : (B \ A).card ≤ 1 := le_trans (Finset.card_le_card hBA1) (by simp)
        omega
    · rcases Finset.mem_image.mp hXA' with ⟨c₁, _, hXA_eq⟩
      rw [← hXA_eq] at hXB
      rcases Finset.mem_insert.mp hXB with hEq | hXB'
      · have hBA0 : B \ A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
          rw [← hEq] at hzB
          exact hzA (Finset.mem_of_mem_erase hzB)
        have hAB1 : A \ B ⊆ {c₁} := by
          intro z hz
          rw [Finset.mem_singleton]
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
          rw [← hEq] at hzB
          by_contra hzc
          exact hzB (Finset.mem_erase.mpr ⟨hzc, hzA⟩)
        have hc1 : (B \ A).card = 0 := by rw [hBA0]; simp
        have hc2 : (A \ B).card ≤ 1 := le_trans (Finset.card_le_card hAB1) (by simp)
        omega
      · rcases Finset.mem_image.mp hXB' with ⟨c₂, _, hEq⟩
        -- Here `hEq : B.erase c₂ = A.erase c₁`:
        have hAB1 : A \ B ⊆ {c₁} := by
          intro z hz
          rw [Finset.mem_singleton]
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
          by_contra hzc
          have hzE : z ∈ A.erase c₁ := Finset.mem_erase.mpr ⟨hzc, hzA⟩
          rw [← hEq] at hzE
          exact hzB (Finset.mem_of_mem_erase hzE)
        have hBA1 : B \ A ⊆ {c₂} := by
          intro z hz
          rw [Finset.mem_singleton]
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
          by_contra hzc
          have hzE : z ∈ B.erase c₂ := Finset.mem_erase.mpr ⟨hzc, hzB⟩
          rw [hEq] at hzE
          exact hzA (Finset.mem_of_mem_erase hzE)
        have hc1 : (A \ B).card ≤ 1 := le_trans (Finset.card_le_card hAB1) (by simp)
        have hc2 : (B \ A).card ≤ 1 := le_trans (Finset.card_le_card hBA1) (by simp)
        omega
  have hdisj_up : (F : Set (Finset α)).PairwiseDisjoint (upBall1 C) := by
    intro A hA B hB hAB
    rw [Function.onFun, Finset.disjoint_left]
    intro X hXA hXB
    have h2 := hsep A hA B hB hAB
    unfold upBall1 at hXA hXB
    rcases Finset.mem_insert.mp hXA with hXA_eq | hXA'
    · rw [hXA_eq] at hXB
      rcases Finset.mem_insert.mp hXB with hEq | hXB'
      · exact hAB hEq
      · rcases Finset.mem_image.mp hXB' with ⟨c, _, hEq⟩
        have hBA0 : B \ A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
          rw [← hEq] at hzA
          exact hzA (Finset.mem_insert_of_mem hzB)
        have hAB1 : A \ B ⊆ {c} := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
          rw [← hEq] at hzA
          rcases Finset.mem_insert.mp hzA with rfl | hzB'
          · exact Finset.mem_singleton_self _
          · exact False.elim (hzB hzB')
        have hc1 : (B \ A).card = 0 := by rw [hBA0]; simp
        have hc2 : (A \ B).card ≤ 1 := le_trans (Finset.card_le_card hAB1) (by simp)
        omega
    · rcases Finset.mem_image.mp hXA' with ⟨c₁, _, hXA_eq⟩
      rw [← hXA_eq] at hXB
      rcases Finset.mem_insert.mp hXB with hEq | hXB'
      · have hAB0 : A \ B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
          rw [← hEq] at hzB
          exact hzB (Finset.mem_insert_of_mem hzA)
        have hBA1 : B \ A ⊆ {c₁} := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
          rw [← hEq] at hzB
          rcases Finset.mem_insert.mp hzB with rfl | hzA'
          · exact Finset.mem_singleton_self _
          · exact False.elim (hzA hzA')
        have hc1 : (A \ B).card = 0 := by rw [hAB0]; simp
        have hc2 : (B \ A).card ≤ 1 := le_trans (Finset.card_le_card hBA1) (by simp)
        omega
      · rcases Finset.mem_image.mp hXB' with ⟨c₂, _, hEq⟩
        -- Here `hEq : insert c₂ B = insert c₁ A`:
        have hAB1 : A \ B ⊆ {c₂} := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
          have hzI : z ∈ insert c₁ A := Finset.mem_insert_of_mem hzA
          rw [← hEq] at hzI
          rcases Finset.mem_insert.mp hzI with rfl | hzB'
          · exact Finset.mem_singleton_self _
          · exact False.elim (hzB hzB')
        have hBA1 : B \ A ⊆ {c₁} := by
          intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
          have hzI : z ∈ insert c₂ B := Finset.mem_insert_of_mem hzB
          rw [hEq] at hzI
          rcases Finset.mem_insert.mp hzI with rfl | hzA'
          · exact Finset.mem_singleton_self _
          · exact False.elim (hzA hzA')
        have hc1 : (A \ B).card ≤ 1 := le_trans (Finset.card_le_card hAB1) (by simp)
        have hc2 : (B \ A).card ≤ 1 := le_trans (Finset.card_le_card hBA1) (by simp)
        omega
  have hsub_down : F.biUnion downBall1 ⊆ C.powerset := by
    intro X hX
    rcases Finset.mem_biUnion.mp hX with ⟨A, hAF, hXA⟩
    rw [Finset.mem_powerset]
    rcases Finset.mem_insert.mp hXA with hXA_eq | hXA'
    · rw [hXA_eq]; exact hsub A hAF
    · rcases Finset.mem_image.mp hXA' with ⟨c, _, hXA_eq⟩
      rw [← hXA_eq]
      exact Finset.Subset.trans (Finset.erase_subset c A) (hsub A hAF)
  have hsub_up : F.biUnion (upBall1 C) ⊆ C.powerset := by
    intro X hX
    rcases Finset.mem_biUnion.mp hX with ⟨A, hAF, hXA⟩
    rw [Finset.mem_powerset]
    rcases Finset.mem_insert.mp hXA with hXA_eq | hXA'
    · rw [hXA_eq]; exact hsub A hAF
    · rcases Finset.mem_image.mp hXA' with ⟨c, hc, hXA_eq⟩
      rw [← hXA_eq]
      exact Finset.insert_subset (Finset.mem_sdiff.mp hc).1 (hsub A hAF)
  have hle1 : ∑ A ∈ F, (downBall1 A).card ≤ 2 ^ C.card := by
    rw [← Finset.card_biUnion hdisj_down, ← Finset.card_powerset C]
    exact Finset.card_le_card hsub_down
  have hle2 : ∑ A ∈ F, (upBall1 C A).card ≤ 2 ^ C.card := by
    rw [← Finset.card_biUnion hdisj_up, ← Finset.card_powerset C]
    exact Finset.card_le_card hsub_up
  have hsum_eq : ∑ A ∈ F, (downBall1 A).card + ∑ A ∈ F, (upBall1 C A).card =
      (C.card + 2) * F.card := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ A ∈ F, (downBall1 A).card + (upBall1 C A).card = C.card + 2 := by
      intro A hAF
      have hcard_le : A.card ≤ C.card := Finset.card_le_card (hsub A hAF)
      rw [card_downBall1, card_upBall1 (hsub A hAF)]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpow : 2 ^ C.card + 2 ^ C.card = 2 ^ (C.card + 1) := by
    rw [pow_succ]
    ring
  omega

section PeczarskiOneSlave

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Order-reversing involution `i ↦ n - 1 - i` on `Fin n`. -/
def revFinEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by ext; dsimp only; omega
  right_inv i := by ext; dsimp only; omega

theorem pairBefore_dual (P : FinPoset V) (x y : V) :
    pairBefore P.dual x y = pairBefore P y x := by
  unfold pairBefore
  refine Finset.card_bij
    (fun σ _ => σ.trans (revFinEquiv (Fintype.card V)))
    (fun σ hσ => by
      rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hlt⟩
      have hσ_le := mem_linearExtensions.mp hσ_mem
      refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr fun a b hab => ?_, ?_⟩
      · have hba : (σ b).val < (σ a).val := hσ_le b a hab
        have ha_lt := (σ a).isLt
        change Fintype.card V - 1 - (σ a).val < Fintype.card V - 1 - (σ b).val
        omega
      · have hxy : (σ x).val < (σ y).val := hlt
        have hy_lt := (σ y).isLt
        change Fintype.card V - 1 - (σ y).val < Fintype.card V - 1 - (σ x).val
        omega)
    (fun σ₁ _ σ₂ _ heq => by
      ext v
      have h := congrArg (fun τ => (revFinEquiv (Fintype.card V)) (τ v)) heq
      have h1 : (revFinEquiv (Fintype.card V)) ((revFinEquiv (Fintype.card V)) (σ₁ v)) = σ₁ v :=
        (revFinEquiv (Fintype.card V)).left_inv (σ₁ v)
      have h2 : (revFinEquiv (Fintype.card V)) ((revFinEquiv (Fintype.card V)) (σ₂ v)) = σ₂ v :=
        (revFinEquiv (Fintype.card V)).left_inv (σ₂ v)
      change (revFinEquiv (Fintype.card V)) ((revFinEquiv (Fintype.card V)) (σ₁ v)) =
        (revFinEquiv (Fintype.card V)) ((revFinEquiv (Fintype.card V)) (σ₂ v)) at h
      rw [h1, h2] at h
      exact congrArg Fin.val h)
    (fun τ hτ => by
      rcases Finset.mem_filter.mp hτ with ⟨hτ_mem, hlt⟩
      have hτ_le := mem_linearExtensions.mp hτ_mem
      refine ⟨τ.trans (revFinEquiv (Fintype.card V)), Finset.mem_filter.mpr
        ⟨mem_linearExtensions.mpr fun a b hab => ?_, ?_⟩, ?_⟩
      · have hba : (τ b).val < (τ a).val := hτ_le b a hab
        have ha_lt := (τ a).isLt
        change Fintype.card V - 1 - (τ a).val < Fintype.card V - 1 - (τ b).val
        omega
      · have hyx : (τ y).val < (τ x).val := hlt
        have hx_lt := (τ x).isLt
        change Fintype.card V - 1 - (τ x).val < Fintype.card V - 1 - (τ y).val
        omega
      · ext v
        have h1 : (revFinEquiv (Fintype.card V)) ((revFinEquiv (Fintype.card V)) (τ v)) = τ v :=
          (revFinEquiv (Fintype.card V)).left_inv (τ v)
        exact congrArg Fin.val h1)

/-- `Bool` test for Peczarski's directed slave set
$S_P(x, y) = (U_P(x) \setminus U_P(y)) \cup (D_P(y) \setminus D_P(x))$. -/
def isSlaveBool (P : FinPoset V) (x y z : V) : Bool :=
  (decide (P.lt x z) && !decide (P.lt y z)) ||
  (decide (P.lt z y) && !decide (P.lt z x))

/-- Directed slave set $S_P(x, y) = (U_P(x) \setminus U_P(y)) \cup (D_P(y) \setminus D_P(x))$. -/
def slaveSet (P : FinPoset V) (x y : V) : Finset V :=
  Finset.univ.filter (fun z => isSlaveBool P x y z = true)

omit [DecidableEq V] in
theorem mem_slaveSet_iff (P : FinPoset V) (x y z : V) :
    z ∈ slaveSet P x y ↔ (P.lt x z ∧ ¬ P.lt y z) ∨ (P.lt z y ∧ ¬ P.lt z x) := by
  simp only [slaveSet, isSlaveBool, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]

omit [DecidableEq V] in
theorem slaveSet_dual (P : FinPoset V) (x y : V) :
    slaveSet P.dual y x = slaveSet P x y := by
  ext z
  rw [mem_slaveSet_iff, mem_slaveSet_iff]
  simp only [FinPoset.dual_lt]
  exact Or.comm

/-- Swapping `x` and `y` in a linear extension `σ` with `σ x < σ y` preserves `IsLinearExtension P`
whenever no element of `slaveSet P x y` lies strictly between `σ x` and `σ y`. -/
theorem swap_isLinearExtension_of_no_slave_between (P : FinPoset V) {x y : V}
    (hinc : P.incomp x y) {σ : V ≃ Fin (Fintype.card V)} (hσ : IsLinearExtension P σ)
    (hxy : σ x < σ y)
    (hno : ∀ z : V, σ x < σ z → σ z < σ y →
      ¬ ((P.lt x z ∧ ¬ P.lt y z) ∨ (P.lt z y ∧ ¬ P.lt z x))) :
    IsLinearExtension P ((Equiv.swap x y).trans σ) := by
  intro a b hab
  change σ (Equiv.swap x y a) < σ (Equiv.swap x y b)
  by_cases hax : a = x
  · subst hax
    have hby : b ≠ y := fun h => hinc.2.1 (h ▸ hab)
    have hbx : b ≠ a := fun h => P.lt_irrefl a (h ▸ hab)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbx hby]
    by_contra hnot
    have hby_le : σ b ≤ σ y := le_of_not_gt hnot
    have hby_lt : σ b < σ y := lt_of_le_of_ne hby_le fun h => hby (σ.injective h)
    have hab_lt : σ a < σ b := hσ a b hab
    have hyb : ¬ P.lt y b := fun hyb => lt_asymm hby_lt (hσ y b hyb)
    exact hno b hab_lt hby_lt (Or.inl ⟨hab, hyb⟩)
  · by_cases hay : a = y
    · subst hay
      have hbx : b ≠ x := fun h => hinc.2.2 (h ▸ hab)
      have hby : b ≠ a := fun h => P.lt_irrefl a (h ▸ hab)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbx hby]
      exact lt_trans hxy (hσ a b hab)
    · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
      by_cases hbx : b = x
      · subst hbx
        rw [Equiv.swap_apply_left]
        exact lt_trans (hσ a b hab) hxy
      · by_cases hby : b = y
        · subst hby
          rw [Equiv.swap_apply_right]
          by_contra hnot
          have hxa_le : σ x ≤ σ a := le_of_not_gt hnot
          have hxa_lt : σ x < σ a := lt_of_le_of_ne hxa_le fun h => hax (σ.injective h.symm)
          have hab_lt : σ a < σ b := hσ a b hab
          have hxa : ¬ P.lt a x := fun hax' => lt_asymm hxa_lt (hσ a x hax')
          exact hno a hxa_lt hab_lt (Or.inr ⟨hab, hxa⟩)
        · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
          exact hσ a b hab

/-- 3-cycle `(x, s, y) ↦ (s, y, x)` (`π y = x, π x = s, π s = y`) preserves `IsLinearExtension P`
when `slaveSet P x y ⊆ {s}`, `P.lt x s`, and `σ x < σ s < σ y`. -/
theorem threeCycle_isLinearExtension_of_upper_slave (P : FinPoset V) {x y s : V}
    (hinc : P.incomp x y) (hxs : P.lt x s)
    (honly : ∀ z : V, z ≠ s → ¬ ((P.lt x z ∧ ¬ P.lt y z) ∨ (P.lt z y ∧ ¬ P.lt z x)))
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsLinearExtension P σ)
    (hxs_lt : σ x < σ s) (hsy_lt : σ s < σ y) :
    IsLinearExtension P (((Equiv.swap x s).trans (Equiv.swap x y)).trans σ) := by
  have hxy_ne : x ≠ y := hinc.1
  have hxs_ne : x ≠ s := P.ne_of_lt hxs
  have hsy_ne : s ≠ y := fun h => hinc.2.1 (h ▸ hxs)
  let π := (Equiv.swap x s).trans (Equiv.swap x y)
  have hπx : π x = s := by
    change Equiv.swap x y (Equiv.swap x s x) = s
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxs_ne.symm hsy_ne]
  have hπy : π y = x := by
    change Equiv.swap x y (Equiv.swap x s y) = x
    rw [Equiv.swap_apply_of_ne_of_ne hxy_ne.symm hsy_ne.symm, Equiv.swap_apply_right]
  have hπs : π s = y := by
    change Equiv.swap x y (Equiv.swap x s s) = y
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hπo : ∀ w : V, w ≠ x → w ≠ y → w ≠ s → π w = w := by
    intro w hwx hwy hws
    change Equiv.swap x y (Equiv.swap x s w) = w
    rw [Equiv.swap_apply_of_ne_of_ne hwx hws, Equiv.swap_apply_of_ne_of_ne hwx hwy]
  -- Helper: any `w ∉ {x, y, s}` with `P.lt x w` must satisfy `σ y < σ w`:
  have hxw_after_y : ∀ w : V, w ≠ x → w ≠ y → w ≠ s → P.lt x w → σ y < σ w := by
    intro w _ hwy hws hxw
    by_contra hnot
    have hwy_lt : σ w < σ y := lt_of_le_of_ne (le_of_not_gt hnot) fun h => hwy (σ.injective h)
    have hyw : ¬ P.lt y w := fun hyw => lt_asymm hwy_lt (hσ y w hyw)
    exact honly w hws (Or.inl ⟨hxw, hyw⟩)
  intro a b hab
  change σ (π a) < σ (π b)
  by_cases hax : a = x
  · subst hax
    rw [hπx]
    by_cases hbx : b = a
    · exact False.elim (P.lt_irrefl a (hbx ▸ hab))
    · by_cases hby : b = y
      · exact False.elim (hinc.2.1 (hby ▸ hab))
      · by_cases hbs : b = s
        · subst hbs; rw [hπs]; exact hsy_lt
        · rw [hπo b hbx hby hbs]
          exact lt_trans hsy_lt (hxw_after_y b hbx hby hbs hab)
  · by_cases hay : a = y
    · subst hay
      rw [hπy]
      by_cases hbx : b = x
      · exact False.elim (hinc.2.2 (hbx ▸ hab))
      · by_cases hby : b = a
        · exact False.elim (P.lt_irrefl a (hby ▸ hab))
        · by_cases hbs : b = s
          · subst hbs
            exact False.elim (lt_asymm hsy_lt (hσ a b hab))
          · rw [hπo b hbx hby hbs]
            exact lt_trans (lt_trans hxs_lt hsy_lt) (hσ a b hab)
    · by_cases has : a = s
      · subst has
        rw [hπs]
        by_cases hbx : b = x
        · subst hbx
          exact False.elim (lt_asymm hxs_lt (hσ a b hab))
        · by_cases hby : b = y
          · exact False.elim (hinc.2.1 (P.lt_trans hxs (hby ▸ hab)))
          · by_cases hbs : b = a
            · exact False.elim (P.lt_irrefl a (hbs ▸ hab))
            · rw [hπo b hbx hby hbs]
              exact hxw_after_y b hbx hby hbs (P.lt_trans hxs hab)
      · rw [hπo a hax hay has]
        by_cases hbx : b = x
        · subst hbx; rw [hπx]; exact lt_trans (hσ a b hab) hxs_lt
        · by_cases hby : b = y
          · subst hby; rw [hπy]
            by_contra hnot
            have hxa_lt : σ x < σ a :=
              lt_of_le_of_ne (le_of_not_gt hnot) fun h => hax (σ.injective h.symm)
            have hax_lt : ¬ P.lt a x := fun h' => lt_asymm hxa_lt (hσ a x h')
            exact honly a has (Or.inr ⟨hab, hax_lt⟩)
          · by_cases hbs : b = s
            · subst hbs; rw [hπs]; exact lt_trans (hσ a b hab) hsy_lt
            · rw [hπo b hbx hby hbs]; exact hσ a b hab

theorem pairBefore_le_of_slaveSet_empty (P : FinPoset V) {x y : V}
    (hinc : P.incomp x y) (hempty : slaveSet P x y = ∅) :
    pairBefore P x y ≤ pairBefore P y x := by
  unfold pairBefore
  refine Finset.card_le_card_of_injOn
    (fun σ => (Equiv.swap x y).trans σ)
    (fun σ hσ => by
      rw [Finset.mem_coe, Finset.mem_filter] at hσ ⊢
      refine ⟨mem_linearExtensions.mpr
        (swap_isLinearExtension_of_no_slave_between P hinc (mem_linearExtensions.mp hσ.1) hσ.2
          fun z _ _ hmem => by
            have hz : z ∈ slaveSet P x y := (mem_slaveSet_iff P x y z).mpr hmem
            rw [hempty] at hz
            exact Finset.notMem_empty z hz), ?_⟩
      change σ (Equiv.swap x y y) < σ (Equiv.swap x y x)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hσ.2)
    (fun σ₁ _ σ₂ _ heq => by
      ext v
      have h := congrArg (fun τ => τ (Equiv.swap x y v)) heq
      simpa using (congrArg Fin.val h))

theorem pairBefore_le_two_mul_of_upper_slave (P : FinPoset V) {x y s : V}
    (hinc : P.incomp x y) (hxs : P.lt x s)
    (hsub : slaveSet P x y ⊆ {s}) :
    pairBefore P x y ≤ 2 * pairBefore P y x := by
  let Exy := (linearExtensions P).filter (fun σ => σ x < σ y)
  let Eyx := (linearExtensions P).filter (fun σ => σ y < σ x)
  let E₁ := Exy.filter (fun σ => σ y < σ s)
  let E₂ := Exy.filter (fun σ => ¬ σ y < σ s)
  have hsplit : Exy.card = E₁.card + E₂.card := by
    have hu : Exy = E₁ ∪ E₂ := by
      ext σ; simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
      by_cases h : σ y < σ s <;> simp [h]
    have hd : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hu, Finset.card_union_of_disjoint hd]
  have honly : ∀ z : V, z ≠ s → ¬ ((P.lt x z ∧ ¬ P.lt y z) ∨ (P.lt z y ∧ ¬ P.lt z x)) := by
    intro z hzs hmem
    have hz : z ∈ slaveSet P x y := (mem_slaveSet_iff P x y z).mpr hmem
    exact hzs (Finset.mem_singleton.mp (hsub hz))
  have hle1 : E₁.card ≤ Eyx.card := by
    refine Finset.card_le_card_of_injOn
      (fun σ => (Equiv.swap x y).trans σ)
      (fun σ hσ => by
        rw [Finset.mem_coe] at hσ ⊢
        rcases Finset.mem_filter.mp hσ with ⟨hσ_xy, hys⟩
        rcases Finset.mem_filter.mp hσ_xy with ⟨hσ_mem, hxy⟩
        refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
          (swap_isLinearExtension_of_no_slave_between P hinc (mem_linearExtensions.mp hσ_mem) hxy
            fun z _ hzy hmem => honly z (fun hzs => lt_asymm hzy (hzs ▸ hys)) hmem), ?_⟩
        change σ (Equiv.swap x y y) < σ (Equiv.swap x y x)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact hxy)
      (fun σ₁ _ σ₂ _ heq => by
        ext v
        have h := congrArg (fun τ => τ (Equiv.swap x y v)) heq
        simpa using (congrArg Fin.val h))
  have hle2 : E₂.card ≤ Eyx.card := by
    let π := (Equiv.swap x s).trans (Equiv.swap x y)
    have hxy_ne : x ≠ y := hinc.1
    have hxs_ne : x ≠ s := P.ne_of_lt hxs
    have hsy_ne : s ≠ y := fun h => hinc.2.1 (h ▸ hxs)
    refine Finset.card_le_card_of_injOn
      (fun σ => π.trans σ)
      (fun σ hσ => by
        rw [Finset.mem_coe] at hσ ⊢
        rcases Finset.mem_filter.mp hσ with ⟨hσ_xy, hnot_ys⟩
        rcases Finset.mem_filter.mp hσ_xy with ⟨hσ_mem, hxy⟩
        have hσ_le := mem_linearExtensions.mp hσ_mem
        have hxs_lt : σ x < σ s := hσ_le x s hxs
        have hsy_lt : σ s < σ y :=
          lt_of_le_of_ne (le_of_not_gt hnot_ys) fun h => hsy_ne (σ.injective h)
        refine Finset.mem_filter.mpr ⟨mem_linearExtensions.mpr
          (threeCycle_isLinearExtension_of_upper_slave P hinc hxs honly hσ_le hxs_lt hsy_lt), ?_⟩
        change σ (Equiv.swap x y (Equiv.swap x s y)) < σ (Equiv.swap x y (Equiv.swap x s x))
        rw [Equiv.swap_apply_of_ne_of_ne hxy_ne.symm hsy_ne.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxs_ne.symm hsy_ne]
        exact hxs_lt)
      (fun σ₁ _ σ₂ _ heq => by
        ext v
        have h := congrArg (fun τ => τ (π.symm v)) heq
        simpa [π] using (congrArg Fin.val h))
  change Exy.card ≤ 2 * Eyx.card
  omega

/-- **Peczarski's One-Way $1$-Slave Inequality**:
Whenever $x \parallel_P y$ and $|S_P(x, y)| \le 1$, $\#(x \prec y) \le 2 \cdot \#(y \prec x)$. -/
theorem pairBefore_le_two_mul_of_slaveSet_card_le_one (P : FinPoset V) {x y : V}
    (hinc : P.incomp x y) (hcard : (slaveSet P x y).card ≤ 1) :
    pairBefore P x y ≤ 2 * pairBefore P y x := by
  rcases Nat.eq_zero_or_pos (slaveSet P x y).card with h0 | hpos
  · have hle := pairBefore_le_of_slaveSet_empty P hinc (Finset.card_eq_zero.mp h0)
    omega
  · have h1 : (slaveSet P x y).card = 1 := by omega
    rcases Finset.card_eq_one.mp h1 with ⟨s, hs_eq⟩
    have hs_mem : s ∈ slaveSet P x y := hs_eq ▸ Finset.mem_singleton_self s
    rcases (mem_slaveSet_iff P x y s).mp hs_mem with ⟨hxs, _⟩ | ⟨hsy, _⟩
    · exact pairBefore_le_two_mul_of_upper_slave P hinc hxs (le_of_eq hs_eq)
    · have hdual_inc : P.dual.incomp y x := ⟨hinc.1.symm, hinc.2.1, hinc.2.2⟩
      have hdual_sub : slaveSet P.dual y x ⊆ {s} := by
        rw [slaveSet_dual, hs_eq]
      have hbound := pairBefore_le_two_mul_of_upper_slave P.dual hdual_inc hsy hdual_sub
      rw [pairBefore_dual, pairBefore_dual] at hbound
      exact hbound

/-- **Peczarski's $1$-Slave $\frac{1}{3}$ Pair-Balance Bound (`Order` 23, 2006)**:
If $x \parallel_P y$ has at most $1$ slave in its majority direction (in particular, whenever
$|S_P(x, y)| \le 1$ and $|S_P(y, x)| \le 1$), then $\delta(P; x, y) \ge \frac{1}{3}$. -/
theorem one_slave_pair_balance_ge_one_third (P : FinPoset V) {x y : V}
    (hinc : P.incomp x y)
    (hs_xy : (slaveSet P x y).card ≤ 1) (hs_yx : (slaveSet P y x).card ≤ 1) :
    (1 : ℚ) / 3 ≤ pairBalance P x y := by
  rw [pairBalance_ge_one_third_iff]
  have hsum := pairBefore_add_pairBefore_of_ne P hinc.1
  have h1 := pairBefore_le_two_mul_of_slaveSet_card_le_one P hinc hs_xy
  have h2 := pairBefore_le_two_mul_of_slaveSet_card_le_one P (P.incomp_symm hinc) hs_yx
  omega

/-- Contested upper set $C_{\min}(P)$ of $\min(P)$: elements strictly above some minimal element
and not strictly above every minimal element of $P$. -/
def contestedMin (P : FinPoset V) : Finset V :=
  Finset.univ.filter (fun z =>
    (minElems P).biUnion (upperSet P) ≠ ∅ ∧
    decide (∃ x ∈ minElems P, P.lt x z) &&
    decide (∃ y ∈ minElems P, ¬ P.lt y z))

theorem mem_contestedMin_iff (P : FinPoset V) (z : V) :
    z ∈ contestedMin P ↔
      (∃ x ∈ minElems P, P.lt x z) ∧ (∃ y ∈ minElems P, ¬ P.lt y z) := by
  simp only [contestedMin, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨⟨x, hx, hxz⟩, h2⟩
    refine ⟨?_, ⟨x, hx, hxz⟩, h2⟩
    intro hempty
    have hz : z ∈ (minElems P).biUnion (upperSet P) :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩⟩
    rw [hempty] at hz
    exact Finset.notMem_empty z hz

/-- **Theorem 12 (Contested-Upset Packing Theorem on Finite Posets)**:
Let $k = |C_{\min}(P)|$. If $(k + 2) \, |\min(P)| > 2^{k + 1}$ (equivalently
$|\min(P)| > \lfloor 2^{k + 1} / (k + 2) \rfloor$), then $P$ contains two incomparable minimal
elements $x, y \in \min(P)$ with $|S_P(x, y)| \le 1$, $|S_P(y, x)| \le 1$, and
$\delta(P; x, y) \ge \frac{1}{3}$ (whence $\delta(P) \ge \frac{1}{3}$). -/
theorem contested_upset_packing_theorem (P : FinPoset V)
    (hpack : 2 ^ ((contestedMin P).card + 1) < ((contestedMin P).card + 2) * (minElems P).card) :
    ∃ x ∈ minElems P, ∃ y ∈ minElems P,
      P.incomp x y ∧ (slaveSet P x y).card ≤ 1 ∧ (slaveSet P y x).card ≤ 1 ∧
      (1 : ℚ) / 3 ≤ pairBalance P x y ∧ (1 : ℚ) / 3 ≤ posetBalance P := by
  let C := contestedMin P
  let A (x : V) : Finset V := upperSet P x ∩ C
  have hmin_incomp : ∀ x ∈ minElems P, ∀ y ∈ minElems P, x ≠ y → P.incomp x y := by
    intro x hx y hy hne
    exact ⟨hne, (Finset.mem_filter.mp hy).2 x, (Finset.mem_filter.mp hx).2 y⟩
  have hslave_eq : ∀ x ∈ minElems P, ∀ y ∈ minElems P,
      slaveSet P x y = A x \ A y := by
    intro x hx y hy
    have hmin_y := (Finset.mem_filter.mp hy).2
    ext z
    rw [mem_slaveSet_iff, Finset.mem_sdiff]
    simp only [A, C, Finset.mem_inter, upperSet, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_contestedMin_iff]
    constructor
    · rintro (⟨hxz, hyz⟩ | ⟨hzy, _⟩)
      · exact ⟨⟨hxz, ⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩, fun h => hyz h.1⟩
      · exact False.elim (hmin_y z hzy)
    · rintro ⟨⟨hxz, hcont⟩, hnot⟩
      exact Or.inl ⟨hxz, fun hyz => hnot ⟨hyz, hcont⟩⟩
  -- Check whether `A` is injective on `minElems P`:
  by_cases hinj : Set.InjOn A (minElems P : Set V)
  · -- All `A x` are distinct, so `((minElems P).image A).card = (minElems P).card`!
    let F := (minElems P).image A
    have hF_card : F.card = (minElems P).card := Finset.card_image_of_injOn hinj
    have hF_sub : ∀ S ∈ F, S ⊆ C := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
      exact Finset.inter_subset_right
    have hexists_pair : ∃ x ∈ minElems P, ∃ y ∈ minElems P, x ≠ y ∧
        max (A x \ A y).card (A y \ A x).card ≤ 1 := by
      by_contra hnone
      have hsep : ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → 2 ≤ max (S₁ \ S₂).card (S₂ \ S₁).card := by
        intro S₁ hS₁ S₂ hS₂ hneS
        rcases Finset.mem_image.mp hS₁ with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hS₂ with ⟨y, hy, rfl⟩
        have hxy_ne : x ≠ y := fun h => hneS (congrArg A h)
        by_contra hlt2
        exact hnone ⟨x, hx, y, hy, hxy_ne, by omega⟩
      have hbound := directed_upset_packing_bound C F hF_sub hsep
      rw [hF_card] at hbound
      dsimp [C] at hbound
      omega
    rcases hexists_pair with ⟨x, hx, y, hy, hne, hmax⟩
    have hinc := hmin_incomp x hx y hy hne
    have hs1 : (slaveSet P x y).card ≤ 1 := by
      rw [hslave_eq x hx y hy]
      exact le_trans (le_max_left _ _) hmax
    have hs2 : (slaveSet P y x).card ≤ 1 := by
      rw [hslave_eq y hy x hx]
      exact le_trans (le_max_right _ _) hmax
    have hbal := one_slave_pair_balance_ge_one_third P hinc hs1 hs2
    exact ⟨x, hx, y, hy, hinc, hs1, hs2, hbal, le_trans hbal (le_posetBalance_of_incomp P hinc)⟩
  · -- Not `InjOn A (minElems P)`: there exist distinct `x, y ∈ minElems P` with `A x = A y` (twins)!
    unfold Set.InjOn at hinj
    have hexists_twins : ∃ x ∈ minElems P, ∃ y ∈ minElems P, x ≠ y ∧ A x = A y := by
      by_contra hno
      apply hinj
      intro x hx y hy hEq
      by_contra hne
      exact hno ⟨x, hx, y, hy, hne, hEq⟩
    rcases hexists_twins with ⟨x, hx, y, hy, hne, hEq⟩
    have hinc := hmin_incomp x hx y hy hne
    have hs1 : (slaveSet P x y).card ≤ 1 := by
      rw [hslave_eq x hx y hy, hEq, Finset.sdiff_self]; simp
    have hs2 : (slaveSet P y x).card ≤ 1 := by
      rw [hslave_eq y hy x hx, hEq, Finset.sdiff_self]; simp
    have hbal := one_slave_pair_balance_ge_one_third P hinc hs1 hs2
    exact ⟨x, hx, y, hy, hinc, hs1, hs2, hbal, le_trans hbal (le_posetBalance_of_incomp P hinc)⟩

end PeczarskiOneSlave

end HammingAndContestedPacking

section GuptaDominanceCycles

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Full majority dominance digraph $\mathrm{D}(P)$: $x \to y \iff x \ne y \land \mathbb{P}[x \prec y] > \frac{1}{2}$. -/
def majFull (P : FinPoset V) (x y : V) : Prop :=
  x ≠ y ∧ extCount P < 2 * pairBefore P x y

/-- Incomparability-restricted majority digraph $\mathrm{D}_{\mathrm{inc}}(P)$:
$x \to y \iff x \parallel_P y \land \mathbb{P}[x \prec y] > \frac{1}{2}$. -/
def majInc (P : FinPoset V) (x y : V) : Prop :=
  P.incomp x y ∧ extCount P < 2 * pairBefore P x y

theorem majFull_of_majInc {P : FinPoset V} {x y : V} (h : majInc P x y) :
    majFull P x y :=
  ⟨h.1.1, h.2⟩

theorem majFull_asymm {P : FinPoset V} {x y : V} (h : majFull P x y) :
    ¬ majFull P y x := by
  rintro ⟨_, hyx⟩
  have hsum := pairBefore_add_pairBefore_of_ne P h.1
  have hxy := h.2
  omega

theorem majFull_of_lt {P : FinPoset V} {x y : V} (hlt : P.lt x y) :
    majFull P x y := by
  refine ⟨P.ne_of_lt hlt, ?_⟩
  rw [pairBefore_eq_extCount_of_lt P hlt]
  have hpos := extCount_pos P
  omega

theorem majFull_iff_lt_or_majInc (P : FinPoset V) (x y : V) :
    majFull P x y ↔ P.lt x y ∨ majInc P x y := by
  constructor
  · rintro ⟨hne, hmaj⟩
    rcases P.lt_or_gt_or_incomp_of_ne hne with hlt | hgt | hinc
    · exact Or.inl hlt
    · rw [pairBefore_eq_zero_of_gt P hgt] at hmaj
      omega
    · exact Or.inr ⟨hinc, hmaj⟩
  · rintro (hlt | hinc)
    · exact majFull_of_lt hlt
    · exact majFull_of_majInc hinc

/-- **Comparable Chord Shortcut (Right)**: $x \to_{\mathrm{D}(P)} y \land y <_P z \implies x \to_{\mathrm{D}(P)} z$. -/
theorem majFull_trans_lt {P : FinPoset V} {x y z : V}
    (hxy : majFull P x y) (hyz : P.lt y z) :
    majFull P x z := by
  have hxz_ne : x ≠ z := by
    intro hEq
    subst hEq
    have h0 := pairBefore_eq_zero_of_gt P hyz
    have hmaj := hxy.2
    omega
  have hle : pairBefore P x y ≤ pairBefore P x z := by
    unfold pairBefore
    apply Finset.card_le_card
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hlt⟩
    exact Finset.mem_filter.mpr ⟨hσ_mem, lt_trans hlt ((mem_linearExtensions.mp hσ_mem) y z hyz)⟩
  exact ⟨hxz_ne, lt_of_lt_of_le hxy.2 (Nat.mul_le_mul_left 2 hle)⟩

/-- **Comparable Chord Shortcut (Left)**: $x <_P y \land y \to_{\mathrm{D}(P)} z \implies x \to_{\mathrm{D}(P)} z$. -/
theorem lt_trans_majFull {P : FinPoset V} {x y z : V}
    (hxy : P.lt x y) (hyz : majFull P y z) :
    majFull P x z := by
  have hxz_ne : x ≠ z := by
    intro hEq
    subst hEq
    have h0 := pairBefore_eq_zero_of_gt P hxy
    have hmaj := hyz.2
    omega
  have hle : pairBefore P y z ≤ pairBefore P x z := by
    unfold pairBefore
    apply Finset.card_le_card
    intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσ_mem, hlt⟩
    exact Finset.mem_filter.mpr ⟨hσ_mem, lt_trans ((mem_linearExtensions.mp hσ_mem) x y hxy) hlt⟩
  exact ⟨hxz_ne, lt_of_lt_of_le hyz.2 (Nat.mul_le_mul_left 2 hle)⟩

/-- Cyclic successor `(i + 1) mod k` on `Fin k` for $k \ge 3$. -/
def cycNext {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk)⟩

/-- Cyclic predecessor `(i + k - 1) mod k` on `Fin k` for $k \ge 3$. -/
def cycPrev {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk)⟩

theorem cycNext_cycPrev {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cycNext hk (cycPrev hk i) = i := by
  ext
  unfold cycNext cycPrev
  dsimp only
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have hm : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, Nat.zero_add, hm, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have h1 : (i.val + k - 1) % k = i.val - 1 := by
      calc (i.val + k - 1) % k = ((i.val - 1) + k) % k := by congr 1; omega
        _ = i.val - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

theorem cycNext_ne_self {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cycNext hk i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  unfold cycNext at hv
  dsimp only at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem cycPrev_ne_cycNext {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    cycPrev hk i ≠ cycNext hk i := by
  intro h
  have hv := congrArg Fin.val h
  unfold cycPrev cycNext at hv
  dsimp only at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, Nat.zero_add, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : k - 1 < k),
      Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
    omega
  · have hp : (i.val + k - 1) % k = i.val - 1 := by
      calc (i.val + k - 1) % k = ((i.val - 1) + k) % k := by congr 1; omega
        _ = i.val - 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp] at hv
    by_cases hlast : i.val + 1 = k
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Simple directed $k$-cycle ($k \ge 3$) in a binary relation `R : V → V → Prop`. -/
def IsDirectedCycle {W : Type*} (R : W → W → Prop) (k : ℕ) (v : Fin k → W) : Prop :=
  ∃ hk : 3 ≤ k, Function.Injective v ∧ ∀ i : Fin k, R (v i) (v (cycNext hk i))

/-- Induced / chordless directed $k$-cycle ($k \ge 3$) in `R : V → V → Prop`:
every directed edge among `{v 0, ..., v (k - 1)}` is a consecutive cycle edge `v i → v (cycNext i)`. -/
def IsChordlessCycle {W : Type*} (R : W → W → Prop) (k : ℕ) (v : Fin k → W) : Prop :=
  ∃ hk : 3 ≤ k, Function.Injective v ∧
    (∀ i : Fin k, R (v i) (v (cycNext hk i))) ∧
    (∀ i j : Fin k, i ≠ j → j ≠ cycNext hk i → ¬ R (v i) (v j))

/-- **Theorem 13 (`chordlessCycle_majInc_iff_majFull`)**:
For every finite poset $P$ and every $k \ge 3$, $\mathrm{D}_{\mathrm{inc}}(P)$ and $\mathrm{D}(P)$
have **identical** chordless directed cycles. -/
theorem chordlessCycle_majInc_iff_majFull (P : FinPoset V) (k : ℕ) (v : Fin k → V) :
    IsChordlessCycle (majInc P) k v ↔ IsChordlessCycle (majFull P) k v := by
  constructor
  · -- Backward-induction cascade on comparable chords (`majInc` chordless → `majFull` chordless):
    rintro ⟨hk, hinj, hcyc, hno_inc⟩
    refine ⟨hk, hinj, fun i => majFull_of_majInc (hcyc i), ?_⟩
    -- Prove by induction on `d` (`r = d + 2`, `2 ≤ r ≤ k - 2`) that NO comparable chord
    -- `P.lt (v ⟨(b + r) % k, _⟩) (v b)` can exist!
    have hno_comp_step : ∀ (d : ℕ) (b : Fin k), d + 2 ≤ k - 2 →
        ¬ P.lt (v ⟨(b.val + (d + 2)) % k, Nat.mod_lt _ (by omega)⟩) (v b) := by
      intro d
      induction d with
      | zero =>
        intro b hd hlt
        let a₁ : Fin k := cycNext hk b
        let a₂ : Fin k := ⟨(b.val + 2) % k, Nat.mod_lt _ (by omega)⟩
        have hnext : cycNext hk a₁ = a₂ := by
          ext
          dsimp only [cycNext, a₁, a₂]
          rw [Nat.mod_add_mod, show b.val + 1 + 1 = b.val + 2 by omega]
        have he1 : majFull P (v a₁) (v a₂) := by
          rw [← hnext]
          exact majFull_of_majInc (hcyc a₁)
        have hmaj : majFull P (v a₁) (v b) := majFull_trans_lt he1 hlt
        have he0 : majFull P (v b) (v a₁) := majFull_of_majInc (hcyc b)
        exact majFull_asymm he0 hmaj
      | succ d ih =>
        intro b hd hlt
        let am : Fin k := ⟨(b.val + (d + 2)) % k, Nat.mod_lt _ (by omega)⟩
        let am1 : Fin k := ⟨(b.val + (d + 3)) % k, Nat.mod_lt _ (by omega)⟩
        have hnext : cycNext hk am = am1 := by
          ext
          dsimp only [cycNext, am, am1]
          rw [Nat.mod_add_mod, show b.val + (d + 2) + 1 = b.val + (d + 3) by omega]
        have he_step : majFull P (v am) (v am1) := by
          rw [← hnext]
          exact majFull_of_majInc (hcyc am)
        have hmaj : majFull P (v am) (v b) := majFull_trans_lt he_step hlt
        -- Check `(am, b)` is a non-cycle pair (`am ≠ b` and `b ≠ cycNext hk am = am1`):
        have ham_ne_b : am ≠ b := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp [am] at hv
          have hb_lt := b.isLt
          by_cases hwrap : b.val + (d + 2) < k
          · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
          · have hsub : (b.val + (d + 2)) % k = b.val + (d + 2) - k := by
              calc (b.val + (d + 2)) % k = ((b.val + (d + 2) - k) + k) % k := by congr 1; omega
                _ = b.val + (d + 2) - k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hv; omega
        have hb_ne_next : b ≠ cycNext hk am := by
          rw [hnext]
          intro hEq
          have hv := congrArg Fin.val hEq.symm
          dsimp [am1] at hv
          have hb_lt := b.isLt
          by_cases hwrap : b.val + (d + 3) < k
          · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
          · have hsub : (b.val + (d + 3)) % k = b.val + (d + 3) - k := by
              calc (b.val + (d + 3)) % k = ((b.val + (d + 3) - k) + k) % k := by congr 1; omega
                _ = b.val + (d + 3) - k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hv; omega
        rcases (majFull_iff_lt_or_majInc P (v am) (v b)).mp hmaj with hlt_m | hinc_m
        · exact ih b (by omega) hlt_m
        · exact hno_inc am b ham_ne_b hb_ne_next hinc_m
    intro a b hab hb_ne_next hmaj
    rcases (majFull_iff_lt_or_majInc P (v a) (v b)).mp hmaj with hlt_ab | hinc_ab
    · -- Express `a = (b + r) % k` with `2 ≤ r ≤ k - 2`:
      let r := (a.val + k - b.val) % k
      have hr_lt : r < k := Nat.mod_lt _ (by omega)
      have ha_eq : a = ⟨(b.val + r) % k, Nat.mod_lt _ (by omega)⟩ := by
        ext
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        dsimp [r]
        by_cases hle : b.val ≤ a.val
        · have hr1 : (a.val + k - b.val) % k = a.val - b.val := by
            calc (a.val + k - b.val) % k = ((a.val - b.val) + k) % k := by congr 1; omega
              _ = a.val - b.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hr1, show b.val + (a.val - b.val) = a.val by omega, Nat.mod_eq_of_lt ha_lt]
        · have hr1 : (a.val + k - b.val) % k = a.val + k - b.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hr1, show b.val + (a.val + k - b.val) = a.val + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        apply hab
        rw [ha_eq, hr0]
        ext; simp [Nat.mod_eq_of_lt b.isLt]
      have hr_ne1 : r ≠ 1 := by
        intro hr1
        have ha_next : a = cycNext hk b := by
          rw [ha_eq, hr1]; rfl
        have hba : majInc P (v b) (v a) := ha_next ▸ hcyc b
        exact hba.1.2.2 hlt_ab
      have hr_ne_last : r ≠ k - 1 := by
        intro hrl
        apply hb_ne_next
        ext
        rw [ha_eq, hrl]
        dsimp only [cycNext]
        rw [Nat.mod_add_mod, show b.val + (k - 1) + 1 = b.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      have hd_le : (r - 2) + 2 ≤ k - 2 := by omega
      have hr_sub : (r - 2) + 2 = r := by omega
      have ha_eq2 : a = ⟨(b.val + ((r - 2) + 2)) % k, Nat.mod_lt _ (by omega)⟩ := by
        simpa [hr_sub] using ha_eq
      rw [ha_eq2] at hlt_ab
      exact hno_comp_step (r - 2) b hd_le hlt_ab
    · exact hno_inc a b hab hb_ne_next hinc_ab
  · -- `majFull` chordless → `majInc` chordless:
    rintro ⟨hk, hinj, hcyc, hno_full⟩
    refine ⟨hk, hinj, fun i => ?_, fun i j hij hj_next hinc =>
      hno_full i j hij hj_next (majFull_of_majInc hinc)⟩
    rcases (majFull_iff_lt_or_majInc P (v i) (v (cycNext hk i))).mp (hcyc i) with hlt | hinc
    · exfalso
      let p := cycPrev hk i
      let j := cycNext hk i
      have hp_next : cycNext hk p = i := cycNext_cycPrev hk i
      have hep : majFull P (v p) (v i) := hp_next ▸ hcyc p
      have hchord : majFull P (v p) (v j) := majFull_trans_lt hep hlt
      have hpj : p ≠ j := cycPrev_ne_cycNext hk i
      have hj_ne : j ≠ cycNext hk p := by
        rw [hp_next]
        exact cycNext_ne_self hk i
      exact hno_full p j hpj hj_ne hchord
    · exact hinc

/-- **Theorem 13 Acyclicity Equivalence (`exists_directedCycle_majInc_iff_majFull`)**:
$\mathrm{D}_{\mathrm{inc}}(P)$ contains a directed cycle if and only if $\mathrm{D}(P)$ contains a
directed cycle. -/
theorem exists_directedCycle_majInc_iff_majFull (P : FinPoset V) :
    (∃ (k : ℕ) (v : Fin k → V), IsDirectedCycle (majInc P) k v) ↔
    (∃ (k : ℕ) (v : Fin k → V), IsDirectedCycle (majFull P) k v) := by
  constructor
  · rintro ⟨k, v, hk, hinj, hcyc⟩
    exact ⟨k, v, hk, hinj, fun i => majFull_of_majInc (hcyc i)⟩
  · rintro ⟨k, v, hfull⟩
    -- Strong induction on cycle length `k`:
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases hfull with ⟨hk, hinj, hcyc⟩
      by_cases hall : ∀ i : Fin k, majInc P (v i) (v (cycNext hk i))
      · exact ⟨k, v, hk, hinj, hall⟩
      · -- Some edge `i₀` is NOT in `majInc P`, hence `P.lt (v i₀) (v (cycNext hk i₀))`!
        have hex : ∃ i₀ : Fin k, ¬ majInc P (v i₀) (v (cycNext hk i₀)) := by
          by_contra hno
          exact hall fun i => by by_contra hi; exact hno ⟨i, hi⟩
        rcases hex with ⟨i₀, hi₀⟩
        have hlt₀ : P.lt (v i₀) (v (cycNext hk i₀)) := by
          rcases (majFull_iff_lt_or_majInc P _ _).mp (hcyc i₀) with hlt | hinc
          · exact hlt
          · exact False.elim (hi₀ hinc)
        by_cases hk3 : k = 3
        · -- For `k = 3`, `v (cycPrev i₀) → v i₀ <_P v (cycNext i₀)` contradicts `v (cycNext i₀) → v (cycPrev i₀)`!
          exfalso
          let p := cycPrev hk i₀
          let j := cycNext hk i₀
          have hp_next : cycNext hk p = i₀ := cycNext_cycPrev hk i₀
          have hep : majFull P (v p) (v i₀) := by
            have h1 := hcyc p
            rwa [hp_next] at h1
          have hchord : majFull P (v p) (v j) := majFull_trans_lt hep hlt₀
          have hj_next : cycNext hk j = p := by
            subst hk3
            apply Fin.ext
            dsimp [j, p, cycNext, cycPrev]
            have := i₀.isLt
            omega
          have hej : majFull P (v j) (v p) := by
            have h1 := hcyc j
            rwa [hj_next] at h1
          exact majFull_asymm hej hchord
        · -- For `k ≥ 4`, rotate `v` so the comparable edge is at `k - 2 → k - 1`, then drop `k - 2`!
          have hk4 : 4 ≤ k := by omega
          let hk' : 3 ≤ k - 1 := by omega
          let u : Fin (k - 1) → V :=
            fun t => v ⟨(i₀.val + 1 + t.val) % k, Nat.mod_lt _ (by omega)⟩
          have hu_inj : Function.Injective u := by
            intro t₁ t₂ hEq
            have hv := congrArg Fin.val (hinj hEq)
            dsimp only at hv
            have ht1 := t₁.isLt
            have ht2 := t₂.isLt
            have hi_lt := i₀.isLt
            ext
            by_cases hw1 : i₀.val + 1 + t₁.val < k
            · rw [Nat.mod_eq_of_lt hw1] at hv
              by_cases hw2 : i₀.val + 1 + t₂.val < k
              · rw [Nat.mod_eq_of_lt hw2] at hv; omega
              · have hs2 : (i₀.val + 1 + t₂.val) % k = i₀.val + 1 + t₂.val - k := by
                  calc (i₀.val + 1 + t₂.val) % k = ((i₀.val + 1 + t₂.val - k) + k) % k := by
                        congr 1; omega
                    _ = i₀.val + 1 + t₂.val - k := by
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hs2] at hv; omega
            · have hs1 : (i₀.val + 1 + t₁.val) % k = i₀.val + 1 + t₁.val - k := by
                calc (i₀.val + 1 + t₁.val) % k = ((i₀.val + 1 + t₁.val - k) + k) % k := by
                      congr 1; omega
                  _ = i₀.val + 1 + t₁.val - k := by
                      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hs1] at hv
              by_cases hw2 : i₀.val + 1 + t₂.val < k
              · rw [Nat.mod_eq_of_lt hw2] at hv; omega
              · have hs2 : (i₀.val + 1 + t₂.val) % k = i₀.val + 1 + t₂.val - k := by
                  calc (i₀.val + 1 + t₂.val) % k = ((i₀.val + 1 + t₂.val - k) + k) % k := by
                        congr 1; omega
                    _ = i₀.val + 1 + t₂.val - k := by
                        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hs2] at hv; omega
          have hu_cyc : ∀ t : Fin (k - 1), majFull P (u t) (u (cycNext hk' t)) := by
            intro t
            have ht_lt := t.isLt
            by_cases hlast : t.val + 1 = k - 1
            · have hut : u t = v (cycPrev hk i₀) := by
                dsimp [u]
                congr 1; ext; unfold cycPrev; dsimp only
                rw [show i₀.val + 1 + t.val = i₀.val + k - 1 by omega]
              have hu0 : u (cycNext hk' t) = v (cycNext hk i₀) := by
                dsimp [u]
                congr 1; ext; unfold cycNext; dsimp only
                rw [hlast, Nat.mod_self, Nat.add_zero]
              rw [hut, hu0]
              have hp_next : cycNext hk (cycPrev hk i₀) = i₀ := cycNext_cycPrev hk i₀
              have hep : majFull P (v (cycPrev hk i₀)) (v i₀) := by
                have h1 := hcyc (cycPrev hk i₀)
                rwa [hp_next] at h1
              exact majFull_trans_lt hep hlt₀
            · let idx : Fin k := ⟨(i₀.val + 1 + t.val) % k, Nat.mod_lt _ (by omega)⟩
              have hut : u t = v idx := rfl
              have hun : u (cycNext hk' t) = v (cycNext hk idx) := by
                dsimp only [u, cycNext, idx]
                congr 1; ext; dsimp only
                have ht1 : (t.val + 1) % (k - 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [ht1, Nat.mod_add_mod,
                  show i₀.val + 1 + t.val + 1 = i₀.val + 1 + (t.val + 1) by omega]
              rw [hut, hun]
              exact hcyc idx
          exact ih (k - 1) (by omega) u ⟨hk', hu_inj, hu_cyc⟩

/-- Proper chain partition / $m$-chain coloring of $P$: vertices of the same color are comparable. -/
def IsChainColoring (P : FinPoset V) (m : ℕ) (c : V → Fin m) : Prop :=
  ∀ x y : V, x ≠ y → c x = c y → (P.lt x y ∨ P.lt y x)

/-- **Theorem 14 (`no_four_cycle_majInc_of_three_chain_cover`)**:
Every finite poset $P$ covered by at most $3$ chains ($w(P) \le 3$) has **no** directed $4$-cycle
in $\mathrm{D}_{\mathrm{inc}}(P)$ ($4 \notin \mathrm{Spec}(\mathrm{D}_{\mathrm{inc}}(P))$). -/
theorem no_four_cycle_majInc_of_three_chain_cover (P : FinPoset V)
    (hcol : ∃ c : V → Fin 3, IsChainColoring P 3 c) :
    ¬ ∃ v : Fin 4 → V, IsDirectedCycle (majInc P) 4 v := by
  rcases hcol with ⟨c, hc⟩
  rintro ⟨v, hk, hinj, hcyc⟩
  have he01 : majInc P (v 0) (v 1) := hcyc 0
  have he12 : majInc P (v 1) (v 2) := hcyc 1
  have he23 : majInc P (v 2) (v 3) := hcyc 2
  have he30 : majInc P (v 3) (v 0) := hcyc 3
  -- Adjacent vertices are incomparable, so `c` assigns distinct colors along cycle edges:
  have hne_adj : ∀ {i j : Fin 4}, majInc P (v i) (v j) → c (v i) ≠ c (v j) := by
    intro i j hij hEq
    rcases hc (v i) (v j) hij.1.1 hEq with hlt | hgt
    · exact hij.1.2.1 hlt
    · exact hij.1.2.2 hgt
  have hc01 : c (v 0) ≠ c (v 1) := hne_adj he01
  have hc12 : c (v 1) ≠ c (v 2) := hne_adj he12
  have hc23 : c (v 2) ≠ c (v 3) := hne_adj he23
  have hc30 : c (v 3) ≠ c (v 0) := hne_adj he30
  -- Pigeonhole on `Fin 4 → Fin 3` forces either `c (v 0) = c (v 2)` or `c (v 1) = c (v 3)`:
  have hopp : c (v 0) = c (v 2) ∨ c (v 1) = c (v 3) := by
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 4 => c (v i)) (by decide) with
      ⟨i, j, hij, hEq⟩
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact False.elim (hij rfl)
      | exact False.elim (hc01 hEq)
      | exact False.elim (hc01 hEq.symm)
      | exact False.elim (hc12 hEq)
      | exact False.elim (hc12 hEq.symm)
      | exact False.elim (hc23 hEq)
      | exact False.elim (hc23 hEq.symm)
      | exact False.elim (hc30 hEq)
      | exact False.elim (hc30 hEq.symm)
      | exact Or.inl hEq
      | exact Or.inl hEq.symm
      | exact Or.inr hEq
      | exact Or.inr hEq.symm
  rcases hopp with h02 | h13
  · have hv02 : v 0 ≠ v 2 := fun h => by have := hinj h; revert this; decide
    rcases hc (v 0) (v 2) hv02 h02 with hlt | hgt
    · exact majFull_asymm (majFull_of_majInc he30)
        (lt_trans_majFull hlt (majFull_of_majInc he23))
    · exact majFull_asymm (majFull_of_majInc he12)
        (lt_trans_majFull hgt (majFull_of_majInc he01))
  · have hv13 : v 1 ≠ v 3 := fun h => by have := hinj h; revert this; decide
    rcases hc (v 1) (v 3) hv13 h13 with hlt | hgt
    · exact majFull_asymm (majFull_of_majInc he01)
        (lt_trans_majFull hlt (majFull_of_majInc he30))
    · exact majFull_asymm (majFull_of_majInc he23)
        (lt_trans_majFull hgt (majFull_of_majInc he12))

end GuptaDominanceCycles

section FibonacciPosets

/-- Lucas numbers $L_0 = 2, L_1 = 1, L_{n + 2} = L_{n + 1} + L_n$. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      simp only [lucas]
      omega

theorem lucas_strictMono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    lucas a < lucas b := by
  have hstep : ∀ k : ℕ, 1 ≤ k → lucas k < lucas (k + 1) := by
    intro k hk
    match k with
    | 0 => omega
    | m + 1 =>
      have hp := lucas_pos m
      simp only [lucas]
      omega
  have hiter : ∀ d : ℕ, lucas a < lucas (a + d + 1) := by
    intro d
    induction d with
    | zero => exact hstep a ha
    | succ d ih =>
      exact lt_trans ih (hstep (a + d + 1) (by omega))
  have hb_eq : b = a + (b - a - 1) + 1 := by omega
  rw [hb_eq]
  exact hiter (b - a - 1)

/-- Fundamental Lucas–Fibonacci bridge: $L_{k + 2} + L_k = 5 F_{k + 1}$ for all $k \ge 0$. -/
theorem lucas_add_two_add_eq_five_fib (k : ℕ) :
    lucas (k + 2) + lucas k = 5 * Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have hfib : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
        have hf := Nat.fib_add_two (n := m + 1)
        change Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) at hf
        omega
      calc lucas (m + 4) + lucas (m + 2)
          = (lucas (m + 3) + lucas (m + 2)) + (lucas (m + 1) + lucas m) := by
              simp only [lucas]
        _ = (lucas (m + 3) + lucas (m + 1)) + (lucas (m + 2) + lucas m) := by ring
        _ = 5 * Nat.fib (m + 2) + 5 * Nat.fib (m + 1) := by rw [h2, h1]
        _ = 5 * Nat.fib (m + 3) := by rw [hfib]; ring

/-- Shifted all-$(d, i)$ Vajda–Lucas identity:
$5 F_{i + 1} F_{d + i + 1} = L_{d + 2i + 2} - (-1)^{i + 1} L_d$ for all $d, i \ge 0$. -/
theorem vajda_lucas_shifted (d i : ℕ) :
    5 * (Nat.fib (i + 1) : ℤ) * (Nat.fib (d + i + 1) : ℤ) =
      (lucas (d + 2 * i + 2) : ℤ) - (-1 : ℤ) ^ (i + 1) * (lucas d : ℤ) := by
  induction i using Nat.strong_induction_on generalizing d with
  | h i ih =>
    match i with
    | 0 =>
      have h0 := lucas_add_two_add_eq_five_fib d
      have h0z : (lucas (d + 2) : ℤ) + (lucas d : ℤ) = 5 * (Nat.fib (d + 1) : ℤ) := by
        exact_mod_cast h0
      have hf1 : (Nat.fib 1 : ℤ) = 1 := rfl
      norm_num [hf1]
      linarith
    | 1 =>
      have h1 := lucas_add_two_add_eq_five_fib (d + 1)
      have h1z : (lucas (d + 3) : ℤ) + (lucas (d + 1) : ℤ) = 5 * (Nat.fib (d + 2) : ℤ) := by
        exact_mod_cast h1
      have hl4 : (lucas (d + 4) : ℤ) = (lucas (d + 3) : ℤ) + (lucas (d + 1) : ℤ) + (lucas d : ℤ) := by
        have : lucas (d + 4) = lucas (d + 3) + (lucas (d + 1) + lucas d) := rfl
        exact_mod_cast (by omega : lucas (d + 4) = lucas (d + 3) + lucas (d + 1) + lucas d)
      have hf2 : (Nat.fib 2 : ℤ) = 1 := rfl
      have hidx : d + 2 * 1 + 2 = d + 4 := by omega
      have hidx2 : d + 1 + 1 = d + 2 := by omega
      rw [hidx, hidx2, hf2, hl4]
      norm_num
      linarith
    | j + 2 =>
      have ih1 := ih (j + 1) (by omega) (d + 1)
      have ih0 := ih j (by omega) (d + 2)
      have hf_step : (Nat.fib (j + 3) : ℤ) = (Nat.fib (j + 2) : ℤ) + (Nat.fib (j + 1) : ℤ) := by
        have hf : Nat.fib (j + 3) = Nat.fib (j + 2) + Nat.fib (j + 1) := by
          have h := Nat.fib_add_two (n := j + 1)
          change Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) at h
          omega
        exact_mod_cast hf
      have hl_top : (lucas (d + 2 * j + 6) : ℤ) =
          (lucas (d + 2 * j + 5) : ℤ) + (lucas (d + 2 * j + 4) : ℤ) := by
        have : lucas (d + 2 * j + 6) = lucas (d + 2 * j + 5) + lucas (d + 2 * j + 4) := rfl
        exact_mod_cast this
      have hl_bot : (lucas (d + 2) : ℤ) = (lucas (d + 1) : ℤ) + (lucas d : ℤ) := by
        have : lucas (d + 2) = lucas (d + 1) + lucas d := rfl
        exact_mod_cast this
      have ha1 : (d + 1) + (j + 1) + 1 = d + (j + 2) + 1 := by omega
      have ha0 : (d + 2) + j + 1 = d + (j + 2) + 1 := by omega
      have hb1 : (d + 1) + 2 * (j + 1) + 2 = d + 2 * j + 5 := by omega
      have hb0 : (d + 2) + 2 * j + 2 = d + 2 * j + 4 := by omega
      have hc : d + 2 * (j + 2) + 2 = d + 2 * j + 6 := by omega
      rw [ha1, hb1] at ih1
      rw [ha0, hb0] at ih0
      have hp1 : (-1 : ℤ) ^ (j + 2) = -((-1 : ℤ) ^ (j + 1)) := by rw [pow_succ]; ring
      have hp2 : (-1 : ℤ) ^ (j + 3) = (-1 : ℤ) ^ (j + 1) := by
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add]; norm_num
      calc 5 * (Nat.fib (j + 2 + 1) : ℤ) * (Nat.fib (d + (j + 2) + 1) : ℤ)
          = 5 * (Nat.fib (j + 1 + 1) : ℤ) * (Nat.fib (d + (j + 2) + 1) : ℤ) +
            5 * (Nat.fib (j + 1) : ℤ) * (Nat.fib (d + (j + 2) + 1) : ℤ) := by
              rw [show j + 2 + 1 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega, hf_step]
              ring
        _ = ((lucas (d + 2 * j + 5) : ℤ) - (-1 : ℤ) ^ (j + 2) * (lucas (d + 1) : ℤ)) +
            ((lucas (d + 2 * j + 4) : ℤ) - (-1 : ℤ) ^ (j + 1) * (lucas (d + 2) : ℤ)) := by
              rw [ih1, ih0]
        _ = (lucas (d + 2 * (j + 2) + 2) : ℤ) - (-1 : ℤ) ^ (j + 2 + 1) * (lucas d : ℤ) := by
              rw [hc, hl_top, hl_bot, hp1, show j + 2 + 1 = j + 3 by omega, hp2]
              ring

/-- **Theorem 15 (All-$n$ Vajda–Lucas Identity)**:
For **all** $n, i \in \mathbb{N}$ with $2i + 2 \le n$,
$5 F_{i + 1} F_{n - 1 - i} = L_n - (-1)^{i + 1} L_{n - 2 - 2i}$. -/
theorem vajda_lucas_identity (n i : ℕ) (h : 2 * i + 2 ≤ n) :
    5 * (Nat.fib (i + 1) : ℤ) * (Nat.fib (n - 1 - i) : ℤ) =
      (lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * (lucas (n - 2 - 2 * i) : ℤ) := by
  let d := n - 2 - 2 * i
  have hn : d + 2 * i + 2 = n := by dsimp [d]; omega
  have hm : d + i + 1 = n - 1 - i := by dsimp [d]; omega
  have hv := vajda_lucas_shifted d i
  rwa [hn, hm] at hv

/-- Strict interior unimodality inequality: for all $n \ge 4$ and $1 \le i \le n - 3$,
$F_{i + 1} F_{n - 1 - i} < F_{n - 1}$. -/
theorem fib_prod_lt_boundary {n i : ℕ} (hn : 4 ≤ n) (hi_lo : 1 ≤ i) (hi_hi : i ≤ n - 3) :
    Nat.fib (i + 1) * Nat.fib (n - 1 - i) < Nat.fib (n - 1) := by
  -- Reduce by symmetry `i ↔ n - 2 - i` to `j = min i (n - 2 - i)` with `1 ≤ j` and `2 * j + 2 ≤ n`:
  let j := min i (n - 2 - i)
  have hj_lo : 1 ≤ j := by dsimp [j]; omega
  have hj_2n : 2 * j + 2 ≤ n := by dsimp [j]; omega
  have hsymm_prod : Nat.fib (i + 1) * Nat.fib (n - 1 - i) =
      Nat.fib (j + 1) * Nat.fib (n - 1 - j) := by
    by_cases hle : i ≤ n - 2 - i
    · have hj_eq : j = i := min_eq_left hle
      rw [hj_eq]
    · have hj_eq : j = n - 2 - i := min_eq_right (le_of_not_ge hle)
      have h1 : j + 1 = n - 1 - i := by omega
      have h2 : n - 1 - j = i + 1 := by omega
      rw [h1, h2, mul_comm]
  rw [hsymm_prod]
  have hv0 := vajda_lucas_identity n 0 (by omega)
  have hvj := vajda_lucas_identity n j hj_2n
  have hf1 : (Nat.fib 1 : ℤ) = 1 := rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.mul_zero, pow_one, hf1] at hv0
  -- Suffices to show `- (-1)^(j + 1) * lucas (n - 2 - 2 * j) < lucas (n - 2)`:
  have hsign_abs : -((-1 : ℤ) ^ (j + 1)) ≤ 1 := by
    rcases Nat.even_or_odd' (j + 1) with ⟨m, hm | hm⟩
    · rw [hm, pow_mul]; norm_num
    · rw [hm, pow_add, pow_mul]; norm_num
  have hlt_lucas : -((-1 : ℤ) ^ (j + 1)) * (lucas (n - 2 - 2 * j) : ℤ) <
      (lucas (n - 2) : ℤ) := by
    by_cases hd0 : n - 2 - 2 * j = 0
    · rw [hd0]
      have hl0 : (lucas 0 : ℤ) = 2 := rfl
      rw [hl0]
      by_cases hj1 : j = 1
      · have hn4 : n = 4 := by omega
        rw [hj1, hn4]
        decide
      · have hj2 : 2 ≤ j := by omega
        have hn6 : 6 ≤ n := by omega
        have hl4_le : 7 ≤ lucas (n - 2) := by
          by_cases hn6_eq : n = 6
          · subst hn6_eq; decide
          · have hlt := lucas_strictMono (a := 4) (b := n - 2) (by omega) (by omega)
            have hl4 : lucas 4 = 7 := rfl
            omega
        have hl_z : (7 : ℤ) ≤ (lucas (n - 2) : ℤ) := by exact_mod_cast hl4_le
        nlinarith
    · have hd_pos : 1 ≤ n - 2 - 2 * j := by omega
      have hd_lt : n - 2 - 2 * j < n - 2 := by omega
      have hstrict := lucas_strictMono hd_pos hd_lt
      have hstrict_z : (lucas (n - 2 - 2 * j) : ℤ) < (lucas (n - 2) : ℤ) := by
        exact_mod_cast hstrict
      have hl_pos : (0 : ℤ) ≤ (lucas (n - 2 - 2 * j) : ℤ) := Nat.cast_nonneg _
      have hle_z : -((-1 : ℤ) ^ (j + 1)) * (lucas (n - 2 - 2 * j) : ℤ) ≤
          1 * (lucas (n - 2 - 2 * j) : ℤ) :=
        mul_le_mul_of_nonneg_right hsign_abs hl_pos
      linarith
  have h5lt : 5 * (Nat.fib (j + 1) : ℤ) * (Nat.fib (n - 1 - j) : ℤ) <
      5 * (Nat.fib (n - 1) : ℤ) := by
    linarith
  have hnat_lt : 5 * (Nat.fib (j + 1) * Nat.fib (n - 1 - j)) < 5 * Nat.fib (n - 1) := by
    have hz : ((5 * (Nat.fib (j + 1) * Nat.fib (n - 1 - j)) : ℕ) : ℤ) <
        ((5 * Nat.fib (n - 1) : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hz
  omega

theorem fib_prod_le_boundary {n i : ℕ} (hn : 3 ≤ n) (hi : i + 1 < n) :
    Nat.fib (i + 1) * Nat.fib (n - 1 - i) ≤ Nat.fib (n - 1) := by
  by_cases hi0 : i = 0
  · subst hi0; simp
  · by_cases hi_last : i = n - 2
    · subst hi_last
      have hsub1 : n - 2 + 1 = n - 1 := by omega
      have hsub2 : n - 1 - (n - 2) = 1 := by omega
      rw [hsub1, hsub2]; simp
    · exact le_of_lt (fib_prod_lt_boundary (by omega) (by omega) (by omega))

/-- **Fibonacci Poset $F_n$** on `Fin n` with strict order $i <_{F_n} j \iff i + 2 \le j$. -/
def fibPoset (n : ℕ) : FinPoset (Fin n) :=
  FinPoset.ofStrictRel
    (fun i j => i.val + 2 ≤ j.val)
    (fun _ _ => inferInstance)
    (fun i h => Nat.not_succ_le_self i.val (Nat.le_of_succ_le h))
    (fun {i j k} h1 h2 => Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right j.val 2) h2))

@[simp]
theorem fibPoset_lt {n : ℕ} (i j : Fin n) :
    (fibPoset n).lt i j ↔ i.val + 2 ≤ j.val := Iff.rfl

theorem fibPoset_incomp_iff {n : ℕ} (x y : Fin n) :
    (fibPoset n).incomp x y ↔ x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  simp only [FinPoset.incomp, fibPoset_lt]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
    omega
  · intro h
    refine ⟨fun hEq => ?_, by omega, by omega⟩
    have hv := congrArg Fin.val hEq
    omega

theorem extCount_fibPoset_zero : extCount (fibPoset 0) = 1 := by
  have hle : extCount (fibPoset 0) ≤ 1 := by
    rw [← card_linearExtension_eq_extCount]
    refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun σ₁ σ₂ => ?_⟩
    ext x
    exact Fin.elim0 x
  have hpos := extCount_pos (fibPoset 0)
  omega

theorem extCount_fibPoset_one : extCount (fibPoset 1) = 1 := by
  have hle : extCount (fibPoset 1) ≤ 1 := by
    rw [← card_linearExtension_eq_extCount]
    refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun σ₁ σ₂ => ?_⟩
    ext x : 3
    have h1 := (σ₁.val x).isLt
    have h2 := (σ₂.val x).isLt
    simp only [Fintype.card_fin] at h1 h2
    omega
  have hpos := extCount_pos (fibPoset 1)
  omega

private theorem ordSum_lt_inl_inl {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₁) :
    (P.ordinalSum Q).lt (Sum.inl x) (Sum.inl y) ↔ P.lt x y := Iff.rfl

private theorem ordSum_lt_inr_inr {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x y : V₂) :
    (P.ordinalSum Q).lt (Sum.inr x) (Sum.inr y) ↔ Q.lt x y := Iff.rfl

private theorem ordSum_lt_inl_inr {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x : V₁) (y : V₂) :
    (P.ordinalSum Q).lt (Sum.inl x) (Sum.inr y) ↔ True := Iff.rfl

private theorem ordSum_lt_inr_inl {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (P : FinPoset V₁) (Q : FinPoset V₂) (x : V₂) (y : V₁) :
    (P.ordinalSum Q).lt (Sum.inr x) (Sum.inl y) ↔ False := Iff.rfl

private theorem singleton_lt_iff (x y : Fin 1) :
    FinPoset.singleton.lt x y ↔ x.val < y.val := Iff.rfl

/-- Adding $i + 1 < i$ to `fibPoset n` decomposes into the ordinal sum
$((F_i \oplus \mathbf{1}) \oplus \mathbf{1}) \oplus F_{n - 2 - i}$. -/
theorem pairBefore_fibPoset_succ_self (n i : ℕ) (hi : i + 1 < n) :
    pairBefore (fibPoset n) ⟨i + 1, hi⟩ ⟨i, by omega⟩ =
      extCount (fibPoset i) * extCount (fibPoset (n - 2 - i)) := by
  let x : Fin n := ⟨i + 1, hi⟩
  let y : Fin n := ⟨i, by omega⟩
  have hnot : ¬ (fibPoset n).le y x := by
    rw [(fibPoset n).le_iff_eq_or_lt]
    rintro (hEq | hlt)
    · have hv := congrArg Fin.val hEq; dsimp [x, y] at hv; omega
    · simp only [fibPoset_lt, x, y] at hlt; omega
  rw [pairBefore_eq_extCount_addOrder (fibPoset n) x y hnot]
  let R := (((fibPoset i).ordinalSum FinPoset.singleton).ordinalSum
      FinPoset.singleton).ordinalSum (fibPoset (n - 2 - i))
  let toFin : (((Fin i ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin (n - 2 - i)) → Fin n
    | Sum.inl (Sum.inl (Sum.inl u)) => ⟨u.val, by have := u.isLt; omega⟩
    | Sum.inl (Sum.inl (Sum.inr _)) => x
    | Sum.inl (Sum.inr _) => y
    | Sum.inr v => ⟨i + 2 + v.val, by have := v.isLt; omega⟩
  let fromFin (k : Fin n) : (((Fin i ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin (n - 2 - i)) :=
    if hk1 : k.val < i then Sum.inl (Sum.inl (Sum.inl ⟨k.val, hk1⟩))
    else if hk2 : k.val = i then Sum.inl (Sum.inr 0)
    else if hk3 : k.val = i + 1 then Sum.inl (Sum.inl (Sum.inr 0))
    else Sum.inr ⟨k.val - (i + 2), by have := k.isLt; omega⟩
  let eSplit : (((Fin i ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin (n - 2 - i)) ≃ Fin n :=
    { toFun := toFin
      invFun := fromFin
      left_inv := by
        rintro (((u | u) | u) | v)
        · dsimp [toFin, fromFin]; simp [u.isLt]
        · fin_cases u
          have h1 : ¬ (i + 1 < i) := by omega
          have h2 : ¬ (i + 1 = i) := by omega
          dsimp [toFin, fromFin, x]
          simp only [h1, h2, ↓reduceDIte]
        · fin_cases u
          have h1 : ¬ (i < i) := by omega
          dsimp [toFin, fromFin, y]
          simp only [h1, ↓reduceDIte]
        · have h1 : ¬ (i + 2 + v.val < i) := by omega
          have h2 : ¬ (i + 2 + v.val = i) := by omega
          have h3 : ¬ (i + 2 + v.val = i + 1) := by omega
          dsimp [toFin, fromFin]
          simp only [h1, h2, h3, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun k => by
        dsimp [fromFin]
        split_ifs with h1 h2 h3
        · rfl
        · ext; exact h2.symm
        · ext; exact h3.symm
        · ext; dsimp [toFin]; omega }
  have hlt_eq : ∀ a b : Fin n,
      (R.equivCongr eSplit).lt a b ↔ ((fibPoset n).addOrder x y hnot).lt a b := by
    intro a b
    rw [FinPoset.equivCongr_lt, FinPoset.addOrder_lt,
      @FinPoset.le_iff_eq_or_lt _ (fibPoset n) a x,
      @FinPoset.le_iff_eq_or_lt _ (fibPoset n) y b]
    -- Case-split on `eSplit.symm a` and `eSplit.symm b`, substituting `a = eSplit _`, `b = eSplit _`:
    obtain ⟨ua, rfl⟩ : ∃ ua, eSplit ua = a := ⟨eSplit.symm a, eSplit.apply_symm_apply a⟩
    obtain ⟨ub, rfl⟩ : ∃ ub, eSplit ub = b := ⟨eSplit.symm b, eSplit.apply_symm_apply b⟩
    simp only [Equiv.symm_apply_apply]
    have heSplit_apply : ∀ z, eSplit z = toFin z := fun _ => rfl
    simp only [heSplit_apply]
    (rcases ua with (((u₁ | s₁) | t₁) | v₁) <;> rcases ub with (((u₂ | s₂) | t₂) | v₂)) <;>
      dsimp only [toFin, x, y] <;>
      simp only [R, ordSum_lt_inl_inl, ordSum_lt_inr_inr,
        ordSum_lt_inl_inr, ordSum_lt_inr_inl, singleton_lt_iff, fibPoset_lt,
        Fin.ext_iff, true_iff, false_iff, true_or, or_true, true_and, and_true] <;>
      (try (have hu₁ := u₁.isLt)
       try (have hs₁ := s₁.isLt)
       try (have ht₁ := t₁.isLt)
       try (have hv₁ := v₁.isLt)
       try (have hu₂ := u₂.isLt)
       try (have hs₂ := s₂.isLt)
       try (have ht₂ := t₂.isLt)
       try (have hv₂ := v₂.isLt)
       omega)
  have heq_ext : extCount ((fibPoset n).addOrder x y hnot) = extCount (R.equivCongr eSplit) := by
    unfold extCount
    congr 1; ext σ
    simp only [mem_linearExtensions, IsLinearExtension]
    exact forall₂_congr fun a b => imp_congr_left (hlt_eq a b).symm
  rw [heq_ext, extCount_equivCongr]
  dsimp [R]
  rw [extCount_ordinalSum, extCount_ordinalSum, extCount_ordinalSum]
  have hs1 : extCount FinPoset.singleton = 1 := SPPoset.extCount_atom
  rw [hs1]
  ring

theorem pairBefore_fibPoset_penult_last (k : ℕ) :
    pairBefore (fibPoset (k + 2)) ⟨k, by omega⟩ ⟨k + 1, by omega⟩ =
      extCount (fibPoset (k + 1)) := by
  let x : Fin (k + 2) := ⟨k, by omega⟩
  let y : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hnot : ¬ (fibPoset (k + 2)).le y x := by
    rw [(fibPoset (k + 2)).le_iff_eq_or_lt]
    rintro (hEq | hlt)
    · have hv := congrArg Fin.val hEq; dsimp [x, y] at hv; omega
    · simp only [fibPoset_lt, x, y] at hlt; omega
  rw [pairBefore_eq_extCount_addOrder (fibPoset (k + 2)) x y hnot]
  let R := (fibPoset (k + 1)).ordinalSum FinPoset.singleton
  let toFinLast : Fin (k + 1) ⊕ Fin 1 → Fin (k + 2)
    | Sum.inl u => ⟨u.val, by have := u.isLt; omega⟩
    | Sum.inr _ => y
  let eLast : Fin (k + 1) ⊕ Fin 1 ≃ Fin (k + 2) :=
    { toFun := toFinLast
      invFun := fun i =>
        if hi : i.val < k + 1 then Sum.inl ⟨i.val, hi⟩ else Sum.inr 0
      left_inv := by
        rintro (u | u)
        · simp [toFinLast, u.isLt]
        · fin_cases u
          have h1 : ¬ (k + 1 < k + 1) := by omega
          dsimp [toFinLast, y]
          simp only [h1, ↓reduceDIte]
      right_inv := fun i => by
        dsimp only
        split_ifs with hi
        · rfl
        · ext; dsimp [toFinLast, y]; have := i.isLt; omega }
  have hlt_eq : ∀ a b : Fin (k + 2),
      (R.equivCongr eLast).lt a b ↔ ((fibPoset (k + 2)).addOrder x y hnot).lt a b := by
    intro a b
    rw [FinPoset.equivCongr_lt, FinPoset.addOrder_lt,
      @FinPoset.le_iff_eq_or_lt _ (fibPoset (k + 2)) a x,
      @FinPoset.le_iff_eq_or_lt _ (fibPoset (k + 2)) y b]
    obtain ⟨ua, rfl⟩ : ∃ ua, eLast ua = a := ⟨eLast.symm a, eLast.apply_symm_apply a⟩
    obtain ⟨ub, rfl⟩ : ∃ ub, eLast ub = b := ⟨eLast.symm b, eLast.apply_symm_apply b⟩
    simp only [Equiv.symm_apply_apply]
    have heLast_apply : ∀ z, eLast z = toFinLast z := fun _ => rfl
    simp only [heLast_apply]
    (rcases ua with (u₁ | s₁) <;> rcases ub with (u₂ | s₂)) <;>
      dsimp only [toFinLast, x, y] <;>
      simp only [R, ordSum_lt_inl_inl, ordSum_lt_inr_inr,
        ordSum_lt_inl_inr, ordSum_lt_inr_inl, singleton_lt_iff, fibPoset_lt,
        Fin.ext_iff, true_iff, false_iff, true_or, and_true] <;>
      (try (have hu₁ := u₁.isLt)
       try (have hs₁ := s₁.isLt)
       try (have hu₂ := u₂.isLt)
       try (have hs₂ := s₂.isLt)
       omega)
  have heq_ext : extCount ((fibPoset (k + 2)).addOrder x y hnot) = extCount (R.equivCongr eLast) := by
    unfold extCount
    congr 1; ext σ
    simp only [mem_linearExtensions, IsLinearExtension]
    exact forall₂_congr fun a b => imp_congr_left (hlt_eq a b).symm
  rw [heq_ext, extCount_equivCongr]
  dsimp [R]
  have hs1 : extCount FinPoset.singleton = 1 := SPPoset.extCount_atom
  rw [extCount_ordinalSum, hs1, mul_one]

/-- **Theorem 15 (`extCount_fibPoset`)**:
For **every** $n \ge 0$, $e(F_n) = F_{n + 1}$. -/
theorem extCount_fibPoset (n : ℕ) : extCount (fibPoset n) = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact extCount_fibPoset_zero
    | 1 => exact extCount_fibPoset_one
    | k + 2 =>
      have hk0 := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      let x : Fin (k + 2) := ⟨k, by omega⟩
      let y : Fin (k + 2) := ⟨k + 1, by omega⟩
      have hne : x ≠ y := by intro h; have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
      have hsum := pairBefore_add_pairBefore_of_ne (fibPoset (k + 2)) hne
      have hp1 := pairBefore_fibPoset_penult_last k
      have hp2 := pairBefore_fibPoset_succ_self (k + 2) k (by omega)
      have hsub0 : k + 2 - 2 - k = 0 := by omega
      rw [hsub0, extCount_fibPoset_zero, mul_one] at hp2
      have hfib : Nat.fib (k + 3) = Nat.fib (k + 2) + Nat.fib (k + 1) := by
        have h := Nat.fib_add_two (n := k + 1)
        change Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) at h
        omega
      rw [← hsum, hp1, hp2, hk1, hk0, hfib]

/-- **Theorem 15 (`pairBefore_fibPoset_adj` & `pairBalance_fibPoset_adj`)**:
For every $n \ge 3$ and $0 \le i \le n - 2$,
$\#_{F_n}(i + 1 \prec i) = F_{i + 1} F_{n - 1 - i}$ and
$\delta(F_n; i, i + 1) = \frac{F_{i + 1} F_{n - 1 - i}}{F_{n + 1}}$. -/
theorem pairBefore_fibPoset_adj {n i : ℕ} (hi : i + 1 < n) :
    pairBefore (fibPoset n) ⟨i + 1, hi⟩ ⟨i, by omega⟩ =
      Nat.fib (i + 1) * Nat.fib (n - 1 - i) := by
  rw [pairBefore_fibPoset_succ_self n i hi, extCount_fibPoset, extCount_fibPoset]
  have hsub : n - 2 - i + 1 = n - 1 - i := by omega
  rw [hsub]

theorem pairBalance_fibPoset_adj {n i : ℕ} (hn : 3 ≤ n) (hi : i + 1 < n) :
    pairBalance (fibPoset n) ⟨i, by omega⟩ ⟨i + 1, hi⟩ =
      ((Nat.fib (i + 1) * Nat.fib (n - 1 - i) : ℕ) : ℚ) / (Nat.fib (n + 1) : ℚ) := by
  let y : Fin n := ⟨i, by omega⟩
  let x : Fin n := ⟨i + 1, hi⟩
  have hne : y ≠ x := by intro h; have hv := congrArg Fin.val h; dsimp [x, y] at hv; omega
  have hsum := pairBefore_add_pairBefore_of_ne (fibPoset n) hne
  have he := extCount_fibPoset n
  have hp_xy := pairBefore_fibPoset_adj hi
  -- Show `2 * (Nat.fib (i + 1) * Nat.fib (n - 1 - i)) ≤ Nat.fib (n + 1)`:
  have hprod_le := fib_prod_le_boundary hn hi
  have h2_le : 2 * Nat.fib (n - 1) ≤ Nat.fib (n + 1) := by
    have h1 : Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1) := by
      have hf := Nat.fib_add_two (n := n - 1)
      have hs1 : n - 1 + 2 = n + 1 := by omega
      have hs2 : n - 1 + 1 = n := by omega
      rw [hs1, hs2] at hf
      omega
    have h2 : Nat.fib n = Nat.fib (n - 1) + Nat.fib (n - 2) := by
      have hf := Nat.fib_add_two (n := n - 2)
      have hs1 : n - 2 + 2 = n := by omega
      have hs2 : n - 2 + 1 = n - 1 := by omega
      rw [hs1, hs2] at hf
      omega
    omega
  have hmin : min (pairBefore (fibPoset n) y x) (pairBefore (fibPoset n) x y) =
      Nat.fib (i + 1) * Nat.fib (n - 1 - i) := by
    change min (pairBefore (fibPoset n) y x) (pairBefore (fibPoset n) ⟨i + 1, hi⟩ ⟨i, _⟩) = _
    rw [hp_xy] at hsum ⊢
    rw [he] at hsum
    exact min_eq_right (by omega)
  rw [pairBalance_eq_min_div, hmin, he]

/-- **Theorem 15 (`posetBalance_fibPoset`)**:
For every $n \ge 3$, the maximum pair balance of $F_n$ is attained at the boundary pairs
$(0, 1)$ and $(n - 2, n - 1)$ and equals $\delta(F_n) = \frac{F_{n - 1}}{F_{n + 1}} \ge \frac{1}{3}$
(and $\ge \frac{3}{8}$ for all $n \ge 4$). -/
theorem posetBalance_fibPoset {n : ℕ} (hn : 3 ≤ n) :
    posetBalance (fibPoset n) = (Nat.fib (n - 1) : ℚ) / (Nat.fib (n + 1) : ℚ) ∧
    (1 : ℚ) / 3 ≤ posetBalance (fibPoset n) ∧
    (4 ≤ n → (3 : ℚ) / 8 ≤ posetBalance (fibPoset n)) := by
  have hfib_pos : (0 : ℚ) < (Nat.fib (n + 1) : ℚ) := by
    rw [← extCount_fibPoset n]
    exact Nat.cast_pos.mpr (extCount_pos (fibPoset n))
  have hbal_eq : posetBalance (fibPoset n) = (Nat.fib (n - 1) : ℚ) / (Nat.fib (n + 1) : ℚ) := by
    apply le_antisymm
    · rw [posetBalance_le_iff (fibPoset n) (by positivity)]
      intro x y hinc
      rcases (fibPoset_incomp_iff x y).mp hinc with hxy | hyx
      · have hi : x.val + 1 < n := by rw [hxy]; exact y.isLt
        have hy_eq : y = ⟨x.val + 1, hi⟩ := Fin.ext hxy.symm
        have hx_eq : x = ⟨x.val, x.isLt⟩ := rfl
        rw [hx_eq, hy_eq, pairBalance_fibPoset_adj hn hi]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (fib_prod_le_boundary hn hi)) (le_of_lt hfib_pos)
      · rw [pairBalance_symm]
        have hi : y.val + 1 < n := by rw [hyx]; exact x.isLt
        have hx_eq : x = ⟨y.val + 1, hi⟩ := Fin.ext hyx.symm
        have hy_eq : y = ⟨y.val, y.isLt⟩ := rfl
        rw [hy_eq, hx_eq, pairBalance_fibPoset_adj hn hi]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (fib_prod_le_boundary hn hi)) (le_of_lt hfib_pos)
    · let u0 : Fin n := ⟨0, by omega⟩
      let u1 : Fin n := ⟨1, by omega⟩
      have hinc01 : (fibPoset n).incomp u0 u1 := (fibPoset_incomp_iff u0 u1).mpr (Or.inl rfl)
      have hb01 := pairBalance_fibPoset_adj hn (i := 0) (by omega)
      simp only [Nat.zero_add, Nat.sub_zero, Nat.fib_one, one_mul] at hb01
      rw [← hb01]
      exact le_posetBalance_of_incomp (fibPoset n) hinc01
  have hf_n1 : Nat.fib (n + 1) = 2 * Nat.fib (n - 1) + Nat.fib (n - 2) := by
    have h1 : Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1) := by
      have hf := Nat.fib_add_two (n := n - 1)
      have hs1 : n - 1 + 2 = n + 1 := by omega
      have hs2 : n - 1 + 1 = n := by omega
      rw [hs1, hs2] at hf; omega
    have h2 : Nat.fib n = Nat.fib (n - 1) + Nat.fib (n - 2) := by
      have hf := Nat.fib_add_two (n := n - 2)
      have hs1 : n - 2 + 2 = n := by omega
      have hs2 : n - 2 + 1 = n - 1 := by omega
      rw [hs1, hs2] at hf; omega
    omega
  have hge_third : (1 : ℚ) / 3 ≤ (Nat.fib (n - 1) : ℚ) / (Nat.fib (n + 1) : ℚ) := by
    have hle_fib : Nat.fib (n - 2) ≤ Nat.fib (n - 1) :=
      Nat.fib_mono (by omega)
    have hnat : Nat.fib (n + 1) ≤ 3 * Nat.fib (n - 1) := by omega
    rw [div_le_div_iff₀ (by norm_num) hfib_pos]
    have hq : (Nat.fib (n + 1) : ℚ) ≤ 3 * (Nat.fib (n - 1) : ℚ) := by exact_mod_cast hnat
    linarith
  refine ⟨hbal_eq, hbal_eq ▸ hge_third, fun hn4 => ?_⟩
  rw [hbal_eq, div_le_div_iff₀ (by norm_num) hfib_pos]
  -- Need `3 * Nat.fib (n + 1) ≤ 8 * Nat.fib (n - 1)`, i.e. `3 * Nat.fib (n - 2) ≤ 2 * Nat.fib (n - 1)`:
  have h38 : 3 * Nat.fib (n - 2) ≤ 2 * Nat.fib (n - 1) := by
    by_cases hn4_eq : n = 4
    · subst hn4_eq; decide
    · have hstep : Nat.fib (n - 1) = Nat.fib (n - 2) + Nat.fib (n - 3) := by
        have hf := Nat.fib_add_two (n := n - 3)
        have hs1 : n - 3 + 2 = n - 1 := by omega
        have hs2 : n - 3 + 1 = n - 2 := by omega
        rw [hs1, hs2] at hf; omega
      have hstep2 : Nat.fib (n - 2) = Nat.fib (n - 3) + Nat.fib (n - 4) := by
        have hf := Nat.fib_add_two (n := n - 4)
        have hs1 : n - 4 + 2 = n - 2 := by omega
        have hs2 : n - 4 + 1 = n - 3 := by omega
        rw [hs1, hs2] at hf; omega
      have hmono : Nat.fib (n - 4) ≤ Nat.fib (n - 3) := Nat.fib_mono (by omega)
      omega
  have hnat : 3 * Nat.fib (n + 1) ≤ 8 * Nat.fib (n - 1) := by omega
  have hq : 3 * (Nat.fib (n + 1) : ℚ) ≤ 8 * (Nat.fib (n - 1) : ℚ) := by exact_mod_cast hnat
  linarith

/-- Signed integer-indexed Lucas numbers: $L_m = \texttt{lucas } m$ for $m \ge 0$
and $L_{-m} = (-1)^m L_m$ for $m > 0$ (matching $L_k = \varphi^k + \psi^k$). -/
def lucasInt (k : ℤ) : ℤ :=
  if 0 ≤ k then (lucas k.toNat : ℤ)
  else (-1 : ℤ) ^ k.natAbs * (lucas k.natAbs : ℤ)

theorem lucasInt_ofNat (m : ℕ) : lucasInt (m : ℤ) = (lucas m : ℤ) := by
  unfold lucasInt
  have h0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  simp [h0]

theorem lucasInt_neg_nat (m : ℕ) :
    lucasInt (-(m : ℤ)) = (-1 : ℤ) ^ m * (lucas m : ℤ) := by
  cases m with
  | zero =>
    simp [lucasInt]
  | succ k =>
    unfold lucasInt
    have hneg : ¬ ((0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ)) := by omega
    simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]

/-- **Theorem 15 (All-Admissible-`i` Signed Vajda–Lucas Identity)**:
For all $n, i \in \mathbb{N}$ with $i + 1 < n$ (including $2i + 2 > n$ via signed reflection
$L_{-m} = (-1)^m L_m$), $5 F_{i + 1} F_{n - 1 - i} = L_n - (-1)^{i + 1} L_{n - 2 - 2i}$. -/
theorem vajda_lucas_identity_signed (n i : ℕ) (hi : i + 1 < n) :
    5 * (Nat.fib (i + 1) : ℤ) * (Nat.fib (n - 1 - i) : ℤ) =
      (lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * lucasInt ((n : ℤ) - 2 - 2 * (i : ℤ)) := by
  by_cases hle : 2 * i + 2 ≤ n
  · have hcast : (n : ℤ) - 2 - 2 * (i : ℤ) = ((n - 2 - 2 * i : ℕ) : ℤ) := by omega
    rw [hcast, lucasInt_ofNat]
    exact vajda_lucas_identity n i hle
  · let j : ℕ := n - 2 - i
    have hj_2n : 2 * j + 2 ≤ n := by dsimp [j]; omega
    let m : ℕ := n - 2 - 2 * j
    have hm_cast : (n : ℤ) - 2 - 2 * (i : ℤ) = -(m : ℤ) := by dsimp [j, m]; omega
    have hi_eq : i + 1 = j + 1 + m := by dsimp [j, m]; omega
    have hfib1 : j + 1 = n - 1 - i := by dsimp [j]; omega
    have hfib2 : n - 1 - j = i + 1 := by dsimp [j]; omega
    have hv := vajda_lucas_identity n j hj_2n
    rw [hfib1, hfib2] at hv
    have hsign : (-1 : ℤ) ^ (i + 1) * (-1 : ℤ) ^ m = (-1 : ℤ) ^ (j + 1) := by
      rw [hi_eq, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [hm_cast, lucasInt_neg_nat, ← mul_assoc, hsign]
    have hcomm : 5 * (Nat.fib (i + 1) : ℤ) * (Nat.fib (n - 1 - i) : ℤ) =
        5 * (Nat.fib (n - 1 - i) : ℤ) * (Nat.fib (i + 1) : ℤ) := by ring
    rw [hcomm, hfib1]
    exact hv

/-- Order-ideal (downset) predicate on a `FinPoset V`: $I \subseteq V$ is downward closed under $<_P$. -/
def IsOrderIdeal {V : Type u} (P : FinPoset V) (I : Finset V) : Prop :=
  ∀ x y : V, y ∈ I → P.lt x y → x ∈ I

instance instDecidableIsOrderIdeal {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (I : Finset V) : Decidable (IsOrderIdeal P I) :=
  inferInstanceAs (Decidable (∀ x y : V, y ∈ I → P.lt x y → x ∈ I))

/-- Finite set $\mathcal{J}(P)$ of all order ideals (downsets) of a finite poset $P$. -/
def orderIdeals {V : Type u} [Fintype V] [DecidableEq V] (P : FinPoset V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (IsOrderIdeal P)

theorem mem_orderIdeals_iff {V : Type u} [Fintype V] [DecidableEq V]
    (P : FinPoset V) (I : Finset V) :
    I ∈ orderIdeals P ↔ IsOrderIdeal P I := by
  simp [orderIdeals]

/-- **Theorem 15 (Exact Order-Ideal Cardinality of $F_n$)**:
For every $n \ge 1$, $|\mathcal{J}(F_n)| = 2n$. -/
theorem card_orderIdeals_fibPoset {n : ℕ} (hn : 1 ≤ n) :
    (orderIdeals (fibPoset n)).card = 2 * n := by
  let enc : Fin n × Bool → Finset (Fin n) := fun p =>
    if p.1.val = 0 ∧ p.2 = false then ∅
    else if p.2 = true then Finset.univ.filter (fun x : Fin n => x.val ≤ p.1.val)
    else Finset.univ.filter (fun x : Fin n => x.val ≤ p.1.val ∧ x.val ≠ p.1.val - 1)
  have henc_ideal : ∀ p : Fin n × Bool, IsOrderIdeal (fibPoset n) (enc p) := by
    intro p x y hy hlt
    simp only [fibPoset_lt] at hlt
    dsimp only [enc] at hy ⊢
    split_ifs at hy ⊢ with h0 h1
    · exact False.elim (Finset.notMem_empty y hy)
    · rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ x, by omega⟩
    · rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ x, by omega⟩
  have hcard_prod : (Finset.univ : Finset (Fin n × Bool)).card = 2 * n := by
    have hb : Fintype.card Bool = 2 := by decide
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hb]
    ring
  rw [← hcard_prod]
  symm
  refine Finset.card_bij (fun p _ => enc p)
    (fun p _ => (mem_orderIdeals_iff (fibPoset n) (enc p)).mpr (henc_ideal p))
    ?_ ?_
  · intro p₁ _ p₂ _ heq
    have hmem_self : ∀ p : Fin n × Bool, ¬ (p.1.val = 0 ∧ p.2 = false) → p.1 ∈ enc p := by
      intro p hne
      dsimp only [enc]
      rw [if_neg hne]
      split_ifs with ht
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · have hpos : 1 ≤ p.1.val := by
          cases hb : p.2
          · by_contra h0; exact hne ⟨by omega, hb⟩
          · exact False.elim (ht hb)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have hle_of_mem : ∀ (p : Fin n × Bool) (x : Fin n), x ∈ enc p → x.val ≤ p.1.val := by
      intro p x hx
      dsimp only [enc] at hx
      split_ifs at hx with h0 h1
      · exact False.elim (Finset.notMem_empty x hx)
      · exact (Finset.mem_filter.mp hx).2
      · exact (Finset.mem_filter.mp hx).2.1
    by_cases h1 : p₁.1.val = 0 ∧ p₁.2 = false
    · by_cases h2 : p₂.1.val = 0 ∧ p₂.2 = false
      · exact Prod.ext (Fin.ext (by omega)) (by rw [h1.2, h2.2])
      · have hmem2 : p₂.1 ∈ enc p₂ := hmem_self p₂ h2
        rw [← heq] at hmem2
        dsimp only [enc] at hmem2
        rw [if_pos h1] at hmem2
        exact False.elim (Finset.notMem_empty _ hmem2)
    · by_cases h2 : p₂.1.val = 0 ∧ p₂.2 = false
      · have hmem1 : p₁.1 ∈ enc p₁ := hmem_self p₁ h1
        rw [heq] at hmem1
        dsimp only [enc] at hmem1
        rw [if_pos h2] at hmem1
        exact False.elim (Finset.notMem_empty _ hmem1)
      · have hle12 : p₁.1.val ≤ p₂.1.val := hle_of_mem p₂ p₁.1 (heq ▸ hmem_self p₁ h1)
        have hle21 : p₂.1.val ≤ p₁.1.val := hle_of_mem p₁ p₂.1 (heq.symm ▸ hmem_self p₂ h2)
        have hfst : p₁.1 = p₂.1 := Fin.ext (by omega)
        have hsnd : p₁.2 = p₂.2 := by
          by_cases hm0 : p₁.1.val = 0
          · cases hb1 : p₁.2 <;> cases hb2 : p₂.2
            · exact False.elim (h1 ⟨hm0, hb1⟩)
            · exact False.elim (h1 ⟨hm0, hb1⟩)
            · exact False.elim (h2 ⟨by rw [← hfst]; exact hm0, hb2⟩)
            · rfl
          · let prev : Fin n := ⟨p₁.1.val - 1, by have := p₁.1.isLt; omega⟩
            cases hb1 : p₁.2 <;> cases hb2 : p₂.2
            · rfl
            · have hin2 : prev ∈ enc p₂ := by
                dsimp only [enc]
                rw [if_neg h2, if_pos hb2, Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                dsimp only [prev]; rw [← hfst]; omega
              rw [← heq] at hin2
              dsimp only [enc] at hin2
              rw [if_neg h1, if_neg (by rw [hb1]; decide), Finset.mem_filter] at hin2
              exact False.elim (hin2.2.2 rfl)
            · have hin1 : prev ∈ enc p₁ := by
                dsimp only [enc]
                rw [if_neg h1, if_pos hb1, Finset.mem_filter]
                exact ⟨Finset.mem_univ _, by dsimp only [prev]; omega⟩
              rw [heq] at hin1
              dsimp only [enc] at hin1
              rw [if_neg h2, if_neg (by rw [hb2]; decide), Finset.mem_filter] at hin1
              have hval : prev.val = p₂.1.val - 1 := by dsimp only [prev]; rw [← hfst]
              exact False.elim (hin1.2.2 hval)
            · rfl
        exact Prod.ext hfst hsnd
  · intro I hI
    have hId : IsOrderIdeal (fibPoset n) I := (mem_orderIdeals_iff (fibPoset n) I).mp hI
    by_cases hne : I.Nonempty
    · let vals := I.image Fin.val
      have hvals_ne : vals.Nonempty := hne.image Fin.val
      let M := vals.max' hvals_ne
      have hM_mem : M ∈ vals := Finset.max'_mem vals hvals_ne
      rcases Finset.mem_image.mp hM_mem with ⟨m, hmI, hm_eq⟩
      have hle_M : ∀ x ∈ I, x.val ≤ m.val := by
        intro x hx
        have hxv : x.val ∈ vals := Finset.mem_image_of_mem Fin.val hx
        have hle := Finset.le_max' vals x.val hxv
        omega
      by_cases hm0 : m.val = 0
      · refine ⟨(m, true), Finset.mem_univ _, ?_⟩
        ext x
        dsimp only [enc]
        have hnf : ¬ (m.val = 0 ∧ true = false) := fun h => Bool.noConfusion h.2
        rw [if_neg hnf, if_pos rfl, Finset.mem_filter]
        constructor
        · intro hx
          have hxm : x = m := Fin.ext (by omega)
          rwa [hxm]
        · intro hx
          exact ⟨Finset.mem_univ x, hle_M x hx⟩
      · let prev : Fin n := ⟨m.val - 1, by have := m.isLt; omega⟩
        by_cases hpI : prev ∈ I
        · refine ⟨(m, true), Finset.mem_univ _, ?_⟩
          ext x
          dsimp only [enc]
          have hnf : ¬ (m.val = 0 ∧ true = false) := fun h => Bool.noConfusion h.2
          rw [if_neg hnf, if_pos rfl, Finset.mem_filter]
          constructor
          · intro hx
            have hle : x.val ≤ m.val := hx.2
            by_cases hxm : x.val = m.val
            · have hxeq : x = m := Fin.ext hxm
              rwa [hxeq]
            · by_cases hxp : x.val = m.val - 1
              · have hxeq : x = prev := Fin.ext hxp
                rwa [hxeq]
              · exact hId x m hmI (show x.val + 2 ≤ m.val by omega)
          · intro hx
            exact ⟨Finset.mem_univ x, hle_M x hx⟩
        · refine ⟨(m, false), Finset.mem_univ _, ?_⟩
          ext x
          dsimp only [enc]
          have hnf : ¬ (m.val = 0 ∧ false = false) := by intro h; exact hm0 h.1
          rw [if_neg hnf, if_neg (by decide : ¬ false = true), Finset.mem_filter]
          constructor
          · intro hx
            have hle : x.val ≤ m.val := hx.2.1
            have hne_p : x.val ≠ m.val - 1 := hx.2.2
            by_cases hxm : x.val = m.val
            · have hxeq : x = m := Fin.ext hxm
              rwa [hxeq]
            · exact hId x m hmI (show x.val + 2 ≤ m.val by omega)
          · intro hx
            refine ⟨Finset.mem_univ x, hle_M x hx, fun hxp => ?_⟩
            have hxeq : x = prev := Fin.ext hxp
            exact hpI (hxeq ▸ hx)
    · have hI_emp : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hne ⟨x, hx⟩
      subst hI_emp
      refine ⟨(⟨0, by omega⟩, false), Finset.mem_univ _, ?_⟩
      dsimp only [enc]
      simp

/-- **Theorem 15 (Exact Boundary Slave-Set Cardinalities of $F_n$)**:
For all $n \ge 3$, $S_{F_n}(0, 1) = \{2\}$ ($|S_{F_n}(0, 1)| = 1$) and
$S_{F_n}(1, 0) = \varnothing$ ($|S_{F_n}(1, 0)| = 0$). -/
theorem fibPoset_boundary_slaveSets {n : ℕ} (hn : 3 ≤ n) :
    slaveSet (fibPoset n)
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩ =
      {⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hn⟩} ∧
    (slaveSet (fibPoset n)
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩).card = 1 ∧
    slaveSet (fibPoset n)
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ = ∅ ∧
    (slaveSet (fibPoset n)
        ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩
        ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩).card = 0 := by
  have h01 : slaveSet (fibPoset n)
      ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩
      ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩ =
      {⟨2, Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hn⟩} := by
    ext z
    rw [mem_slaveSet_iff, Finset.mem_singleton]
    simp only [fibPoset_lt, Fin.ext_iff]
    omega
  have h10 : slaveSet (fibPoset n)
      ⟨1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) hn⟩
      ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ = ∅ := by
    ext z
    rw [mem_slaveSet_iff]
    simp only [fibPoset_lt, Finset.notMem_empty, iff_false]
    omega
  refine ⟨h01, ?_, h10, ?_⟩
  · rw [h01, Finset.card_singleton]
  · rw [h10, Finset.card_empty]

/-- **Theorem 15 (All-Admissible-`i` Signed Balance Formula & Unique Boundary Attainment)**:
For every $n \ge 3$ and every admissible adjacent pair $(i, i + 1)$ ($i + 1 < n$),
$\delta(F_n; i, i + 1) = \frac{F_{i + 1} F_{n - 1 - i}}{F_{n + 1}} =
 \frac{L_n - (-1)^{i + 1} L_{n - 2 - 2i}}{5 F_{n + 1}}$,
and $\delta(F_n; i, i + 1) = \delta(F_n)$ if and only if $i = 0$ or $i = n - 2$. -/
theorem fibPoset_pairBalance_signed_and_unique_boundary {n : ℕ} (hn : 3 ≤ n)
    (i : ℕ) (hi : i + 1 < n) :
    pairBalance (fibPoset n)
        ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
      ((Nat.fib (i + 1) * Nat.fib (n - 1 - i) : ℕ) : ℚ) / (Nat.fib (n + 1) : ℚ) ∧
    pairBalance (fibPoset n)
        ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
      (((lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * lucasInt ((n : ℤ) - 2 - 2 * (i : ℤ)) : ℤ) : ℚ) /
        (5 * (Nat.fib (n + 1) : ℚ)) ∧
    (pairBalance (fibPoset n)
        ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
      posetBalance (fibPoset n) ↔ i = 0 ∨ i = n - 2) := by
  have hbal := pairBalance_fibPoset_adj hn hi
  have hfib_pos : (0 : ℚ) < (Nat.fib (n + 1) : ℚ) := by
    rw [← extCount_fibPoset n]
    exact Nat.cast_pos.mpr (extCount_pos (fibPoset n))
  have hv := vajda_lucas_identity_signed n i hi
  have hsigned :
      pairBalance (fibPoset n)
          ⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩ ⟨i + 1, hi⟩ =
        (((lucas n : ℤ) - (-1 : ℤ) ^ (i + 1) * lucasInt ((n : ℤ) - 2 - 2 * (i : ℤ)) : ℤ) : ℚ) /
          (5 * (Nat.fib (n + 1) : ℚ)) := by
    rw [hbal, ← hv]
    push_cast
    symm
    rw [mul_assoc, mul_div_mul_left _ _ (by norm_num : (5 : ℚ) ≠ 0)]
  refine ⟨hbal, hsigned, ?_⟩
  rw [hbal, (posetBalance_fibPoset hn).1]
  constructor
  · intro heq
    by_contra hnot
    have hi_lo : 1 ≤ i := by omega
    have hi_hi : i ≤ n - 3 := by omega
    have hn4 : 4 ≤ n := by omega
    have hlt_nat := fib_prod_lt_boundary hn4 hi_lo hi_hi
    have hlt_q : ((Nat.fib (i + 1) * Nat.fib (n - 1 - i) : ℕ) : ℚ) < (Nat.fib (n - 1) : ℚ) :=
      Nat.cast_lt.mpr hlt_nat
    have hdiv_lt :
        ((Nat.fib (i + 1) * Nat.fib (n - 1 - i) : ℕ) : ℚ) / (Nat.fib (n + 1) : ℚ) <
        (Nat.fib (n - 1) : ℚ) / (Nat.fib (n + 1) : ℚ) :=
      div_lt_div_of_pos_right hlt_q hfib_pos
    linarith
  · rintro (rfl | rfl)
    · simp
    · have h1 : n - 2 + 1 = n - 1 := by omega
      have h2 : n - 1 - (n - 2) = 1 := by omega
      rw [h1, h2]
      simp

end FibonacciPosets

end PosetBalance
