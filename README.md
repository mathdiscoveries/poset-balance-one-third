# Quantitative Barrier Sharpening, Series-Parallel Gap, Contested-Upset Packing, and Majority Cycles for the 1/3-2/3 Poset Balance Conjecture

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/poset-balance-one-third
- **Repository:** https://github.com/mathdiscoveries/poset-balance-one-third
- **License:** Apache-2.0

## Coverage and Scope

This package proves **11 of 15** non-open main results unconditionally (including the full unlabeled isomorphism-class enumeration of Theorem 10 and Theorem 15's signed Vajda–Lucas identity for `i + 1 < n`, order-ideal cardinality `2n` for `n ≥ 1`, and boundary slave-set clauses for `n ≥ 3`), **+ 1 conditional** given `KahnSaksRangeBound` (Proposition 11), the shared original combinatorial, algebraic, real-analytic base and tightened uniform `∀ G ≥ G₀` canopy (with floor `j₀` justification), pure-kernel canopy cut / tail concentration / conditional height loss / `2|B| - 1 ≥ (1 - η)G` / adjacent-pair transfer / large-width dichotomy (`acpp_canopy_cond_height_loss`, `acpp_canopy_antichain_pair_transfer`, `acpp_large_width_canopy_lower_bound`), adapted ACPP Claim 2.5 monotonicity / rigid-structure / Claim 4.3 displacement / `M/6` glue, and quantitative AK25b quarter-pair (`ak25b_quarter_pair_range_bound`) / variance-to-range / slope-growth cap components of Corollary 6 and Theorem 7 (`BarrierConstants.lean` and `TightenedTower.lean`), and the conditional three-way global tower assemblies for both the tightened Theorem 7 BFT parameter regime (`global_bft_tower_conditional_assembly`: `K_BFT_dagger`, `G₀ = 40800000`, `L_BFT_dagger`, `2^{-2^{2^{66}}}`) and the base Corollary 6 BFT parameter regime (`global_base_bft_tower_conditional_assembly`: `K_BFT`, `G₀ = (19 / 7)^22`, `L_BFT`, `2^{-2^{2^{79}}}`; unconditional global inference remains conditional on the cleanly separated external inputs in `BARRIERS.md`), across **67 compared theorems** in `Challenge.lean` (`comparator.json`; **78 Spec theorems** total including 6 foundational well-formedness helpers; `turan_karamata_chain_slot_bound` is a `theorem`, not a definition) and **607 `#print axioms` declarations** in `Verify.lean` spanning the **14 implementation modules**, within the **19-file** (`27,927`-line) Lean package (**291** theorem declarations in `Sanity.lean`: 274 public including 61 non-vacuity witnesses — checked separately by the kernel axiom audit — + 17 private supporting theorems). Zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).

See [BARRIERS.md](BARRIERS.md) for the exact external boundaries that remain outside the Lean 4 kernel: cited external-literature premises (`ACPPExtremalTripleHyp`, parameter-free atomic order-polytope inequalities `ACPPOrderPolytopeHyp` with `a_x = win(x)`, and `KahnSaksRangeBound` for Proposition 11), the explicit conditional hypothesis `AK25bQuantitativeHyp` (the hypothesized explicit-constant quantitative form of AK25b §§2–4), and the external zero-float Python certification of Proposition 16 (archived at `https://mathdiscoveries.org/results/poset-balance-one-third`) (including the 89-pair / 205,686-composition series-parallel screen and 6/6 internal mathematical calibration checks).

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
