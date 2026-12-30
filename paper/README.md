# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float computation suite for poset-balance-one-third D4. | Sections 1, 3, 6 | 5 s |
| `paper/figures/make_fiber_and_tower_bounds.py` | Generate Figure 1: Intermediate fiber bounds and global tower cuts. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Cor. 6: Conditional small-range (Part 1: acpp_small_range_poset_bridge_any_nonchain), large-width (Part 2: cor6_large_width_{one_third,bft}), large-range & global balance excess (> 2^(-2^(2^79)), Part 3: cor6_large_range_{one_third,bft}, global_base_bft_tower_any_nonchain) for every finite non-chain poset P under author-formulated (H1), conjectural (H3), concrete four-field (H2a), and standalone Haqi (H2b) | Lean proof assuming H1–H3 unrefereed Lean 4 pure kernel (Part 1: acpp_small_range_poset_bridge_any_nonchain, min2Core_reduction; Part 2: cor6_large_width_one_third, cor6_large_width_bft; Part 3: cor6_large_range_one_third, cor6_large_range_bft, global_base_bft_tower_any_nonchain; plus unconditional OrderPolytope.lean proofs orderPolytopeDev_{symm,pos}, acppWindow_ge_one, acppWindow_div_sqrt3_le_orderPolytopeDev, cond_height_cauchy_schwarz, and order-duality haqi_ideal_gap_bound) conditional on author-formulated (H1) (ACPPExtremalTripleCoreHyp on min2Core P), concrete four-field (H2a) (ACPPOrderPolytopeHyp P over concrete orderPolytopeDev/acppWindow, arXiv:2609.30888v2 Lems. 5.1-5.4), standalone Haqi ideal inequality (H2b) (HaqiIdealHyp V, arXiv:2608.12678), and conjectural author-formulated (H3) (AK25bQuantitativeHyp, whose explicit numerical constants do not appear in asymptotic arXiv:2510.26134v1 and which omits Sec. 4 maximal separated covering). | none named |
| Thm. 7: Conditional tightened S^dagger(D) & D >= 7 fiber bound (Part 1: turan_karamata_chain_slot_bound, sDagger_\*, etaDagger_strictAnti, acpp_sharpened_eta_dagger_bound), generic antichain-pair bound under (H2a) alone & tightened width/range/global excesses (> 2^(-2^(2^66)) and > 2^(-2^(2^65)) at +10^(-5), Part 2: thm7_antichain_pair_balance_bound, thm7_tightened_large_{width,range}_\*, global_bft_tower_any_nonchain, global_bft_tower_1e5_any_nonchain) under (H1), (H2a), (H2b), and conjectural (H3) | Lean proof assuming H1–H3 unrefereed Lean 4 pure kernel (Part 1: turan_karamata_chain_slot_bound, sDagger_strict_lt_totalSlotBound, etaDagger_strictAnti, acpp_sharpened_eta_dagger_bound; Part 2: thm7_antichain_pair_balance_bound under (H2a) alone, thm7_tightened_large_width_{one_third,bft,1e5}, thm7_tightened_large_range_{bft,1e5}, global_bft_tower_any_nonchain, global_bft_tower_1e5_any_nonchain, min2Core_reduction, plus unconditional OrderPolytope.lean proofs) conditional on author-formulated (H1) (ACPPExtremalTripleCoreHyp on min2Core P), concrete four-field (H2a) (ACPPOrderPolytopeHyp P, arXiv:2609.30888v2 Lems. 5.1-5.4), standalone Haqi (H2b) (HaqiIdealHyp V, arXiv:2608.12678), and conjectural author-formulated (H3) (AK25bQuantitativeHyp, whose explicit numerical constants do not appear in asymptotic arXiv:2510.26134v1). | none named |
| Prop. 11: Lower accumulation at 1/2 and finiteness of delta(SP) intersect (0, 1/2 - eps] (unique accumulation/isolation in English Remark) | Lean proof assuming H4 unrefereed Lean 4 pure kernel (SeriesParallelComplete.lean) conditional on KahnSaksRangeBound (Aires 2026 + AK25b Thm. 1.7); unconditional 1 + C_{2k} witness in Lean, Fig. 2 family and unique-accumulation/isolation corollary in English Remark. | none named |
| Prop. 16 (empirical computational appendix, not attempted in Lean): Exact zero-float computational suite (Tables 1 & 3, Table 2 integer K ceilings and 13/14/16 K^2 checks, 89-pair b <= 17 SP screen, 1,300 interval orders, 8,660 order-9 SP census, P_pack primality/Aut/width/height, checks) | The full claim relies on a certificate. Empirical computational verification appendix (excluded from core main-results denominator; not attempted in Lean 4): hermetic pure-stdlib --print-only & automated int/Fraction compute.py (self-checked AST: 0 floats, 0 complex, 0 ast.Div; 6/6 internal checks PASS), while all proved theorems, slot bounds, tower inequalities, and the b <= 19 SP DP are formalized in pure-kernel Lean 4. | `paper/compute.py` (Standalone exact integer and rational-arithmetic verification script for Proposition 16 and finite cross-checks.) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Standalone exact integer and rational-arithmetic verification script (zero floating-point operations) certifying Tables 1 & 3 (D=7..10 fiber bounds, S^dagger(D), F_n lattice DP for 3 <= n <= 14), Table 2 integer K ceilings and 13/14/16 K^2 bit-bracket inequalities (while L(E) and reciprocal tower bounds are proved in Lean 4), global delta(W_7) = 8/21 (e=63), Stage I (4 <= a <= 60), a=3 rank support {1,2} b <= 17 SP screen (89 candidate pairs, 205,686 composition pairs), Fishburn interval-order enumeration (1,300 unlabeled non-chains on 2 <= n <= 7, excluding the 6 chains out of 1,306 total; exact 12 Gold-pair exceptions with 3 half-balanced pairs and all 12 passing Gupta v2 Lemma 12(2) triple test), series-parallel census through order 9 (11,756 posets through order 9, 8,660 at order 9 with smaller witnesses padded by ordinal singletons; fourth minimum 11/27), C_1 + C_4 (delta = 2/5), P_pack (e=3,718,002, 195 ideals, mins=4, k=3, 65,518 proper subsets non-modular, \|Aut\|=1, height=6, width=6, pi=12), Vajda-Lucas (n <= 25), Hamming thresholds (k=1..7, two-ball sizes k=1..4), and 6 internal calibration inequalities.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `compute.out`.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-30-v8 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7d8211c0f1b29c1ccf022ed48856eafbbf3441d5f43286701ed7825ce72623d9`; of this copy: `13e6e4dc87571793af1f2f4f5674d2e8dd17d28297ff7e014139e3cb6b0e5ac9`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
