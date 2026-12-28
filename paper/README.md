# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float computation suite for poset-balance-one-third D4. | Sections 1, 3, 6 | 5 s |
| `paper/figures/make_fiber_and_tower_bounds.py` | Generate Figure 1: Intermediate fiber bounds and global tower cuts. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Prop. 16 (empirical computational appendix, not attempted in Lean): Exact zero-float computational suite (Tables 1 & 3, Table 2 integer K ceilings and 13/14/16 K^2 checks, 89-pair b <= 17 SP screen, 1,300 interval orders, 8,660 order-9 SP census, P_pack primality/Aut/width/height, checks) | The full claim relies on a certificate. Empirical computational verification appendix (excluded from core main-results denominator; not attempted in Lean 4): hermetic pure-stdlib --print-only & automated int/Fraction compute.py (self-checked AST: 0 floats, 0 complex, 0 ast.Div; 6/6 internal checks PASS), while all proved theorems, slot bounds, tower inequalities, and the b <= 19 SP DP are formalized in pure-kernel Lean 4. | `paper/compute.py` (Standalone exact integer and rational-arithmetic verification script for Proposition 16 and finite cross-checks.) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `compute.out`.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7d8211c0f1b29c1ccf022ed48856eafbbf3441d5f43286701ed7825ce72623d9`; of this copy: `13e6e4dc87571793af1f2f4f5674d2e8dd17d28297ff7e014139e3cb6b0e5ac9`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
