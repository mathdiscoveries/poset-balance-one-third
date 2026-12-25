# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float computation suite for poset-balance-one-third D4. | Sections 1, 3, 6 | 5 s |
| `paper/figures/make_fiber_and_tower_bounds.py` | Generate Figure 1: Intermediate fiber bounds and global tower cuts. | not named in the text | 1 s |
| `paper/figures/make_fibonacci_and_packing.py` | Generate Figure 3: Fibonacci posets and contested-upset packing. | not named in the text | 1 s |
| `paper/figures/make_hero_poset_balance_one_third.py` | Generate Page-1 panoramic hero graphic at 1:1 print scale (6.51 x 1.72 in). | not named in the text | 1 s |
| `paper/figures/make_series_parallel_gap.py` | Generate Figure 2: Series-parallel gap and Beta-mode step envelope. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Prop. 16 (empirical computational appendix, not attempted in Lean): Exact zero-float computational suite (Tables 1 & 3, Table 2 integer K ceilings and 13/14/16 K^2 checks, 89-pair b <= 17 SP screen, 1,300 interval orders, 8,660 order-9 SP census, P_pack primality/Aut/width/height, checks) | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `compute.out`.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-18-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `61cb4a0d0305930be6248298c8f9b2182fcf5661fbb015c85039c1c7b60b2ef0`; of this copy: `933f7e6b1398a72c8ae6c21a32b10f174dcc5fd33e7d58e3fb7d6035f2586160`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
