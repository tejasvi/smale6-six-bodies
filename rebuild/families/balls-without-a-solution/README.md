# Small balls of parameters over which no solution lies

A program that writes 13,445 Lean files (`EqMass.*`) byte for byte: `bash make.sh MODULE OUT`. They belong to input 1 of the proof and stand below `EqMass.QOneTopV1`, `EqMass.QOneQTopV1` and `NSTopFinalZoom_v8`.

This is the program that made the files, not a printer of saved texts: it starts from a table with one line for each of 765 balls (`data/balls_*.tsv`, 100 KB) and computes everything else.

## What the files say

The equations have the unknowns `a1, mu2, mu3, r` (real) and `u, v, l3, P, Q, x12, x13, x23, T, eta0, alpha, zeta` (complex). A ball is a point `t` of a curve, a radius `d`, a window `m1 <= mu2 <= m2` and three centres `c90, cm30, cm150`.

* **First form**, `EqMass.QB.B<n>`, 660 balls with 17 files each. `Ok` proves `ZoomExcl zb<n>`: no point that satisfies the equations and the side conditions (`a1 > 0`, `mu2 >= 1`, `mu3 > 0`, `r > 0`, `|l3| = 1` with negative imaginary part, no zero among `u, v, P, Q, T`) has `mu2` in the window, `u` within `d` of `i t`, and `1/P` within `d` of one of the three centres.
* **Second form**, `EqMass.QBQ.B<n>` (53 balls) and `EqMass.QBQM.M<n>` (52 balls in the middle between two others), 20 files each. `OkQ` proves the same with `Q/P` in place of `1/P` (`QExcl`).
* `EqMass.QBM.B<n>`, 97 files: the mirrored case, with `P` in place of `1/P` (`MirExcl`).
* `EqMass.QOneZC<c>`, 14 files: every ball of a list of 50 (the last one 10) is excluded.
* 14 files with lemmas and exact numbers that all balls read. They are texts, `data/fixed/`, and are copied as they are. Eight of them are listed here (`names/lemmas-and-numbers.txt`); the other six are read by many other files too and are listed with the library.

The files of one ball, in the order in which they are written; `<angle>` is 90, m30 or m150 (90, -30, -150 degrees):

| file | program | what it holds |
|---|---|---|
| `Ddm`, `Front` | `gen_qb_chlean_v1.py` | bounds of divided differences; bounds of `mu3`, `v`, `l3` and of `alpha^3 - 1` from the first equations |
| `Poly`, `Lab<angle>` | `gen_qb_lean_v1.py` | the row lemmas; for each of six labels a centre and `core_<k>`: two points of the box round it that satisfy the rows are equal |
| `Ch<angle>` | `gen_qb_theta_v1.py` | the chain at one angle up to the three possible places of `Q`; two of them are excluded |
| `Cq<angle>` | `gen_qb_cq_v1.py` | `close_<k>`: a point in the box of a label is the point of the curve, and that one is excluded |
| `Top<angle>` | `gen_qb_top_v1.py` | the place of `Q` near 1, and `chain`: no point at this angle |
| `Glue`, `Ok` | `gen_qb_glue_v1.py`, `gen_qone_wrap_v2.py` | the three angles together |
| `ChQ<angle>`, `GlueQ`, `OkQ` | `gen_qbq_chq_v1.py`, `gen_qbq_glueq_v1.py`, `gen_qone_top_v1.py`, `gen_qone_top_m_v1.py` | the same for the second form |

`gen_q1chain_v3.py` computes the chain of bounds in rational numbers before anything is written, `qform_num_v1.py` its part for the second form, `gen_qbm_v1.py` writes the mirrored case out of the exact constants in `data/mirror_constants.json`, and `qb_ball_v1.py` reads the table.

## Use

    bash make.sh MODULE OUT          the text of MODULE at OUT/<its path>.lean, the other files of the same ball beside it; about 13 seconds
    bash make.sh @LIST OUT LANES     the modules of the file LIST, one a line
    bash make.sh all OUT LANES       all files; some three hours on one processor, LANES balls at a time

Every text is held against its SHA-256 in `data/sums.tsv`; a text with another sum is named and the program ends with a fault.

## What it needs

Python 3 with numpy and sympy (made and tested with Python 3.14.4, numpy 2.5.3, sympy 1.14.0). `PYTHON=... bash make.sh ..` names another interpreter. The folder reads nothing from outside. While Lean compiles such a file it reads only the imported modules.

All numbers are rational but for one step: the weights and the matrix `M` of a label come from a pseudo-inverse in floating point and are then rounded to multiples of 2^-20 and 2^-30. The kernel checks only the rounded numbers. In a few balls the last digit before the rounding decides, and it hangs on the routines that numpy takes for the processor. The program therefore fixes them (`OPENBLAS_CORETYPE=Haswell`, one thread); with that the files come out the same on Intel and AMD processors with AVX2. On another kind of processor a few `Lab` files may get other numbers that serve as well.

336 balls were written before the data of a ball became `noncomputable`; `data/plain_definitions.tsv` names them, and the program writes `def` there.

## How it was tested

All 13,445 files were written anew by this folder alone, 5,610 of them on an AMD and 7,835 on an Intel processor, both under Linux: every one has the SHA-256 of the file that was compiled.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof.
