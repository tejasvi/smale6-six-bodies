# Trees over boxes in four dimensions: a system without solutions

This folder writes 2,361 Lean files, the modules `C143CKPSharp_...` (13.6 GB of text) without the five files of the checker itself, which stand in the library. Together they prove `c143CKPEmptySharp_proved : E1C143.R19.C143CKPEmptySharp` (module `C143CKPSharp_Capstone_v1`): for all real masses m2, m3, m5 > 0 with 11 (1 + m2 + m3) < 5 m5 the system `CKRowsP` with the complex unknowns A, B, E, s, u, k, y has no solution.

## What the files say

By symmetry one may take 1 <= m2 <= m3 and Im s > 0. Then two real numbers p > 1 and y describe m2, m3 and s, with two cases ("root 0" and "root 1") for the third number c = p q, and one complex number w = s + k remains. The space of (p, y, w) is cut into boxes, and in every box the system is refuted by exact arithmetic with quadratic Taylor polynomials at 2^-52.

| kind | files | content |
|---|---|---|
| `CPPk` | 2,110 | the boxes: 235,977 theorems `.._ok`, each the evaluation of a tree of cuts and tests over one box by the kernel (`checkBox4Tree`; 6,057 of them, `checkCT2Mask`, exclude some choices of two signs for a whole box), and the tests `.._sgn_ok` that the signs of the square roots are the right ones |
| `HPPk` | 31 | for 7,929 boxes of (p, y): the quantities that depend on p and y only, a disc around w = 0 and one around w = -1 in which there is no solution, and a circle outside of which there is none (`checkAnnulusHeader`) |
| `SPPk` | 44 | 1,481 small boxes of (p, y) with the whole tree over all w in one term (`checkPBoxTree`) |
| `SgnX` | 33 | sign tests that need numbers of two files |
| `G` | 57 | joins: the boxes of a tile cover it, so the tile is refuted (`RegionRefuted`), and where all tiles of a region stand in one file, the region |
| others | 86 | the reduction of the system to p, y and w, the soundness of the checker, the ends of the range of p and y, the equilateral case, and the final theorem |

## How to call it

```
bash make.sh C143CKPSharp_CPPk0500_v4 OUT      # one file, some 20 seconds
bash make.sh all OUT                           # all files, some 12 hours of one processor, as many processes as the machine has processors
python3 program/make_family.py check           # makes all texts and compares their SHA-256 with data/sums.tsv.xz
```

It needs Python 3 (3.8 or later) without further packages; from version 3.13 on it is faster. Nothing is read outside this folder.

## What the program does

It is the search itself. `data/plan.json.xz` (62 KB) says how the 271 tiles of (p, y) and the boxes of w are divided, one letter for each cut; all cuts are in the middle, or at the geometric mean in p and y, so no coordinates are needed. `program/search.py` finds the tree over each box: it tries a dozen tests from the cheapest to the dearest and halves the box along the axis that contributes most when none holds. `program/arithmetic.py` is the exact arithmetic of the checker, `program/steps.py` holds the few steps in double precision, `program/texts.py` writes the numbers into the texts and puts the files together. The 86 other files were written by hand or by small programs; `data/other_texts.json.xz` holds them as they are.

A polynomial for a root or a quotient is guessed in double precision, rounded to whole numbers, and its error is then proved exactly. The guesses were first made with numpy on a processor with AVX-512. `program/steps.py` writes the steps out in a fixed order, so that every machine gives the same digits, and the plan names the few places where the first computer had another last digit: 2,495 angles of cube roots, one unit up or down (its library did not always give the rounded value), and 42 multipliers in 26 of the 235,977 trees (one of the tests solves a small least-squares problem and rounds the solution to whole numbers; there a value stood very near to one half).

The order of the steps for products and quotients of complex numbers is that of numpy 2.5.3 (BSD-3-Clause), the formulas for the length of a complex number and for the quotient are published ones, named in the file. No line of another library's code stands in this folder.

## Same bytes

All 2,361 files were written with this program from this data, and every one has the published SHA-256 of the Lean text (`data/sums.tsv.xz`).

What is taken from the system: `sin`, `cos` and powers of the C library. All texts were made under two systems, with Python 3.14 and the GNU C library 2.43 and with Python 3.13 and version 2.41 (Debian 13), both on processors with a fused multiply-add. Another library may give other last digits in a few files; `check` shows it.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.
