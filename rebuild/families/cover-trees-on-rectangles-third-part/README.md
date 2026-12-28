# Cover trees on rectangles, third part

314,220 Lean files whose names begin, among others, with `H2B6`, `C8A2Win`, `H2NBXe3`, `H2BXe1`, `H2BXe2`, `H2BXe3`, `O2SW`, `P2R0WKW`, `P2OW2W`, `P2RT129W`, `H2W1SB`, `ZJWIN`, `AL2HRR` (all names: `names/`). They stand below `GBC127B1.HpureK4FinalV1`, the last theorem of input 35, most of them by way of `H2bP2FinalV1`. The other parts are the folders `cover-trees-on-rectangles-from-cells`, `cover-trees-on-rectangles-second-part`, `cover-trees-on-rectangles-with-parts` and `cover-trees-on-4486-rectangles`; nothing of them is needed here.

## What a file says

Over a rectangle in two real parameters (x2, x3) the zeros of a polynomial system in seven complex unknowns (`F7_poly`) could run off to infinity only along certain cones. The files show that they do not: there is one number R so that every zero over the rectangle has norm at most R. For this a rectangle is cut into cells, and a cell passes a test for each of seven cones (`t8a`, `t8b`, `dp7`, `e5`, `e1`, `e2`, `e3`). A test is a tree that cuts the parallelogram of the cell in x2 and x3 - x2 until every part has a certificate, polynomials in the two parameters with whole coefficients in units of 2^-80; the kernel evaluates the tree.

| files | number | what they state |
|---|---|---|
| `<cell>_<cone>_s<number>` | 250,365 | parts of the trees: `tr_<number>_ok`, the test `checkCover` answers yes |
| `<cell>`, with seven cones | 13,824 | `leaf`: `HROut (QBox a b c d) U`, the bound R over the cell a <= x2 <= b, c <= x3 <= d, for every set U (no zero has to be left out) |
| `<cell>`, with six cones | 25,385 | `cert_ok`: the cell passes six of the seven tests (`checkPB6`, `checkPB6E`, `checkPB6E3`: without `e1`, `e2`, `e3`); the cone that is left out is dealt with in other files, which use this one |
| `<rectangle>`, windows | 12,701 | `hR_window`: `HROut` over a rectangle, put together from its cells |
| `<rectangle>`, bands | 5,611 | `bt_ok`: six tests over a rectangle that is cut in x2 only (`checkBands`, `checkBandsE`, `checkBandsE3`) |
| older files | 6,334 | all trees of a rectangle in one file, and what follows from them: the bound R over a rectangle (`hR_window`, `cell_hR`, `hR_leaf`, `hR_..`), no zero with r = 0 at one point (`AM1NoR0`: `no_r0`), or the trees alone (`H2W1SB`, `H2W9B` and a few more), which another file puts together |

## How the texts are made

```
bash make.sh MODULE OUT              # one text, OUT/MODULE.lean (a point in the name is a folder)
bash make.sh all OUT                 # every text
bash make.sh all OUT 0 8             # one of eight equal shares: 0 8, 1 8, .. 7 8
```

The certificates are not stored: `program/cones.py` computes them from the box of a leaf. `program/write_text.py` shares the trees out to files and writes the texts. The data are

* `data/cells.tsv.xz`: the cells, their boxes and the shape of each tree (L a certificate, X and T a cut), and `data/frames.xz`: the six forms that the text of a cell has;
* `data/rectangles.tsv.xz`: the windows and the bands;
* `data/older` (`data/older.tsv.xz` says in which piece a file stands): the older files, with a mark in place of every tree: name, shape, and which of two matrices was in use (below).

All of it is arithmetic with whole numbers but for one place. In the cone `e3` the roots of a polynomial of degree 5 are found in double precision, followed by Newton steps at 16 points of the box and a fit of degree 3 through them. The fitted numbers are rounded, and what is written after that follows exactly from the rounded ones. Every one of these steps is written out in `program/plain_numbers.py` and `program/cones.py` (square root, absolute value, quotient, the roots of a polynomial), so that the digits do not hang on a library or on the processor. They follow free libraries step by step, whose notices stand in the heads of these files; the two functions after the GNU C Library stand in `program/from_glibc.py` under its licence, LGPL-2.1-or-later. The matrix of the fit has other last digits on the two kinds of processors on which the files were made; both are stored, and the tables say for each tree of this cone which one was in use.

## Does the same text come out?

Yes. All 314,220 texts were written by this folder and compared with ours by SHA-256: every one is the same byte for byte, but for the comments named in the next paragraph. This run was made with the Python of a plain Debian 13 (3.13.5). The program holds every text against the first 8 digits of its sum; if one differs, a line says so and the exit code is 3.

**Neutral comments.** In 579 of the older files one comment named a file or a program of ours. There the comment is neutral, with the same number of lines; nothing else is changed. `data/new_sums.tsv` has for each of them the SHA-256 of the text as it stands here and of the text as it was compiled. Lean stores these comments (they describe the module or a theorem), so the compiled files differ in that one string.

## Where the shapes come from

A cell was cut at the middle, along x2 or x3 - x2 by a fixed rule, wherever no certificate was found; the shapes are what came out of that search. They were read out of the texts.

## Versions and time

Python 3.8 or later with its standard library, nothing else. A single text takes about half a second, most of it for reading the tables; all texts together took less than three processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1. `Elab.async` is switched off in the files themselves. They read nothing but their imports and start no program.
