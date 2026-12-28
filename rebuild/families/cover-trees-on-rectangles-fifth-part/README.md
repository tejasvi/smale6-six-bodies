# Cover trees on rectangles, fifth part: what was left

36,674 Lean files of the same kind as in the folder `cover-trees-on-rectangles-third-part`, whose names begin, among others, with `K18P2.W`, `P2CMA.W`, `C13W`, `P2R0EW`, `C9332W`, `I2HW`, `AS2WEt`, `Z67R`, `H2BXe1e3`, `P17WR`, `HPG7C98` (all names: `names/`). They stand below `GBC127B1.HpureK4FinalV1`, the last theorem of input 35. The other parts are the folders `cover-trees-on-rectangles-from-cells`, `.._second-part`, `.._third-part`, `.._fourth-part`, `cover-trees-on-rectangles-with-parts` and `cover-trees-on-4486-rectangles`; nothing of them is needed here.

## What a file says

Over a rectangle in two real parameters (x2, x3) the zeros of a polynomial system in seven complex unknowns (`F7_poly`) could run off to infinity only along certain cones. The files show that they do not: there is one number R so that every zero over the rectangle has norm at most R. For this a rectangle is cut into cells, and a cell passes a test for each of seven cones (`t8a`, `t8b`, `dp7`, `e5`, `e1`, `e2`, `e3`). A test is a tree that cuts the parallelogram of the cell in x2 and x3 - x2 until every part has a certificate, polynomials in the two parameters with whole coefficients in units of 2^-80; the kernel evaluates the tree.

| files | number | what they state |
|---|---|---|
| `<cell>_<cone>_s<number>` | 27,383 | parts of the trees: `tr_<number>_ok`, the test `checkCover` answers yes |
| `<cell>`, with seven cones | 3,436 | `leaf`: `HROut (QBox a b c d) U`, the bound R over the cell a <= x2 <= b, c <= x3 <= d, for every set U (no zero has to be left out) |
| `<cell>`, with fewer cones | 365 | `cert_ok`: the cell passes these tests; the cones that are left out are dealt with in other files, which use this one |
| `<rectangle>` | 1,583 | `hR_window`: `HROut` over a rectangle, put together from its cells |
| other files | 3,907 | rectangles that are put together in another way, files that hold all trees of a rectangle at once with what follows from them (the bound R, or the tests alone), 40 parts of an earlier test over 354 cells (`HpureHR354Part..`), and the module `H2WallLeafV15` |

## How the texts are made

```
bash make.sh MODULE OUT              # one text, OUT/MODULE.lean (a point in the name is a folder)
bash make.sh all OUT                 # every text
bash make.sh all OUT 0 8             # one of eight equal shares: 0 8, 1 8, .. 7 8
```

The program is the one of the third part, word for word. The certificates are not stored: `program/cones.py` computes them from the box of a leaf. `program/write_text.py` shares the trees out to files and writes the texts. The data are

* `data/cells.tsv.xz`: the cells, their boxes and the shape of each tree (L a certificate, X and T a cut), and `data/frames.xz`: the forms that the text of a cell has;
* `data/rectangles.tsv.xz`: the rectangles;
* `data/older` (`data/older.tsv.xz` says in which piece a file stands): the other files, with a mark in place of every tree: name, shape, and which of two matrices was in use (below). A file without such a tree stands there as it is.

All of it is arithmetic with whole numbers but for one place. In the cone `e3` the roots of a polynomial of degree 5 are found in double precision, followed by Newton steps at 16 points of the box and a fit of degree 3 through them. The fitted numbers are rounded, and what is written after that follows exactly from the rounded ones. Every one of these steps is written out in `program/plain_numbers.py` and `program/cones.py` (square root, absolute value, quotient, the roots of a polynomial), so that the digits do not hang on a library or on the processor. They follow free libraries step by step, whose notices stand in the heads of these files; the two functions after the GNU C Library stand in `program/from_glibc.py` under its licence, LGPL-2.1-or-later. The matrix of the fit has other last digits on the two kinds of processors on which the files were made; both are stored, and the tables say for each tree of this cone which one was in use.

## Does the same text come out?

Yes. All 36,674 texts were written by this folder and compared with ours by SHA-256: every one is the same byte for byte, but for the comments named in the next paragraph. This run was made with the Python of a plain Debian 13 (3.13.5). The program holds every text against the first 8 digits of its sum; if one differs, a line says so and the exit code is 3.

**Neutral head.** In 314 of the files one comment named a file, a program or a folder of ours. There the comment is neutral, with the same number of lines; nothing else is changed. `data/new_sums.tsv` has for each of them the SHA-256 of the text as it stands here and of the text as it was compiled. Nearly all of them are comments that Lean stores (they describe the module), so those compiled files differ in that one string.

## Where the shapes come from

A cell was cut at the middle, along x2 or x3 - x2 by a fixed rule, wherever no certificate was found; the shapes are what came out of that search. They were read out of the texts.

## Versions and time

Python 3.8 or later with its standard library, nothing else. A single text takes less than a second; all texts together took about one processor hour. Lean 4.35.0, Mathlib at commit 56a005855ea1. They read nothing but their imports and start no program.
