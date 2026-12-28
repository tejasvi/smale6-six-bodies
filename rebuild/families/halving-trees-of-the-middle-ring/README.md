# Halving trees of the middle ring

This folder writes 7,325 Lean files: the packages `R462H.Z4FB`, `Z4FC`, `Z4FD`, `Z4FE` (1,710 trees) and the 26 columns `R462H.Z4FG.Col4` to `Col29`. The file above them, `R462H.Z4FG.Final`, and the definitions `R462H.Z4F.*` stand among the texts. They belong to input 35 (theorem `H3ExtFinalV1`).

## What the files say

The question is the same as in `halving-trees-of-the-outer-zones`: do two real parameters `x2`, `x3` and two complex numbers `W2`, `W3` belong to a solution of the reduced equations (`KiteSol`) with the side conditions of this range (among them `x2 <= 15`, `x3 > 10`, `x3 < 5 x2`)? That folder closes the sizes of `W2` and `W3` below 16. This one closes the ring that follows: the larger of the two sizes is at least 16, and

- below `max(16, 4 x2)` where `W2` is the larger one,
- below `max(30, 4 x2)` where `W3` is the larger one,

except in a tube around `W2 = x2`, `W3 = x3`: the points with `|W2 - x2| + |W3 - x3| <= (x3 - x2)/K`. The answer is no: there is no solution there.

The plane of `x2`, `x3` is divided into 1,710 cells with sides 1/2 (cell `k`, `j`: `x2` from `k/2`, `x3` from `j/2`). One tree belongs to one cell. The theorem `cell` says that no solution of the ring outside the tube lies in the box of the cell, `W2` and `W3` between -64 and 64 (`Im W2 >= 0`; the other half follows by complex conjugation).

| package | cells | tube `K` | which cells |
|---|---|---|---|
| `Z4FB` | 347 | 4 | `x3` between 3/2 and 5/2 times `x2` in the whole cell |
| `Z4FE` | 180 | 16 | cells that reach below `x3 = 3/2 x2` |
| `Z4FC` | 1,158 | 16 | cells that reach above `x3 = 5/2 x2` |
| `Z4FD` | 25 | 16 | all cells with `k` = 5 or 6; where `W2` is the larger one and `x2` lies between 11/4 and 13/4 the ring reaches to `max(19, 4 x2)` |

The proof cuts the box of the six real coordinates into halves, again and again, until each small box is closed by one of a few finished tests: a second-order Taylor bound for all 32 choices of signs, a bound on balls, a test with moduli of complex numbers, a test for a corner, or "outside the ring, or inside the tube".

The files of one tree: `M<i>` holds up to 40 chunks (50 in the tree of the cell 16, 33), small trees of up to 150 boxes, each with the theorem that Lean's kernel ran the checker over its bit stream and found every box closed; `Cell` holds the tree above the chunks and the theorem `cell`. `Col<k>` puts the cells of one column together.

## How to call it

```
bash make.sh R462H.Z4FC.C9_45.Cell OUT          # all files of one tree
NPROC=8 bash make.sh R462H.Z4FE.C18_21.M0 OUT   # a tree with eight processes, the same texts
bash make.sh R462H.Z4FG.Col12 OUT               # the 26 columns
```

It needs Python 3 with numpy (`pip install numpy==2.5.3`; we tried it with Python 3.13 and 3.14) and, where the C library is older than glibc 2.43, a C compiler (see "Same bytes"). Nothing is read outside this folder, and there is no table of data: `program/cells.py` says which cells there are and which kind each is. Half of the trees take less than a minute of one processor, the longest about ten minutes; all together some 45 processor hours on a busy server.

`program/ring_search.py` gives the search program `e4prod_v9.py` its box and the test of the ring; `program/ring_print.py` prints the tree that was found. The other files are the tests of the search in Python; the same files lie in `halving-trees-of-the-outer-zones`.

## Same bytes

A box is closed only by integer arithmetic at scale 2^32, or by float bounds with a safety margin whose result is confirmed in integers for a drawn part of the boxes; Lean checks all of them. Cuts are chosen by float comparisons. All 7,325 files were written by this folder on a plain Debian 13 (glibc 2.41, Python 3.13, gcc 14.2) and compared with the published list of SHA-256 sums: every one is the same.

C libraries before glibc 2.43 round the function `hypot`, and with it the absolute value of a complex number, in another way in one number of ten. `make.sh` notices this, compiles the small file `program/same_digits.c` and lays it in front of the library; without a C compiler it writes the text all the same, says that digits can differ, and ends with code 3. The same bytes came out with Python 3.14 and glibc 2.43 (15 trees, three of them with eight processes) and as on a processor without AVX-512 (60 trees).

Nothing in the texts depends on the time, the order or the number of processes.

## Compiling

`lean --threads=1 -DElab.async=false`, with the imported files on `LEAN_PATH`: first the `M` files of a tree, then `Cell`, then the columns. While Lean compiles such a file it reads only its imports and starts no other program.
