# Halving trees of the outer zones

This folder writes 45,959 of the 46,037 Lean files whose names begin with `H4BH1`; the other 78 are single files, nearly all written by hand, and stand in the library. They belong to input 35 (theorem `H3ExtFinalV1`).

## What the files say

The question is whether two real parameters `x2`, `x3` and two complex numbers `W2`, `W3` (six real coordinates) belong to a solution of the reduced equations (`KiteSol`) that also meets the side conditions of its zone. For the zones listed below the answer is no: the theorem of a cell (`BoxEmptyP`) says that no such solution lies in its box. The proof cuts a box of the six coordinates into halves, again and again, until on each small box one of a few finished tests shows that it holds no solution, or that it lies outside the zone. One such tree belongs to one cell of the `x2`, `x3` plane (kind `ZB2`: to one single box).

| kind | cells | zone |
|---|---|---|
| `E4L` | 1,710 | `x2` up to 15, `W2` and `W3` in the squares from -4 to 4 |
| `Z4M` | 1,710 | `x2` up to 15, the sizes of `W2` and `W3` below 16, not both in these squares, outside a thin tube around `W2 = x2`, `W3 = x3` (width `(x3 - x2)/40`) |
| `ANN`, `AR`, `AR4` | 95, 360, 140 | `x2` from 15 on, rings: the size of `W2` between 1 and 2, 1/2 and 1, 1/4 and 1/2 times `x2`, not near `x2`; the size of `W3` below 17 |
| `ZO`, `ZH`, `ZH2`, `ZL` | 1,187, 709, 1,642, 2,351 | `x2` from 15 on, `W2` near `x2` (at most `x2/2` away), and: the size of `W3` below 8; from 8 on; from 8 on with `x2` from 30 on; `W3` in the left half plane |
| `ZB2` | 742 | single boxes between these zones |

In all zones `x3 < 5 x2`. For `E4L` and `Z4M` also `x3 > 10`, and `x3 - x2` lies above a small bound; for the other zones `x3 >= 37/36 x2`, and the upper bounds of `x2` and of the size of `W3` stand in `data/` or in the statement `Final`.

The files of one tree: `M<i>` holds up to 200 chunks, small trees of up to 30 boxes (100 in a few early cells), each with the theorem that Lean's kernel ran the checker over its bit stream and found every box closed; `Cell` holds the tree above the chunks and the theorem `cell` for the whole cell. The names that end with `Col<k>`, `K<k>` and `Final` join the cells to columns and zones.

A bit stream says for each cut which coordinate is halved, and for each small box which test closes it, with the certificate of the test. The tests are: a second-order Taylor bound for all 32 choices of signs, a bound on balls or rectangles, a test with moduli of complex numbers, a test for a corner, and "outside the zone".

## How to call it

```
bash make.sh H4BH1.ZO.C3_10.Cell OUT            # all files of one tree
NPROC=16 bash make.sh H4BH1.E4L.C10_21.M0 OUT   # a large tree with sixteen processes, the same texts
bash make.sh H4BH1.ZOA.Final OUT                # the joins of one zone
```

The joins of `E4L` and of `Z4M` come with one file more, `Match`, which the proof does not use.

It needs Python 3 with numpy (`pip install numpy==2.5.3`; we tried it with Python 3.13 and 3.14) and, where the C library is older than glibc 2.43, a C compiler (see "Same bytes"). Nothing is read outside this folder. Most trees take from ten seconds to ten minutes of one processor. The largest ones (`E4L.C6_21` with 678 files, `Z4M.C10_20` with 1,017) take some 90 and 60 hours of one processor; give them many processes (with 90 the second one took 52 minutes).

## The data

Almost none: `data/bands-*.txt` (the bounds of the zones `ZH`, `ZH2`, `ZL` for each range of `x2`), `data/boxes-ZB2.txt` (the 742 boxes) and `data/versions-E4L.txt` (64 of the 1,710 cells of `E4L`: searched with an earlier or a later form of the program, or with one line more in a file). `program/make_tree.py` calls the search program of the kind and then the program that prints its trees.

## Same bytes

A box is closed only by integer arithmetic at scale 2^32, or by float bounds with a safety margin whose result is confirmed in integers for a drawn part of the boxes; Lean checks all of them. Cuts are chosen by float comparisons. All 45,959 files were written again and compared with the published list of SHA-256 sums: every one is the same. The kind `E4L` was searched with several forms of the program; `data/versions-E4L.txt` names the cells that are not of the main form.

C libraries before glibc 2.43 round the function `hypot`, and with it the absolute value of a complex number, in another way in one number of ten. `make.sh` notices this, compiles the small file `program/same_digits.c` and lays it in front of the library; without a C compiler it writes the text all the same, says that digits can differ, and ends with code 3. More than 600 trees, some of every kind, were written on a plain Debian 13 (glibc 2.41, Python 3.13, gcc 14.2), more than 800 trees and all joins on Intel processors (the others on AMD), 193 trees as on a processor without AVX-512 and five on a real AMD processor without it: always the published bytes.

Nothing in the texts depends on the time, the order or the number of processes. The two `Cell` files of `C6_20` and `C6_21`, whose trees are very large, and the `M` files of some cells that were finished first have one line more than their program prints (`set_option maxHeartbeats 0`, a limit of Lean's time); the table names them.

## Compiling

`lean --threads=1 -DElab.async=false`, with the imported files on `LEAN_PATH`: first the `M` files of a tree, then `Cell`, then the joins. While Lean compiles such a file it reads only its imports and starts no other program. An `M` file takes from one to about twenty minutes and up to 25 GB of memory; the largest `Cell` file needed 67 GB.
