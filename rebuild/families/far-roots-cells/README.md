# Cells of the far roots in one corner

This folder writes 152,400 Lean files: all files of the 20,763 cells whose names begin with `NPPF1.PR`, `NPPF1.QR`, `NPPF1.H6`, `NPPF1.K3`, `NPPF1.S4`, `NPPF2.PR`, `NPPF2.HLR` or `NPPF2.WLR`. They are used in inputs 24 to 27, below the theorem of the module `G1NPA.TOP.UAV1`. The files above them (`NPPF1.R..`, `NPPF1.RR..`, `NPPF1.RTR..`) say which cell covers which part of the parameters; they stand in another folder.

## What the files say

In this corner of the space of masses and shapes (`PM` in the files) a configuration belongs to three real parameters `w`, `q`, `t` and to seven complex numbers that solve seven equations. One of the seven, measured on a scale that the parameters give, is called `U`; it is a root of an equation with four roots. Two of the four are called the far roots, F+ and F-. For given parameters and given `U` the seven equations have at most 120 solutions, if two solutions that differ only in a common sign of some of the numbers count as one. This is a theorem of the library.

A cell is a box of the three parameters together with one of the two far roots. Its files prove that **no configuration has its parameters in the box and its `U` near that far root.** This is done in four steps:

1. a tube around `U` over the whole box, in which `U` is unique (`UD`);
2. 120 certificates, one for each solution of the seven equations: the solution at the middle of the box, a polynomial that follows it over the box, an approximate inverse and radii. The kernel computes with whole numbers that the tube around the polynomial contains a solution (`L0`, `L1`, .. or `B0`, .. or `R0`, ..);
3. on each tube one of a few given expressions is positive, which cannot be so for a configuration (in the same files);
4. any two of the 120 tubes lie apart. So they contain 120 different solutions, and these are all (`Piece`).

The result is `piece : PieceC (LeadCoreSU 1)` in the file `Piece`.

There are three kinds of cells.

| kind | cells | files of a cell |
|---|---|---|
| light certificates (form `L`) | 13,911 | `UD`, `LU`, `L0` to `L4`, `Piece` |
| certificates of order 4 written out (forms `v1`, `v2f`, `v3`, `v4`, `v1f`) | 4,620 | `UD`, `B0` to `B3`, `Piece` |
| certificates of order 2, with `s`, `T = s^6`, in the place of `t`, `T = t^3` (form `R`) | 2,232 | `UD`, `R0` to `R3`, `Piece` |

## How to call it

```
bash make.sh NPPF2.HLR8.P0114m.L0 OUT       # the eight files of this cell, one to two minutes on one processor
bash make_many.sh NAMES OUT       # NAMES = a file with module names, one a line: each cell that is named, once, several side by side
python3 program/make_cell.py --list         # the names of all cells
```

It needs Python 3.11 or later with numpy, a C compiler for three small files (two do the long whole-number sums, the third the small linear systems), and a processor with AVX2, as nearly all have since 2013. `KERNELS=FOLDER` takes the three as compiled already. Nothing is read outside this folder (`INPUTS.tsv`: none).

`program/make_cell.py` explains the table `data/cells.tsv` and calls the other modules one after the other. Each module says at its beginning what it does.

## Where the data come from

`data/cells.tsv` holds the box, the far root and the form of each cell. The boxes began as a regular grid; where a certificate failed, the box was halved. `data/equations_*.json` holds the seven equations and the excluding expressions as trees with whole numbers at the scale 2^80. The same trees stand in the Lean library, and the kernel uses those, not these. `data/start*` holds the 120 solutions at some points of the parameters, to 40 digits. For a cell the program takes a nearby point and follows the solutions to the middle of the cell. If one of these numbers were wrong, a certificate would fail here and in Lean.

## Same bytes

The certificates begin with numbers in floating point. Their last digits hang on the order of the steps in which numpy solves small linear systems and multiplies small matrices, and its library takes another order on processors with AVX-512 than on those without. Our files were made on both kinds, and the column `digits` of `data/cells.tsv` says which: `d` with AVX-512, `h` without. `program/small_steps.c` writes out these steps one by one for both kinds, so that every processor gives our bytes, whatever library numpy has. With 2.4 million random numbers in each kind it gave the same as numpy 2.5.3.

All 20,763 cells were written again with this folder: every one of the 152,400 files has the published SHA-256.

We ran it with numpy 2.5.3 under Python 3.13.5 (C library glibc 2.41, Debian 13) and under Python 3.14.4 (glibc 2.43), on AMD processors (Zen 4) and on an Intel processor (Sapphire Rapids), and once more with numpy and its library switched to the steps for processors without AVX-512: always the same bytes. The older numpy 2.2.6 gave them too (14 cells by lot from all forms, 88 files). (Since version 3.14 Python adds complex numbers in `sum()` with a correction; `program/same_sum.py` does the same under every version.) Where the C files are not compiled the program works with numpy's own steps, some sixty times slower. Then the last digits need the right kernels of its library, and the program says so if they are missing.

The heads of the files name the programs that wrote them first (`npaPMF2 npa_kt4_emit_pmf_u4_v5` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DElab.async=false -o UD.olean UD.lean`, with the imported files on `LEAN_PATH`: first `UD`, then `LU`, then the certificates, and `Piece` last. Most files of form `L` were compiled with `-Dweak.linter.all=false` as well. While Lean compiles such a file it reads only the files that it imports and starts no other program. A process needs 2 to 3 GB of memory of its own beside the shared library. On one processor a cell of form `L` took 2.7 minutes in the mean (6,289 cells), a cell of form `R` some 35 minutes, a cell of order 4 written out 15 to 90 minutes.
