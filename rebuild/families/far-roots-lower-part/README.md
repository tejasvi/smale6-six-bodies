# Boxes of the far roots, lower part

This folder writes 117,614 Lean files: all files of the 14,058 boxes whose names begin with `NPRLF2L`, `NPRLF2W`, `NPRLF1.PF`, `NPRLF2.PF` or `NPRLF2Z.PF`. They are used in inputs 24 to 27, below the theorem of the module `G1NPA.TOP.UAV1`. They do the same work as the folders `far-roots-cells` and `far-roots-whole-boxes`, for smaller values of the parameter `T`: all but 61 boxes begin below `T = 1/4`. The files above them, which say which box covers which part of the parameters, stand in the folder `repaired-cells-wall-cells-and-lower-far-roots` and in the packages `NPRL1` and `NPAASM`.

## What the files say

In this corner of the space of masses and shapes a configuration belongs to three real parameters `w`, `q`, `s` (with `T = s^6`) and to seven complex numbers that solve seven equations. One of the seven, measured on a scale that the parameters give, is called `U`; it is a root of an equation with four roots. Two of the four are called the far roots, F+ and F-. For given parameters and given `U` the seven equations have at most 120 solutions, if two solutions that differ only in a common sign of some of the numbers count as one. This is a theorem of the library. The files of a box prove that **no configuration has its parameters in the box and its `U` near the far root with the given sign.** They do it in four steps: a tube around `U` in which `U` is unique (`UD`); 120 tubes, each of which contains a solution; on each tube an expression that is positive there and cannot be so for a configuration; and any two of the tubes lie apart, so together they contain all solutions (`Piece`). The result is `piece : PieceC (LeadCoreSU 1)`.

There are three kinds of boxes.

| kind | names | boxes | files of a box |
|---|---|---|---|
| single: one certificate for each solution serves the whole box | `NPRLF2LP`, `NPRLF2LD` | 5,742 | `UD`, `LU`, `L0` to `L4`, `Piece` |
| whole: where one certificate does not serve the whole box, the box is halved for this solution alone | `NPRLF2WB` to `NPRLF2WG`, `NPRLF2WO`, `NPRLF2WT` | 4,056 | `UD`, `LU`, `L0`, `L1`, .. with 24 certificates each, `Piece` |
| certificates of order 2 | `NPRLF1.PF..`, `NPRLF2.PF..`, `NPRLF2Z.PF..` | 4,260 | `UD`, `R0` to `R3` with 30 certificates each, `Piece` |

For the first two kinds the name of a box is the box. `W688128X16384Q98304X2048S583296X59008` means `w` from 688128/2^20 with the width 16384/2^20, `q` from 98304/102400 with the width 2048/102400, `s` from 583296/2^20 with the width 59008/2^20. Where such a number is not whole, the name holds a thousand times the number. `Fp` and `Fm`, or `P` and `M` behind `PF`, are the two far roots. The tables in `data` have the exact fractions.

## How to call it

```
bash make.sh NPRLF2LP.Fm.K42q6w0.W688128X16384Q98304X2048S583296X59008.L0 OUT     # the files of this box
bash make_many.sh NAMES OUT       # NAMES = a file with module names, one a line: each box that is named, once, several side by side
python3 program/make_unit.py --list                                                # the names of all boxes
```

A box of order 2 takes about half a minute on one processor, a single box one to two minutes, a whole box one to six. The program needs Python 3.11 or later with numpy, a C compiler for three small files (two do the long whole-number sums, the third the small linear systems), and a processor with AVX2, as nearly all have since 2013. `KERNELS=FOLDER` takes the three as compiled already. Nothing is read outside this folder (`INPUTS.tsv`: none).

`program/make_unit.py` explains the tables `data/units.tsv` and `data/order2.tsv` and calls the other modules. Each module says at its beginning what it does.

## Where the data come from

The boxes were found by a search: a box that did not close was halved and tried again. The tables hold the boxes that closed, with the settings of that run. `data/equations_s.json` and `data/equations_s_e.json` hold the seven equations and the excluding expressions as trees with whole numbers at the scale 2^80. The same trees stand in the Lean library, and the kernel uses those, not these. `data/start` holds the 120 solutions at some points of the parameters, to 40 digits; the program follows them to the middle of the box. `data/needs_1.json` holds rectangles of the files above. The tube around `U` has to be wide enough to contain them, and the program takes the largest radius that passes or stops. If one of these numbers were wrong, a test would fail here and in Lean.

## Same bytes

The certificates begin with numbers in floating point. Their last digits hang on the order of the steps in which numpy solves small linear systems and multiplies small matrices, and its library takes another order on processors with AVX-512 than on those without. Our files were made on both kinds, and the column `digits` of the tables says which: `d` with AVX-512, `h` without. `program/small_steps.c` writes out these steps one by one for both kinds, so that every processor gives our bytes, whatever library numpy has. With 2.4 million random numbers in each kind it gave the same as numpy 2.5.3.

All 14,058 boxes (4,260 of order 2, 5,742 single, 4,056 whole) were written again with this folder: every one of the 117,614 files has the published SHA-256.

We ran it with numpy 2.5.3 under Python 3.13.5 (C library glibc 2.41, Debian 13) and under Python 3.14.4 (glibc 2.43), on AMD processors (Zen 4) and on an Intel processor (Sapphire Rapids), and once more with numpy and its library switched to the steps for processors without AVX-512: always the same bytes. The older numpy 2.2.6 gave them too (16 boxes by lot, 133 files), and so did numpy 2.5.5. (Since version 3.14 Python adds complex numbers in `sum()` with a correction; `program/same_sum.py` does the same under every version.) Where the C files are not compiled the program works with numpy's own steps, some sixty times slower. Then the last digits need the right kernels of its library, and the program says so if they are missing.

The heads of the files name the programs that wrote them first (`npaRLF2 npa_wbox_v1` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DElab.async=false -o UD.olean UD.lean`, with the imported files on `LEAN_PATH`: first `LU` and `UD`, then the certificates, and `Piece` last. While Lean compiles such a file it reads only the files that it imports and starts no other program. On one processor a box of order 2 took Lean 45 to 65 minutes.
