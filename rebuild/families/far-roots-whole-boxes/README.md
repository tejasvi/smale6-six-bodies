# Whole boxes of the far roots in one corner

This folder writes 123,665 Lean files: all files of the 12,118 boxes whose names begin with `NPPF2W`. They are used in inputs 24 to 27, below the theorem of the module `G1NPA.TOP.UAV1`. They do the same work as the cells of the folder `far-roots-cells`, on larger boxes and with other coordinates.

## What the files say

In this corner of the space of masses and shapes (`PM` in the files) a configuration belongs to three real parameters `w`, `q`, `s` and to seven complex numbers that solve seven equations. One of the seven, measured on a scale that the parameters give, is called `U`; it is a root of an equation with four roots. Two of the four are called the far roots, F+ and F-. For given parameters and given `U` the seven equations have at most 120 solutions, if two solutions that differ only in a common sign of some of the numbers count as one. This is a theorem of the library. The files of a box prove that **no configuration has its parameters in the box and its `U` near the far root with the given sign.**

1. `UD` holds a tube around `U` over the whole box, in which `U` is unique. Its middle is a cubic polynomial of the parameters, in the 72 boxes of `NPPF2WQ` a linear one.
2. Over the box each of the 120 solutions forms a class of its own. Each class has a tree of cuts: where one certificate does not serve the whole box, the box is halved for this class alone. `L0`, `L1`, .. hold the certificates, 24 a file. For each one the kernel computes with whole numbers that the tube on its part of the box contains a solution, and that one of at most thirteen given expressions is positive on it, which cannot be so for a configuration.
3. `Piece` puts the parts of each class together along the cuts and shows that the 120 classes lie apart. So they contain all solutions. The result is `piece : PieceC (LeadCoreSU 1)`.
4. `LU` holds the parts and the expressions for `U` that the certificates share.

The name of a box is the box. `W821248X2048Q92160X1024S1026304X22272` means `w` from 821248/2^20 with the width 2048/2^20, `q` from 92160/102400 with the width 1024/102400, `s` from 1026304/2^20 with the width 22272/2^20. Where such a number is not whole, the name holds a thousand times the number. `Fp` and `Fm` are the two far roots. `data/boxes.tsv` has the exact fractions.

## How to call it

```
bash make.sh NPPF2WM.Fm.W961536X1024Q86272X256S1043008X5568.L0 OUT     # the files of this box, two to eight minutes on one processor
bash make_many.sh NAMES OUT       # NAMES = a file with module names, one a line: each box that is named, once, several side by side
python3 program/make_box.py --list                                                 # the names of all boxes
```

It needs Python 3.11 or later with numpy, a C compiler for three small files (two do the long whole-number sums, the third the small linear systems), and a processor with AVX2, as nearly all have since 2013. `KERNELS=FOLDER` takes the three as compiled already. Nothing is read outside this folder (`INPUTS.tsv`: none).

`program/make_box.py` explains the table `data/boxes.tsv` and calls the other modules. Each module says at its beginning what it does.

## Where the data come from

The boxes were found by a search: a box on which some class did not close was halved and tried again. `data/boxes.tsv` holds the boxes that closed, with the settings of that run. `data/equations_s.json` holds the seven equations and the excluding expressions as trees with whole numbers at the scale 2^80. The same trees stand in the Lean library, and the kernel uses those, not these. `data/start` holds the 120 solutions at some points of the parameters, to 40 digits; the program follows them to the middle of the box. `data/needs_*.json` holds rectangles of the files above. The tube around `U` has to be wide enough to contain them, and the program takes the largest radius that passes or stops. If one of these numbers were wrong, a test would fail here and in Lean.

## Same bytes

The certificates begin with numbers in floating point. Their last digits hang on the order of the steps in which numpy solves small linear systems and multiplies small matrices, and its library takes another order on processors with AVX-512 than on those without. Our files were made on both kinds, and the column `digits` of `data/boxes.tsv` says which: `d` with AVX-512, `h` without. `program/small_steps.c` writes out these steps one by one for both kinds, so that every processor gives our bytes, whatever library numpy has. With 2.4 million random numbers in each kind it gave the same as numpy 2.5.3.

All 12,118 boxes were written again with this folder: every one of the 123,665 files has the published SHA-256.

We ran it with numpy 2.5.3 under Python 3.13.5 (C library glibc 2.41, Debian 13) and under Python 3.14.4 (glibc 2.43), on AMD processors (Zen 4) and on an Intel processor (Sapphire Rapids), and once more with numpy and its library switched to the steps for processors without AVX-512: always the same bytes. The older numpy 2.2.6 gave them too (14 boxes by lot, 137 files). (Since version 3.14 Python adds complex numbers in `sum()` with a correction; `program/same_sum.py` does the same under every version.) Where the C files are not compiled the program works with numpy's own steps, some sixty times slower. Then the last digits need the right kernels of its library, and the program says so if they are missing.

The heads of the files name the programs that wrote them first (`npaRLF2 npa_wbox_v1` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DElab.async=false -o LU.olean LU.lean`, with the imported files on `LEAN_PATH`: first `LU` and `UD`, then the certificates, and `Piece` last. While Lean compiles such a file it reads only the files that it imports and starts no other program.
