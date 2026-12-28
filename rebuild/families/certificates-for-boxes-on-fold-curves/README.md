# Certificates for boxes on fold curves

9,135 Lean files `K4P2F.<piece>.F<n>`. A file holds a list `D` of at most 128 whole numbers and the theorem

    ok : D.all fpcOk = true        (7,868 files)
    ok : D.all fpcOkL = true       (1,267 files, a sharper form of the second test below)

Every number of `D` is a packed certificate for one small box of the two parameters x2, x3. `fpcOk N` unpacks N into 219 whole numbers and makes three tests (`checkFoldPC3`):

1. `checkCoreW`: six of the seven unknowns are determined by the box and the parameter w inside a tube round given polynomials (a contraction);
2. `domOk`: in the seventh equation, after the other six are taken off with six multipliers, the coefficient of tau^2 is larger than all other terms together with all errors (`domOkL` in the sharper form);
3. `killW3`: a test, in one of four forms (the number 206 says which), that gives the last statement below.

What follows from a passed certificate is proved once for all boxes, in `FoldF7BridgeV3` (and `K4P2S.FoldLSoundV1` for the sharper form):

* over every point of the box the seven equations have at most two solutions in the tube (`foldPC3_atMostTwo`, `foldPCL_atMostTwo`);
* every solution there satisfies `KillPredRealWInScope` (`foldPC3_sound_all4`, `foldPCL_sound_all4`): (W2, W3) is (x2, x3) or (-x2, -x3), or W2 and W3 are both real, or one of the two mass quantities of `F7_massObs` is not real or is negative, or an inequality between them fails, or the solution belongs to no configuration of the range that is treated (`KiteSol.InScope`).

This is the way over a curve on which two solutions meet: there the derivative is singular, and no test for one single solution can pass.

## What the program does

    bash make.sh MODULE OUT        one file, at OUT/<its path>.lean
    bash make.sh all OUT [N]       all 9,135 files, N groups of the table at a time (5.5 GB of text)

`program/folds.cpp` computes a certificate anew from its box and the map of its parameter:

* the zeros of the first six equations at 21 points of the box, by Newton steps, to about 30 digits;
* the six unknowns as polynomials in (u, v, tau) through these zeros, by least squares;
* the inverse of the 6 x 6 derivative at the centre, and the six multipliers of the second test;
* weights and radii from the residual, in exact whole numbers with 256-bit products.

The certificates were first computed in ordinary floating point numbers, so their numbers carry the rounding errors of that computation. The table keeps these errors, in units of the last place of each number; the program adds them, packs the 219 numbers into one and writes the text.

All floating point operations of the program are plain double operations in a fixed order (`-ffp-contract=off`), so the result does not depend on the processor: compiled without optimisation, with the usual one, and with all extensions of the processor it wrote the same bytes.

## The table

`data/g000.zst` to `data/g054.zst` (342 MB, 1,046,011 certificates, 327 bytes each; as text a certificate has 4.7 KB) and `data/index.tsv` (module, group, SHA-256 of the text). A group is a text of labelled lines with hexadecimal digits, column after column; `program/folds.cpp` lists the labels. It holds the box and the parameter map as differences to the certificate before, the kind of the third test, which of the radii passed, and the 192 rounding errors. 133,589 certificates also carry their six weights and 972 their two radii; these were chosen by a longer computation. The first certificate of a file carries a rough starting point for the Newton steps, the others start from the one before.

## Versions, time, repetition

* g++ 15.2 (C++17, 128-bit integers) and zstd; no other library. Lean 4.35.0 for the files themselves, with `--threads=1`.
* One file takes 0.1 to 0.2 seconds, after 2 seconds for compiling the program once; all 9,135 files take about 6 minutes on one processor, 22 seconds on 32.
* Every file repeats to the byte: all 9,135 texts were written with this table and compared with the texts that were compiled; every SHA-256 is the same. `make.sh` compares again: if a text comes out with another sum, it says so and ends with code 3.
* `samples/` holds one file of each of the three forms of the text.

## What Lean reads while it compiles such a file

Nothing but the imported modules: `HpG354L.PackFPCV1`, or `K4P2S.FastChkV1` with `K4P2S.FoldLPackV1` or `HpG354L.PackFPCV1`. They are library files of this release. `make.sh` reads nothing from outside this folder (`INPUTS.tsv`).
