# Pieces of the covering near two light bodies, labels minus minus (slots N1 and N2)

## What a file says

`NPAMC1.<zone>.<box>N1|N2.Piece` defines one chart piece, `piece : RGK1.D3G.PieceC (LeadCoreS 1)`: a box in the letters w, q, t (three pairs of numbers a/b in `data/pieces.tsv`), a region for the pair of unknowns (u2, u3), and the proof that no point of the chart over this box has its pair in this region.

The proof stands on 120 records, for the roots of the row system in five classes (12 PNa, 36 PNb, 18 PNeP, 18 PNeM, 36 PNf). A record is a tube with a cubic centre; its checks (`HKD.PTC.RecOK4C`) say that the rows contract on it, that three expressions have no zero there, and that one of eight test expressions (nine in route q) is positive on it. All checks are inequalities between whole numbers.

- `UD`: the tube of the one unknown that all records share, and that there is only one root in it.
- `B0` to `B5`: the 120 records, twenty a file.
- `Piece`: the rectangles round the tubes are pairwise apart and 120 in number; with that `piece` follows.
- `NPAMC1L.<piece>K`: the rows and tests of the five classes in a short language (`KT4L.Key`). `NPAMC1L.<piece>R0` to `R5`: the same 120 records as packed whole numbers, each checked by `KT4X.cB`.
- `E`: the rows and tests of the short language are those of the long one. `B0` to `B5` then take their facts from `R0` to `R5`.

10,659 of the 28,000 pieces are written without `E` and without the short files; there `B0` to `B5` hold the checks themselves.

## The program

`bash make.sh MODULE OUT` finds the piece of MODULE in `data/pieces.tsv` and writes all its files below OUT. Many calls may run side by side into one OUT.

1. Start: the 120 roots of a fixed point (all roots of a class at once, in arrays) (`data/conv_<slot>_<letter>.json`) are followed in 200 steps (one class in route q in up to 400) to the middle of the box (route a; route q near D = 1, with one class blown up; route p, the first edition of route q, with eight tests in place of nine).
2. Search: for each root a cubic centre, a radius and the test that is positive, over the whole box (double precision, `program/p04/fixed.c`, rounded to whole numbers over 2^80).
3. Writing: the records as Lean texts; every inequality is worked out in whole numbers before it is written, so a record that would not stand is refused here.
4. Last form (column 14 of the table): H0 the long files as first written; H1 the same with shorter proofs of the whole-number steps; H2 the same as H1, and numbers that repeat are read by name; L3 and L6 the short files with their joint, in two editions. H with six digits: a piece whose files B0 to B5 were written in different forms, one digit a file (3: as H2, but with the longer proofs of H0; three files).

## What decides the last digits

Steps 1 and 2 are searches in floating point, and their last digits stand in the texts. All of this arithmetic (Newton's method, inverses, solutions, products) is in one small C file, `program/p04/fixed.c`, which does every step in a fixed order. So the digits hang neither on the processor nor on a library, and no package is needed.

The records were first searched with numpy, whose library for matrices adds up in one order on processors with AVX-512 and in another one on processors with AVX2. `fixed.c` holds both; column 13 of `pieces.tsv` names the one of each piece (letter a: AVX-512, letter h: AVX2). The centre of the tube `UD` is a cubic that is nearest to 216 values of the root (least squares). The program computes it by the formula for Chebyshev points; the pieces were written with another solver, whose last places differ, and `data/fit.txt` holds these differences.

Needed: Python 3 with its standard library (tried with 3.13.5 and 3.14.4) and a C compiler (`cc`, or the one named in `CC`). `make.sh` compiles `fixed.c` and two helpers with whole-number arithmetic at every start, then solves some small systems and stops with code 3 if the compiler or the C library of the machine changes a digit. A piece takes about 50 processor seconds.

## Data

`gen_NR_MM_K.json`: the five trees of the row system. `INV23LX_PNa_v1.json`, `BLOW_PNa_v3.json`, `BLOW_PNa_v2.json` (route p): the first class in inverted and in blown-up letters. `red_PNeP.json`, `red_PNf.json`: two classes at the wall. `conv_*.json`: start roots. `pieces.tsv`: module of the piece, short name, box (w, q, t), slot, route, start files, first radius of the common disc (a list is tried in its order, each radius grows by 1.25 until the disc holds), order of the sums (letter a or h), form. `fit.txt`: for every line of `pieces.tsv` 42 whole numbers of ten hexadecimal digits (a negative number with 2^40 added), in units of 2^-80: the differences of the least-squares step (20 coefficients, real and imaginary parts) and of the start of the last Newton step. `powers.txt`: 104 places (number, exponent, value) where the power function of the C library, with which 812 pieces were started at the wall, was one unit beside the exact power rounded once.

## What was checked

All 28,000 pieces were written with this program and held against the texts of the proof: every one of the 362,728 files has the right sum (Python 3.13.5, the C files compiled by gcc 15.2, AMD processors). 153,008 of the files were written on two machines. The 822 pieces that start at the wall, or whose row in `pieces.tsv` was corrected during the run, were written once more with the last form of the program. Ten pieces, which cover all routes, starts, orders and forms, also came out the same when the processor was told to hide its AVX instructions and its fused multiply-add, that is, with the steps that an old processor takes.

## Lean

Lean reads nothing but the texts, and `make.sh` reads nothing from outside of this folder. Options: `-DElab.async=false -Dweak.linter.all=false`. Seconds a file: 5 to 40.
