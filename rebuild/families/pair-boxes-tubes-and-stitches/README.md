# Boxes with a close pair, tubes beside a wall, and the files that put them together

This folder writes 19,550 Lean texts of input 35, byte for byte as they were compiled.

    bash make.sh MODULE OUT              one text, as OUT/<its path>.lean
    bash make.sh all OUT [LANES] [BEGIN] all texts, or those whose names begin with BEGIN
    bash make.sh all - [LANES] [BEGIN]   writes nothing, compares every text with data/SUMS.tsv.zst

It needs bash, python3 (3.8 or later), zstd, tar and a C++ compiler, and reads only this folder. One text takes some
seconds, all of them together eleven minutes on one processor core.
`names/stitches.zst` has the names of the last kind alone, because 48 further modules of `P2RT129` stand in the common library.

## What the files are

A kite of four bodies is described by two real parameters (x2, x3) and seven complex unknowns, which are a zero of seven equations; its two free masses
M2, M3 follow from them, W2 and W3 are the first two unknowns. A solution is *in scope* if 0 < x2 < x3, M2 > 0, M3 > 0 and M3 (x3 - x2) < 2 x2 (`InScope`).
A *piece* over a box of (x2, x3) has the four facts of `PieceFacts`: it is closed; its zeros over each point are bounded; it holds all points of the box near
each of its zeros; a solution in scope that lies in it, with the two conditions `CapHolds` and `Cap4th`, has real W2, W3.

| names | files | what they are |
|---|---|---|
| `SPS56L.` | 15,219 | small boxes over which two zeros run close together: one certificate for the pair, with all its numbers, and the proof that it is a piece |
| `P2OW2PB.` | 1,109 | 1,017 of the same kind at other places and with other sign tests; 63 files: over a part of such a box every zero outside the pair has bounded size; 29 files: over such a part all limits at infinity belong to the pair |
| `P2RT129PH.` | 1,230 | the chart with h = 1 / sqrt W2 as a complex parameter beside x3: tubes over small boxes of (h, x3); tests on them (M3 is not positive there; x2 is no number of the box on the rim); seams between neighbouring tubes; such parts put together |
| `P2RT129.` | 1,992 | nodes, edges and exits of the covering. 1,036 files: at a point common to two boxes every zero in a piece of the one lies in a piece of the other; 512: over a box every zero outside its listed pieces has bounded size; 55: a tube is a piece; the others are computed tests and small facts for these |

## What is stored and what is computed

17,357 of the texts hold the long numbers of one certificate: over a box of three parameters, polynomials for the unknowns and for an approximate inverse of
the derivative, between 2,000 and 11,000 numbers of 64 to 96 bits. These numbers are computed again. The other 2,193 texts are printed as they are stored.

- `data/texts_NN.tar.zst` holds the texts with a sign `@` in place of every long number.
- `data/cells_00.zst` holds the long numbers, certificate by certificate. `program/cells.cpp` does not store them as they are. It computes the zero of the
  equations at the Chebyshev nodes of the box to about 30 digits, the inverse of the derivative to more than 20 digits, and the same least-squares fits as the
  search. Only the differences to the saved numbers are kept, some 19 bits each: they are the rounding errors of the search, which worked in double
  precision. The 17,357 certificates take 150 MB, about a quarter of what their digits take when they are packed as text.
- `data/charts.txt` holds the equations of the seven charts, taken from the Lean texts of the charts.
- `data/where.tsv.zst` says where each text and its numbers lie, `data/SUMS.tsv.zst` holds the SHA-256 of every text as this folder writes it.

All operations of `cells.cpp` stand in a fixed order and are plain operations on doubles, or on sums of two doubles made of them, so every processor gives the
same bytes. It must be compiled with `-ffp-contract=off` and never with `-ffast-math`, as `make.sh` does.

All 19,550 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same. This was done in a bare Debian 13
(Python 3.13.5, g++ 14.2) on an AMD processor, and with an earlier edition, whose program differs only in a few lines about waiting, file names and faults, on an
Intel processor.

## How the numbers were found

By a numerical search (Newton's method at the nodes and least-squares fits in double precision, then the exact test of the radii). Its last digits hang on the
start points and on the processor. The start points are not kept for all certificates, so the search itself is not part of this folder.

## Compiling

Lean 4.35.0 with the options in `MAP.tsv`; those with a question mark were read off a build script, not off every run. The files read no data file and start no program.
