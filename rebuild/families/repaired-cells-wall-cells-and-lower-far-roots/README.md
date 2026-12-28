# Repaired cells, cells at a wall, and lower far roots

This folder writes 24,525 Lean files, byte for byte. They are cells that were made one by one with settings of their own, so the programs of the other folders do not write them; here every record is computed again from its root. They are used in inputs 24 to 27. `MAP.tsv` says which kinds of files these are and what a file of each kind states.

| names | files | content |
|---|---|---|
| `NPAMC1L`, `NPAMC1`, `NPAMC1P`, `NPAMC1W` | 15,834 | pieces of the covering near two light bodies, labels minus minus: pieces made anew over smaller or moved boxes, pieces at the wall (`BU`, `A2U`), pieces with two roots near each other (`P`, `W`). The certificates `NPAMC1C` that some of them use, and the other repaired pieces, stand in folders of their own |
| `NPRLF1`, `NPRLF2`, `NPRLF2D`, `NPRLF2MQ` | 5,067 | far roots, lower part: 459 cells in one corner, 88 boxes on which two solutions meet, and the owners of the regions |
| `NPMPF1M3` | 2,783 | pieces of a cover over whole boxes |
| `NPCN0P` | 841 | the light records of the pieces of a cover near a cone; their other files go out as texts |

## What the files say

A configuration in this part of the space of masses and shapes belongs to three real parameters and to a pair `(u2, u3)` of complex numbers, a root of two equations that have four solutions. Once the root is chosen, seven more unknown complex numbers solve seven equations, and the library knows that these have at most 120 solutions. The files of one cell prove: **no configuration has its parameters in the cell and its pair of numbers on this root**.

* The **records**, 258,745 in all, enclose one of the 120 solutions each, over a box of parameters: a polynomial of the parameters (order three, in the files `R<n>` of `NPRLF1` order one), an approximate inverse of the derivative of the equations and its slopes, and 14 radii. They stand in one of three written forms: light (`L<n>`, and `R<n>` of `NPAMC1L`), lists of whole numbers (`B<n>` of the pieces at the wall), packed decimal numbers (`R<n>` of `NPRLF1`). The kernel computes with whole numbers (`decide +kernel`) that the enclosure holds exactly one solution, and that the expressions named in the test are positive on it; one of them (`kill`) cannot be positive for a configuration.
* `K` (in `NPAMC1L`) and `LU` hold what the records of one piece share: the equations of its kinds of records, the boxes, the expression of the root.
* `UD` holds a tube around the root over the cell, `E` a link between two written forms of the equations.
* `Piece` shows that the records of a cell lie apart, so they hold all solutions, and joins them.
* The owners (`NPRLF1.RRPM..`, `NPRLF2.RRPM0C..`, `NPRLF2D.RCPM..`) say which cells cover a region of the parameters.

## How to call it

```
bash make.sh NPAMC1L.WB_B_W900Q89T51q0N2R1 OUT        # one file
bash make.sh --all OUT 16                             # all files, 16 processes
bash make.sh --names                                  # the names of all files
python3 program/write.py OUT --package NPRLF1 8       # a whole package, 8 processes
python3 program/write.py --check SUMS.tsv 64          # writes nothing, compares SHA-256 sums (module TAB sum)
```

One file takes one to two seconds; within a long list a file with records takes some hundredths of a second. All files together are 11 GB.

It needs Python 3.11 or later with numpy, and a C compiler (`cc`, or its name in `CC`) for one small file; or a library compiled before, its path in `SERIES_LIB`. It reads nothing outside this folder.

## What stands in the tables

A text consists of a frame and of the numbers of its records. The frame is the text with a mark in the place of every number of a record; long lines that occur in many files stand once in `data/lines.xz`. For each record the tables keep the root at the centre of its box (14 double numbers), the 14 radii, and 14 small numbers (the half-widths of its rectangle minus the plain formula `half_widths` in `program/forms.py`), for the list form 14 more bounds, and a short list of corrections, mostly empty.

`data/<package>.xz` is a chain of blocks of up to 1,500 files; `data/index.json` names for each block its first module, its place, the sizes of its seven parts and the number of its files. Each part is an xz stream of its own (`xz -dc` opens the whole file): names, forms and lengths; frames; roots; radii; small numbers; bounds; corrections. The numbers are stored as planes of bytes, see `block` in `program/write.py`.

**Everything else in a record is computed** from the equations of its chart (the list `FL` in the frame itself, or by the name of the chart in `data/equations.json.xz`), from its box and from the root (`program/branch.py`): the slopes, the Taylor coefficients by Newton's method on truncated polynomials, the inverse matrix, and its slopes by centred differences; the arithmetic itself is in `program/series.c` (with `fused_exact.h`). `program/forms.py` puts the numbers into the frame in the written form of the file. The files that hold no record are frames without marks: they are stored as they are.

Corrections are needed where a part of the root is so small that its last bits are lost in the text: 535 files of `NPRLF1` have some.

## Same bytes

The numbers were found in double precision, with the matrix routines of a numerical library whose last digits depend on the kind of processor. A letter in the tables says which kind a record was made with: `S`, with AVX-512 (153,621 records), or `H`, with AVX2 only (105,124 records). `program/series.c` writes out the steps of both kinds one by one, with fused products only where the library had them, so **every processor gives the same bytes**. numpy is used only for exact steps on whole tables (rounding, shifting, sorting into place).

**Checked.** All files were written out of this folder alone and compared with their SHA-256 sums, twice: once with the fused steps of the processor, once with `series.c` compiled for a processor without fused products (that step in software). 24,525 of 24,525 are the same both times.

The tables themselves were taken out of the texts: every text was taken apart, put together again out of its row, and compared byte for byte before its row was kept. The first makers' programs searched the roots by following them from known solutions; this folder does not repeat the search, it keeps its result.

## What does not repeat to the byte

`NPAMC1.FamQBV5b` has a head comment without a working note that stood there; Lean keeps such a head, so its compiled file has other bytes too. `data/new_sums.tsv` has the SHA-256 of the text of this folder and of the text as it was compiled. All other texts have the sum of the list of the Lean sources.

The heads of the files name the programs that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Versions

Tried with Python 3.14.4 and numpy 2.5.3; the program needs Python 3.11 or later. Lean 4.35.0, Mathlib at commit 56a005855ea1.
