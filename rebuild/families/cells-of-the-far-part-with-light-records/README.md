# Cells of the far part with light records

This folder writes 229,792 Lean files, byte for byte: all cells `NPAP1T.MMF3B..`, and all files of the packages `NPAST1`, `NPAST2`, `NPAST1M` and `NPAST1MR`. They are used in inputs 24 to 27. `MAP.tsv` says which kinds of files these are and what a file of each kind states.

## What the files say

A configuration in this part of the space of masses and shapes belongs to three real parameters, two mass numbers and one more (`w`, `q` and `t` in the files), and to a pair `(u2, u3)` of complex numbers, which belongs to a number U, a root of one polynomial. Here U is one of the two roots that are called far (`Fp` and `Fm`, or `p` and `m`, in the names). Once the root is chosen, seven more unknown complex numbers solve seven equations, and the library knows that these have at most 120 solutions. The files of one cell prove: **no configuration has its parameters in the cell and its number U on this root**.

* `UD` holds a tube around the root U over the cell, in which the root is unique.
* `L0`, `L1`, .. (light form) and `B0`, `B1`, .. (lists of whole numbers) hold the **records**, up to 15 a file, 920,124 in all. A record encloses one of the 120 solutions over a box of parameters: a polynomial of order three in the parameters, an approximate inverse of the derivative of the equations and its slopes, and 14 radii. The kernel computes with whole numbers (`decide +kernel`) that the enclosure holds exactly one solution, that this solution lies in a stated rectangle, and that the expressions named in the test are positive on it; one of them (`kill`) cannot be positive for a configuration. Where the records stand in `L<n>`, `B<n>` carries them over to the form that the closing file reads.
* `P0`, .. : tests for two solutions that lie close together; their records stand in other packages.
* `LU`, `PH`, `PD`, `PX_..`: the test of the root as an expression, and lists over all records of the cell.
* `Piece` shows that the records of the cell lie apart, so they hold all solutions, and joins them.
* `WCh..`, `WE`, `WQ<n>`, `WR<n>`, `WT<n>_<k>`, `WX<n>`: in 45 cells of `NPAST1` two solutions meet inside the cell. There a certificate encloses the pair (`WQ`), and its region is cut into small squares that are tested one by one (`WT`).
* `NPAST1M` and `NPAST1MR`: which cells cover one leaf of the tree that divides the whole region.

## How to call it

```
bash make.sh NPAST2.V4P.RLFpK116.P509S1.L7 OUT        # one file
bash make.sh --all OUT 16                             # all files, 16 processes
bash make.sh --names                                  # the names of all files
python3 program/write.py OUT --package NPAST1 8       # a whole package, 8 processes
python3 program/write.py --check SUMS.tsv 64          # writes nothing, compares SHA-256 sums (module TAB sum)
```

One file takes one to two seconds; within a long list a file with records takes some hundredths of a second. All files together are 38 GB.

It needs Python 3.11 or later with numpy, and a C compiler (`cc`, or its name in `CC`) for one small file; or a library compiled before, its path in `SERIES_LIB`. It reads nothing outside this folder.

## What stands in the tables

A text consists of a frame and of the numbers of its records. The frame is the text with a mark in the place of every number of a record; long lines that occur in many files stand once in `data/lines.xz`. For each record the tables keep the root at the centre of its box (14 double numbers), the 14 radii, and 14 small numbers (the half-widths of its rectangle minus the plain formula `half_widths` in `program/forms.py`), for the list form 14 more bounds.

`data/<package>.xz` is a chain of blocks of up to 1,500 files; `data/index.json` names for each block its first module, its place, the sizes of its seven parts and the number of its files. Each part is an xz stream of its own (`xz -dc` opens the whole file): names, forms and lengths; frames; roots; radii; small numbers; bounds; corrections (none was needed here). The numbers are stored as planes of bytes, see `block` in `program/write.py`.

**Everything else in a record is computed** from the equations of its chart (`data/equations.json.xz`, or the list `FL` in the frame itself), from its box and from the root (`program/branch.py`): the slopes, the Taylor coefficients by Newton's method on truncated polynomials, the inverse matrix, and its slopes by centred differences; the arithmetic itself is in `program/series.c` (with `fused_exact.h`). `program/forms.py` puts the numbers into the frame in the written form of the file.

The files that hold no record of this kind are frames without marks: they are stored as they are. That includes the certificates and tests of the pairs of solutions (`WQ`, `WT`).

## Same bytes

The numbers were found in double precision, with the matrix routines of a numerical library whose last digits depend on the kind of processor. A letter in the tables says which kind a record was made with: `S`, with AVX-512 (618,570 records), or `H`, with AVX2 only (301,554 records); 7,758 files hold records of both. `program/series.c` writes out the steps of both kinds one by one, with fused products only where the library had them, so **every processor gives the same bytes**. numpy is used only for exact steps on whole tables (rounding, shifting, sorting into place).

**Checked.** All files were written out of this folder alone and compared with their SHA-256 sums: 229,792 of 229,792 are the same. 20,211 of them were written once more on an Intel processor, and 8,009 with `series.c` compiled for a processor without fused products (that step in software): all the same.

The tables themselves were taken out of the texts: every text was taken apart, put together again out of its row, and compared byte for byte before its row was kept. The first makers' programs searched the roots by following them from known solutions; this folder does not repeat the search, it keeps its result.

## What does not repeat to the byte

In the 6,061 `Piece` files a plain comment named the maker of a condition; the name is taken out here, nothing else is changed. Lean does not store such comments, so the compiled files are the same. `data/new_sums.tsv` has for each of these modules the SHA-256 of the text as it was compiled and of the text that this folder writes. All other texts have the sum of the list of the Lean sources.

The heads of the files name the programs that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Versions

Tried with Python 3.14.4 and numpy 2.5.3; the program needs Python 3.11 or later. Lean 4.35.0, Mathlib at commit 56a005855ea1.
