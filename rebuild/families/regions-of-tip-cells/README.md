# Region files of the cells of the tip charts

This folder writes 106,771 Lean files, all modules `T9KFE.Tip<TYPE>W<BUNDLE>`. They stand in input 33, below `D3ASM1.LastThmR23`. The package `T9KFE` has 226 further files (the kits of the charts); these go out as texts, `texts.list` names them, and `MAP.tsv` says what each kind of file states.

## What the files say

The masses are three real numbers `m1, m2, m3`, each at least 1. A *chart* (`<TYPE>`, for instance `P4`, `N7`, `TK`) writes the equations of a central configuration of four bodies with the masses `1, m1, m2, m3`, over the complex numbers, as ten equations in ten complex unknowns, whose coefficients depend on three real chart parameters `n, s, g`. A *cell* is a box in these parameters. The light-cell module `PK2.T9C<BUNDLE>H` proves with a certificate that over every point of the box there is exactly one zero of the chart inside a stated region around a centre: for each unknown an interval for the real and one for the imaginary part.

A file here takes up to ten such cells. For each cell it repeats the exact box in a comment and states:

* `T`: the region tube, that is the box, the centre and the radii of the light cell, by name;
* `okc`: the integer facts of the tube, recomputed by the kernel from the centre `c` and the half widths `h` of the box;
* `facts`: `TubeFacts (tubeT T) (Mt T)`. The set of masses and unknowns that the tube cuts out is closed; it lies over the masses `Mt T` of the cell; with each solution of the original equations it contains all points nearby whose masses belong to the cell; and for fixed masses it holds finitely many solutions;
* in some charts `mt`: the masses of the cell are all masses, each at least 1, whose chart parameters lie in the box.

The files above prove for each solution in a tube that it meets one of the exclusion criteria of the library; what a criterion says stands there.

| modules | number | content |
|---|---|---|
| `T9KFE.Tip<TYPE>W<BUNDLE>` | 105,930 | cells with their boxes, as above |
| `T9KFE.TipB7EW<BUNDLE>` | 680 | the cells of a bundle of chart `B7` once more, over the masses with `0 < e <= (m1 - 1)^7 m2^3`, for every real `e`: `facts`, and `killI`, which treats each solution in the tube |
| `T9KFE.TipB7NUW<BUNDLE>` | 161 | the cells of a bundle of chart `B7N` once more, over the second domain of that chart |

## How to call it

    bash make.sh T9KFE.TipP5ZWZ1398SZP5ZA001 OUT     one file
    bash make.sh --list NAMES OUT                    every module named in the file NAMES
    bash make.sh --all OUT 8                         all files, 1.9 GB, here on 8 processors, 13 seconds
    bash make.sh --sums 8                            module and SHA-256 of its text for all files, writes nothing
    bash make.sh --names                             the names of all modules

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing outside this folder is read.

## Where the data come from

`data/cells.tsv.zst` holds one line for each bundle and one for each of its 1,060,097 cells: the index, the name of its place in the subdivision, and the six fractions of its box. `data/forms.tsv` holds the 22 forms of the texts: which program wrote the head, and which optional theorems follow. `program/region_texts.py` explains each field at its beginning.

The boxes were found once by a search that halves a box until the certificate of its light cell passes an exact test. That search is not needed here. The text of a region file does not depend on the digits of the certificate, only on the box; the digits stand in the light-cell modules.

In 57 files the comment of a cell gives no box, because these texts were written again out of the compiled files; their lines hold centre and half width in place of the box. The 97 files of chart `P5H` hold one more number list a cell: a disc for the test that one unknown has positive real part.

## Same bytes

All 106,771 texts were written with this program from these tables and compared with the published list of SHA-256 sums of the Lean texts: every one has the sum of the list. As a control one digit was changed in the lines of six modules of different forms, and each time the sum of the text changed. The check of all sums takes 7 seconds on four processors.

The heads of the files name, by short words, the programs that wrote them first and the maker of a lemma. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`, about three processor seconds a file. Lean reads nothing but the imported modules while it compiles such a file.
