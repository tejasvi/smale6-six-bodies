# Single cells: tests, tube theorems and pieces, input 33

This folder writes 17,720 Lean files, modules whose names begin with `T9PH2.CB` and end with the number of a cell and one of the letters K, R, T, N. They are used in input 33, below the theorem `D3ASM1.LastThmR23`.

## What the files say

Near the edge of the space of masses (here `512 m2 <= m3`) the equations are written in charts in which the solutions can be followed up to the edge. A cell is a small box of the three parameters of a chart together with one certified solution over the whole box: a centre (a polynomial in the parameters), an approximate inverse matrix and two lists of radii. These numbers stand in a data file of the cell, for instance `T9PH2.CB.CpA.CBO0054pAx001`; the files of this folder prove what the numbers claim.

| kind | letter | files | content |
|---|---|---|---|
| start | K | 4,398 | three small tests of a cell ahead of the main test: the program that evaluates its equations is well formed (`prog_ok`), the polynomials of the three parameters use only monomials of the kit (`hpcs`), and there are as many equations as unknowns (`out_len`) |
| main | R | 4,398 | the main test of a cell, one evaluation in whole numbers (`check_row_rin`): in every real row the bound for the value at the centre, multiplied by the approximate inverse matrix, plus the bounds for what this matrix leaves of the slopes over the box times the radii, is smaller than the radius and at most the inner radius |
| tube | T | 4,398 | what follows from these tests, over every point of the box of parameters: the equations of the chart have exactly one solution in the box around the centre (`tube`), and it lies in the smaller box of the inner radii (`loc`) |
| piece | N | 4,140 | the cell as a finite piece over its closed set of masses: `piece`, predicate `PieceF` |
| whole | N | 386 | one cell in one file: its numbers (centre, approximate inverse matrix, radii), the three kinds of tests and theorems above, and its piece |

A cell is found in this folder under one name with several letters. `T9PH2.CB.CpA.CBO0054pAx001K`, `..R` and `..T` belong to one cell, its piece is `T9PH2.CB.CpAC.CBO0054pAx001N` (the package has a C at the end). For the 258 cells of the packages `BLZ1PN` and `BLZ1PF` the piece is stated in modules of another family.

`PieceF T M` says: `M` is a closed set of masses, and over every mass of `M` the set `T` holds finitely many solutions of `Z10`, ten polynomial equations in ten complex unknowns, which stay bounded near every mass of `M`; `T` itself is closed, lies over `M`, and every solution in it is an inner point of `T` over `M`.

## How to call it

```
bash make.sh T9PH2.CB.CpA.CBO0054pAx001T OUT     # one file
bash make.sh all OUT                             # all files
bash make_many.sh NAMES OUT 8                  # the files that the file NAMES names, one name a line; 8 processes
```

It needs Python 3 without further packages (used with 3.13 and 3.14). Nothing is read outside this folder.

## What the program does

The texts of one kind differ only in names and numbers. `data/` holds the templates and, for every file, its row in a table: a word, a number, or a whole list of numbers. A word that follows from the module name, or that stands twice, is not repeated in the table. `program/write_texts.py` puts the row into the template; its head explains the format. There are 275 templates and 18 MB of tables for 122 MB of text; nearly all of the tables are the numbers of the 386 cells that stand in one file each, the other 17,334 files take less than 0.2 MB.

## Where the numbers come from

They were searched, not derived. The space of the parameters was cut into boxes until a program found for every box a solution, its expansion in the three parameters, an approximate inverse matrix and radii with which the main test holds. Nothing about this search enters the proof: Lean checks the test again, and a wrong number would be refused. The search is not needed to write the texts and is not part of this folder.

## Same bytes, and a neutral head

All 17,720 files were written with this program from this data, by `make.sh all` and by `make_many.sh` with all names, and compared with the published list of SHA-256 sums of the Lean texts: 17,334 are the same. In the other 386 files, the kind `whole`, a maker's name was taken out of one plain comment near the head, with the same number of lines; everything else is unchanged. `data/neutral_sums.tsv.xz` gives their names and the SHA-256 of the text as it is written here. Lean does not keep plain comments, so this change is not seen in the compiled file. With the old words in place every one of them has the sum of the list too. The map says "plain comment changed".

The heads of the files name the programs that wrote them first and their makers (`emit_lean1_v2.py`, `cb_prep_v1.py` and similar). These short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. To compile a file, Lean needs the files that it imports: the library, the chart of the package and, for the kinds K, R and T, the data file of the cell; these data files are written by the folder of the certificate program. None of the files was compiled again for this folder; only the texts were compared. No file reads or starts anything else while it compiles.

## What does not repeat to the byte

Nothing known.
