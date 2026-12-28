# Signs, split row tests and charts beside the certified cells, as texts

These are texts, not a program: 433,200 Lean files of the packages PK2 and PKC, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each kind with the list of its names in `names/`. The numbers of the cells themselves come from the folder tube-cells, their prologues, row tests and tube theorems from the folder tube-cells-fixed-parts.

## What a file says

- 275,755 files `names/signs-positive.txt.xz`: the expressions of the list named in the file have positive real part at every parameter point and at every point of the box of a certified tube (theorem pos).
- 97,793 files `names/signs-nonzero.txt.xz`: the expressions of the list named in the file are not zero at any parameter point and any point of the box of a certified tube (theorem nz).
- 41,151 files `names/row-tests-in-parts.txt.xz`: a part of the row test of a certified cell: its literals, the residual stage, one group of columns, the parts joined to the whole test, or the prologue of the cell.
- 8,083 files `names/facts-of-cells.txt.xz`: what the coverings need of certified cells, taken from the theorems of the file it imports without checking a certificate again: the tube facts for one kit, kill tests and signs, bounded solutions, one exact point for two cells that touch.
- 5,960 files `names/joined-programs-of-charts.txt.xz`: a system of equations for the shorter form of the cells: a light copy of its program, the program in which equal parts are joined with the proof that both give the same values (cse), and facts needed once for each such system.
- 2,961 files `names/charts-and-expressions.txt.xz`: a system of equations, or a list of expressions over the same unknowns, as a straight-line program, with the proof that it is well formed (hwf, hout).
- 1,497 files `names/pair-tubes.txt.xz`: one certified tube around a pair of solutions: its numbers, or one part of its test by the kernel (rows, slopes, residual, exclusion, signs).

## Size

1,623 MB plain, 222 MB packed. The packs are sorted by name (zstd with a window of 128 MB); the table `TEXTS.tsv` beside them has the SHA-256 of each text as it is packed.

## Where the numbers come from

The signs and the row tests hold integers that were found in floating point and rounded. The proof uses only the integers that stand in the files and the tests that Lean computes on them. The programs that wrote the files are not in this folder.

## What Lean reads while it compiles such a file

The imported modules, nothing else: for a sign or a part of a row test the file with the numbers of its cell. The time is that of the kernel's computation, from below a second to some minutes for a row test.

## Heads

The first comment of many files names the program that wrote it and a working name of its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.
