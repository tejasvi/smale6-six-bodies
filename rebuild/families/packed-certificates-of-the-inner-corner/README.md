# Packed certificates of the inner corner

7,283 Lean files of the package EQCZ (input 3). 7,040 of them, `EQCZ.CCert.<chart>_k0_b<number>`, hold certificates: 112,503 in all, sixteen a file. `program/make_batch.py` writes them again from two tables. The other 243 files (`EQCZ.TMD.*`, `EQCZ.TEv.*`) hold the equations of the charts as expression trees and the proof that these trees are the equations; their texts are stored in `data/trees_as_texts.tar.zst` (40 MB plain, .2 MB packed). 34 of the 243 stand in the library too.

`bash make.sh MODULE OUT` writes one file, `bash make_many.sh NAMES OUT` all files of a list, one process a processor (`LANES=<n>` for fewer).

## What a certificate says

A chart describes the neighbourhood of the corner rho2 = 1, rho3 = 1, tau = 0 of the parameters of a class, blown up by three real numbers `lam`, `p1`, `p2`: in the patch `T` tau = lam^2, rho2 - 1 = lam^2 p1 and rho3 - 1 = lam^2 p2, in the patch `U` rho2 - 1 = lam^2, tau = lam^2 p1 and rho3 - 1 = lam^2 p2. The files here have lam from 0 to 1/64. Seven complex unknowns solve seven equations. A certificate belongs to a small box of the parameters. It holds the root at the middle of the box, its first derivatives, one radius for the real and one for the imaginary part of each unknown, and an approximate inverse of the matrix of derivatives (860 whole numbers at the scale 2^80, packed into one natural number). The kernel computes the test `kcheckT` with these numbers and it answers yes: then the tube around the root holds exactly one solution for every point of the box.

There are 24 charts: three classes (`mix1`, `mix2`, `mix3`), two patches (`T`, `U`) and four forms of the unknowns (`PLAIN`, `PLSE`, `PLSD`, `COLL`).

## The tables

- `data/modules.tsv`: for every file its certificates in order. `4072:0110` means the box that one reaches from cell 4072 of the chart by four halvings of `lam` (first, second, second, first half); after four halvings of `lam` a digit 0 to 3 names a quarter of `p1`, `p2`. In the charts `COLL` the quarters come first. A dash means the whole cell.
- `data/cells.tsv.xz`: the 29,323 cells that occur: six edges and a start value for the seven unknowns at the middle of the cell. The start values were found by a search and followed from cell to cell. Nothing about them has to be believed: the program goes to the root by Newton's method, and a wrong start value would only give another root.
- `program/chart_<name>.py`: the seven equations of a chart as formulas, their derivatives, and the same equations as trees (the trees that Lean has in `EQCZ.TMD`).

`program/make_batch.py` explains at its beginning how a certificate is computed, `program/exact_test.py` repeats the test of the Lean checker with the same whole numbers; the radii are the first ones for which it passes.

## Same bytes

The program computes in decimal arithmetic with 34 digits (mpmath), in a fixed order, not with the floating-point numbers of the processor. So the files repeat to the byte on every machine. All 7,283 texts were written by this folder and compared with the list of the Lean sources, every one has the same SHA-256.

The heads of the files name their maker and the program that wrote them first. These short names stay, because Lean keeps such a head inside the compiled file.

## Versions, time, options

Python 3 with mpmath 1.3.0 (tried with Python 3.14.4), and `zstd` for the 243 stored texts. A file of sixteen certificates takes about eight seconds on one processor, all 7,040 some 16 processor hours. Lean 4.35.0 with `--threads=1 -DElab.async=false`. The program reads nothing outside of this folder (`INPUTS.tsv`: none). Lean reads nothing but the imported files while it compiles these.
