# Cells in three parameters, with 120 solutions each

This folder writes 142,456 Lean files: all modules `NPAMH1.<group>.<cell>.<file>`, that is 17,807 cells of eight files. (The 30 other modules that begin with `NPAMH1` stand in the library.) The files are used in inputs 24 to 27.

## What the files say

A cell is a box `w0 <= w <= w1`, `q0 <= q <= q1`, `t0 <= t <= t1` in three real parameters. Over such a box 120 solutions of a system of polynomial equations in seven complex unknowns are followed, in five groups (`PNa`, `PNb`, `PNeP`, `PNeM`, `PNf`), and besides them a root `u` of one further equation. The last file of a cell proves

> there is no point of the chart `CHTail.LC.LeadCoreS 1` whose parameters lie in the box and whose `u` lies in the tube of this cell

(the type is `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`, the statement its field `H`). The union of the cells covers a part of the parameter region, and the files above put them together.

| file | number | content |
|---|---|---|
| `UD` | 17,807 | the tube around the root `u` over the box, with a cubic centre, and that it holds one root only (`hUq`) |
| `B0` .. `B5` | 106,842 | 20 of the 120 solutions each: a tube around the solution over the whole box (a Krawczyk test with Taylor models of order 4), a test quantity that is positive on it, and rectangles that contain some of its coordinates |
| `Piece` | 17,807 | the 120 records together, a test of every pair of them (`pairsOK`), and the theorem of the cell |

Seven of these files, `UD` and `B0` .. `B5` of the cell `NPAMH1.PCUS914.C6296sw1t1t0w0q0N1`, also stand in the library of this package, with the same SHA-256 sums as this folder writes them. The map of the whole package (the `MAP.tsv` beside `rebuild.py`) counts these seven with the library, so it gives this folder 142,449 files: `UD` 17,806, `B0` .. `B5` 106,836, `Piece` 17,807. The table above and `MAP.tsv` in this folder give what the program writes.

All numbers are integers over 2^80, only the ends of the boxes are fractions, and every test is computed in Lean's kernel (`by decide +kernel`, a few small ones `by decide`). So nothing here has to be believed: a number with which a test fails makes Lean refuse the file.

## How to call it

```
bash make.sh NPAMH1.PA859.C1056N1.Piece OUT     # the eight files of one cell (8.5 to 12 MB)
python3 program/cells.py --list                 # the names of all cells
```

It needs Python 3 **with numpy**, on a processor of the x86-64 family. `make.sh` takes the first `python3` in `PATH`; if that one has no numpy, name another: `PYTHON=/path/to/python3 bash make.sh ...`. One cell takes about 44 seconds of one processor for the ways `u4`, `sign` and `cubic` (field `way` in `data/cells.tsv`; 14,658 cells, and about 105 seconds for the 770 of them that start beside the pole of a chart), about 120 for `pole` and `root` (2,764 cells) and about 219 for `root-straight` (385 cells). These are the middle values over all cells on one recent machine of AMD whose 96 processors were all at work. With `--steps 4` up to four steps of a cell run side by side: three cells took 13, 29 and 52 seconds by the clock when that machine was free. A C compiler (`gcc`, `cc` or `clang`) should be there: the slow integer parts are done by two small C programs, and a third one takes care of the last digits (see below); `cells.py` compiles them into a temporary folder; without one, or with `--plain`, Python computes the same integers much more slowly (one cell of the way `sign` took 19 minutes by the clock with four processors, on a busy machine). If the folder named in `CELLS_FAST` holds the compiled programs (and `kt4run_v1.py`, `gk_tm2_v3.py`) already, they are taken from there. The folder reads nothing from outside, no text of another family and no file of another folder (`INPUTS.tsv`: none).

Several calls may run side by side into one `OUT`, also for files of the same cell: the first one writes the eight files, the others wait and find them. A file comes to its place in one step, so nobody reads a half of it.

The program ends with code 0 when a cell was written under conditions under which every cell that we tried had the published sums. It ends with code 3 and one sentence when the cell was written but other last digits are possible: with `--any-digits`, with another version of numpy, or without a C compiler on a system whose C library is older than glibc 2.43. Two cases it does not notice: no C compiler on a system with glibc 2.43 or later in the ordinary build for x86-64 (an ordinary Ubuntu 26.04, for instance), and a temporary folder (`TMPDIR`, or `CELLS_FAST`) whose path has a space or a colon in it, because the loader then leaves out the third C program. In both cases some files `B0` can have other last digits. So have a C compiler at hand and a temporary folder without such signs in its path.

## Where the data come from

`data/` holds the equations of the five groups (`gen_NR_MM_K.json`, the same in other charts in `INV23LX_PNa_v1.json`, `gen_NR_MM_B2U_v1.json`, `red_PNeP.json`, `red_PNf.json`), the 120 solutions at a few start points (`conv_*.json`), and one line for each cell (`cells.tsv`; the fields are explained at the beginning of `program/cells.py`). The boxes were found by a search that divides a box until the tests pass; that search is not needed here and not part of this folder.

A cell is made in three steps. The 120 solutions are followed from a start point to the centre of the cell by Newton's method (numpy, double precision). Around each solution a record is built and tested in exact integers, with the same rules as in Lean. The emitter writes the texts.

## Same bytes

All 142,456 files were written with these programs from this data and compared with the published list of SHA-256 sums of the Lean texts: 142,456 are the same. This run was made under Debian 13 with its own Python 3.13.5, glibc 2.41 and numpy 2.5.3 from the public package, on one machine of AMD with AVX-512. An earlier edition, before the two helpers `complex_sum.py` and `same_digits.c` were added, had given the same 142,456 files. 11,875 cells carry `avx512` and 5,932 carry `avx2` (see the next paragraph). 718 cells, all 648 of the way `pole` and 70 of the way `root`, were computed with fewer steps on the way from the start point; the field `start` says it (`M30`).

The last digits of the solutions come from double precision, and there they depend on which routines numpy and its linear algebra choose for the processor. The cells were computed on many machines. The field `digits` in `cells.tsv` says for each cell whether its processor had AVX-512, and `cells.py` sets the same routines (`OPENBLAS_CORETYPE`, `NPY_DISABLE_CPU_FEATURES`). Cells with `avx512` need a processor that has AVX-512, of AMD or of Intel; on another one the program writes no text of such a cell and says why. With `--any-digits` a cell is written with the routines at hand. Its texts then have other last digits, so they are not the published files, but they state the same theorems. Four such files, from four cells, were written on a processor of AMD without AVX-512: Lean accepted all four, and also the published files that stand directly above them. Files of one cell compare numbers with each other, so take all eight from one machine.

The versions count too, and the programs take care of two of them. The files were first written with Python 3.14.4, numpy 2.5.3 (with the OpenBLAS inside its package) and glibc 2.43 in the build of Ubuntu 26.04 for x86-64-v3. Before Python 3.14 `sum()` adds complex numbers without a correction; `program/complex_sum.py` adds them as Python 3.14 does. The ordinary builds of glibc, that of version 2.43 too, round the absolute value of some complex numbers differently; `program/fast/same_digits.c`, written from published formulas, computes it with the last digits of the build for x86-64-v3 (it needs the C compiler; without it 3 of 40 cells had another file `B0` under Debian 13 with glibc 2.41). Another version of numpy may give other last digits.

Another hand tried the folder as it is here, with files drawn by lot: on an Intel processor with AVX-512 12 of 12 files had their published sums; on a processor of AMD without AVX-512 5 of 16 had them, and for the 11 others the program wrote nothing and said that they need AVX-512. An earlier edition with the same calculation, in which only `same_digits.c` was another text, wrote 184 cells from all 63 groups with Python 3.14.4 and glibc 2.43: every file had its published sum.

The heads of the files name the first maker and program (`npaMMHi1 npamh_emit_v1`, `npaMMHi1 npamh_emit_b2u_v1`, `hpAL2r1e1 npamh_emit_v5c` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -j 1 -DElab.async=false --root=OUT -o FILE.olean OUT/FILE.lean`, with the compiled files that it imports on `LEAN_PATH`: first `UD`, then `B0` to `B5`, then `Piece`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
