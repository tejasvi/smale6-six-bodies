# Cells crossed by two curves of double solutions, written from the box and its division

This folder writes 13,544 Lean files: all modules `MACX1.<cell>.<file>`, that is 48 cells of 16 to 1,102 files. The texts have 8.8 GB together; here they come out of 93 KB of boxes and divisions and 2.8 MB of equations and start values. The files are used in inputs 24 to 27. The modules with other names that they import (`MACR1..`, `MACX0..` and so on) stand in other folders.

## What the files say

A cell is a box `w0 <= w <= w1`, `q0 <= q <= q1`, `t0 <= t <= t1` in three real parameters. Over such a box 120 solutions of a system of polynomial equations in seven complex unknowns are followed, all that there can be, and besides them a root `u` of one further equation. Where a test quantity is positive, the solution belongs to no point of the chart. The last file of a cell proves

> there is no point of the chart `CHTail.LC.LeadCoreS 1` with both signs -1 whose parameters lie in the box and whose root `u` lies in the tube of this cell

(the type is `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`; its fields `inBase`, `Rel` and `memU` hold the box, the relation between a point and its parameters, and the tube, and its field `H` is the statement).

What is special here: two curves of double solutions run through each of these boxes. On each of them two of the 120 solutions meet. So two pairs of solutions cannot be followed over the whole box, neither alone nor in a chart, and for each pair the box is divided. In a smaller box beside the curve each of the two solutions has a tube of its own; in a smaller box on the curve both lie in one tube, as the two roots of a quadratic equation whose coefficients are followed instead. The other 116 solutions have a tube over the whole box.

| file | number | content |
|---|---|---|
| `UD` | 48 | the tube around the root `u` over the box, and that it holds at most one root of the equation for `u` |
| `B0`, .., `B11` | 576 | ten solutions each (the last six): over the whole box there is a solution in the tube, at every point of the tube one of the test quantities is positive, and rectangles contain its coordinates |
| `S0`, `S1`, .. | 3,245 | up to four smaller boxes each, with one tube for each of the two solutions of a pair, and the same tests |
| `P0`, `P1`, .. | 9,586 | up to three smaller boxes each, with one tube for both solutions of a pair together, and the same tests for both |
| `K` | 41 | all smaller boxes of a pair joined to one record over the whole box that counts twice |
| `Piece` | 48 | 116 records that count once and two that count twice, 120 together, a test of every pair of them, and the theorem of the cell |

In the seven cells without a file `K` the last file names the smaller boxes itself. All numbers are integers over a power of two, and every test is computed in Lean's kernel (`by decide +kernel`). So nothing here has to be believed: a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh MACX1.X23_B0689xw1w1w1q1t1N2.Piece OUT     # all files of one cell (this one: 16 files, 11 MB)
python3 program/cells.py --list                          # the names of all cells
```

It needs Python 3 with numpy and a C compiler (`gcc`, `cc` or `clang`), on a processor of the x86-64 family with AVX2 and FMA, for 28 of the 48 cells one with AVX-512 (see below). `cells.py` compiles three small C programs into a temporary folder: Taylor models of order two and of order four in whole numbers (the Python programs beside them compute the same integers, much slower), and the absolute value and square root of complex numbers with fixed last digits. If the variable `CELLS_KERNEL` names a folder that holds the three compiled libraries already, they are taken from there. Python is started with `-I`, so numpy has to belong to that Python itself (a system package or a virtual environment, not `pip install --user`). `make.sh` uses one process for each processor, at most 8; the variable `CELLS_PROCESSES` sets another number. A cell with 16 to 21 files takes two to three minutes of one processor, the largest about five hours and 3 GB of memory; all cells together took 57 hours, that is 15 seconds a file.

## Where the data come from

`data/cells.tsv` has one line for each cell: its box, the start table, the two pairs of solutions, and for each pair a point near which they meet. `data/trees.tsv` says how the box is divided for each pair, one letter for a halving (`w`, `q`, `t`) and one for a smaller box (`S` with two tubes, `P` with one): 83,194 letters for 41,645 smaller boxes. The fields are explained at the beginning of `program/cells.py`. `data/start/` holds the equations of the five groups of solutions, the same in other charts, and 120 solutions at one start point in each table. The divisions were found by a search that halves a box until the tests pass; that search is not needed here and not part of this folder.

Nothing else is stored. For a cell the program follows the 116 solutions from the start point to the centre of the box by Newton's method (numpy, double precision), and the two pairs from the given point to the centre of each smaller box. Around each centre it computes a tube, tests the test quantity and all pairs, turns the tubes into exact integers, and writes the texts.

## Same bytes

Every cell has been written with these programs from this data, each by one call of `make.sh` in an empty environment, and every text was compared with the published list of SHA-256 sums: all 13,544 files are the same. After that run only the last step of `cells.py` was changed: a finished text gets its name when it is complete, so a stopped run leaves no short file under that name. With this step one cell was written by two calls at the same time (all 16 files are the same), and the two files in `samples/` came out the same.

The last digits come from double precision, and there they depend on the routines that numpy's linear algebra (OpenBLAS) chooses for the processor. The published texts of 20 cells have the digits of the routines for processors without AVX-512, those of 28 cells the digits of the routines for processors with it; the field `routines` in `cells.tsv` says which, and `cells.py` sets these routines. The first kind (`avx2`) runs on every newer processor too, the second (`avx512`) needs AVX-512. The absolute value and the square root of a complex number are computed as in the C library glibc 2.43 (`program/fast/same_digits.c`), and Python's `sum` of complex numbers as since Python 3.14. So AMD processors (Zen 4 and Zen 5) and an Intel processor (Sapphire Rapids) gave the same files in our tests, and so did Python 3.14.4 with glibc 2.43 and the system's Python 3.13.5 of Debian 13 with glibc 2.41.

All this holds for numpy 2.5.3 (with the OpenBLAS inside its package). Without AVX-512 the program stops for a cell of the second kind; with `--any-digits` it goes on with the routines at hand. Such a text has other last digits and a theorem of the same form, and Lean has to check it like any other.

The heads of the files name the program that wrote them and its maker (`maCross2, mx_text_v1`). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false --root=OUT -o FILE.olean OUT/FILE.lean`, with the compiled files that it imports on `LEAN_PATH`: first `UD`, then the files `B..`, `S..` and `P..`, then `K`, last `Piece`. While Lean compiles such a file it reads only the files that it imports and starts no other program. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).
