# Near cells in three parameters, written from their box alone

This folder writes 52,639 Lean files: all modules `MACWR.<cell>.<file>`, that is 2,046 cells, most of them of 20 to 40 files. The texts have 63 GB together; here they come out of 170 KB of boxes and 5 MB of equations and constant tables. The files are used in inputs 24 to 27. The modules with other names that they import (`MACW1..`, `MACW1K..` and so on) stand in other folders.

## What the files say

A cell is a box `w0 <= w <= w1`, `q0 <= q <= q1`, `t0 <= t <= t1` in three real parameters. Over such a box 120 solutions of a system of polynomial equations in seven complex unknowns are followed, all that there can be, and besides them a root `u` of one further equation. Where a test quantity is positive, the solution belongs to no point of the chart. The last file of a cell proves

> there is no point of the chart `CHTail.LC.LeadCoreS 1` with both signs -1 whose parameters lie in the box and whose root `u` lies in the tube of this cell

(the type is `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`; its fields `inBase`, `Rel` and `memU` hold the box, the relation between a point and its parameters, and the tube, and its field `H` is the statement). These cells lie where solutions grow large or come close to each other. So a solution may be followed in one of several charts, two solutions that come close to each other may share their tubes and count twice, and a cell may be cut into smaller boxes with one piece each.

| file | number | content |
|---|---|---|
| `P` | 2,046 | the expression of one more test quantity for each group of solutions (definitions only) |
| `UD` | 2,046 | the tube around the root `u` over the box, and that it holds at most one root of the equation for `u` |
| `L0`, `L1`, .. | 32,736 | up to ten solutions each: a tube around the solution over the whole box, and the integer tests on it |
| `G0`, .. or `H0`, .., `G_L0`, .. | 9,172 | from these tests: over the whole box there is a solution in its tube, at every point of the tube one of the test quantities is positive, and rectangles contain its coordinates |
| `N0_0`, .., `G_N0_0`, .. | 1,196 | the same for solutions that need smaller boxes |
| `X0C`, `X0T0`, .., `X0R`, `X0E` | 2,047 | a pair of solutions that come close to each other, in common tubes over parts of the box |
| `Piece`, or `S0.Piece`, `S0.E`, `S1.Piece`, .. | 3,396 | the 120 records together, a test of every pair of them, and the theorem of the cell or of each of its smaller boxes |

All numbers are integers over a power of two, and every test is computed in Lean's kernel (`by decide +kernel`). So nothing here has to be believed: a wrong number would make Lean refuse the file.

## How to call it

```
bash make.sh MACWR.A2U_W1879Q170T44N1.Piece OUT     # all files of one cell (most cells: 25 to 30 MB)
python3 program/cells.py --list                      # the names of all cells
```

It needs Python 3 with numpy and a C compiler (`gcc`, `cc` or `clang`), on a processor of the x86-64 family with AVX-512 (see below). `cells.py` compiles three small C programs into a temporary folder: the tube test in whole numbers, a matrix product with a fixed order of the sums, and the absolute value and square root of complex numbers as the C library glibc 2.43 computes them. If the variable `CELLS_KERNEL` names a folder that holds the two compiled libraries already, they are taken from there. Python is started with `-I`, so numpy has to belong to that Python itself (a system package or a virtual environment, not `pip install --user`). Most cells take two to ten minutes of one processor, the longest 45, and about 150 MB of memory; all together took 200 hours on well filled machines, that is 14 seconds a file.

For 67 cells `make.sh` writes more files than the published list has (594 in all, 85 at most): they belong to smaller boxes that the proof does not use, because another cell covers the place. The other way round, the search leaves a few small boxes open in some cells; then a cell of the same name with one or two letters more (`d`, `e`, `g0`, ..) covers them.

## Where the data come from

`data/cells.tsv` has one line for each cell: its box, the start table, the way (which search and which emitter), the options of the search and the smallest radius for the tube around `u`. The fields are explained at the beginning of `program/cells.py`. `data/start/` holds the equations of the five groups of solutions, the same in other charts, and 120 solutions at one start point for each of two tables; `data/charts/` the equations of a further chart, for solutions that grow large. The boxes were found by a search that divides a box until the tests pass; that search is not needed here and not part of this folder.

Nothing else is stored. For a cell the program follows the 120 solutions from the start point to the centre of the box by Newton's method (numpy, double precision), chooses a chart for each of them, computes a tube over the whole box, tests the test quantity and all pairs, and looks for smaller boxes, common tubes or another chart where a test fails. Then the emitter turns the tubes into exact integers and writes the texts.

## Same bytes

Every cell has been written with these programs from this data, each by one call of `make.sh` in an empty environment, and every text was compared with the published list of SHA-256 sums: all 52,639 files are the same. After that run only the last step of `cells.py` was changed: a finished text gets its name when it is complete, so a stopped run leaves no short file under that name. With this step one cell was written by two calls at the same time (all 21 files are the same), and the three files in `samples/` came out the same.

The last digits come from double precision, and there they depend on the routines that numpy's linear algebra (OpenBLAS) chooses for the processor. `cells.py` sets the routines for processors with AVX-512. What still depended on the machine is done in a fixed way: one constant matrix comes from a table, and long sums are cut into pieces of 256 or 128, as the field `piece` in `cells.tsv` says (`program/cells/digits.py`); the absolute value and the square root of a complex number are computed as in glibc 2.43 (`program/cells/same_digits.c`). So AMD processors (Zen 4 and Zen 5) and Intel processors (Sapphire Rapids) gave the same files in our tests, and so did Python 3.14.4 with glibc 2.43 and the system's Python 3.13.5 of Debian 13 with glibc 2.41.

All this holds for numpy 2.5.3 (with the OpenBLAS inside its package). With numpy 2.2.6 the last digits are others. Without AVX-512 the program stops; with `--any-digits` it goes on with the routines at hand. Such a text has other last digits and a theorem of the same form, and Lean has to check it like any other.

The heads of the files name the program that wrote them and its maker (`maw_emit_v5, maCross2` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false --root=OUT -o FILE.olean OUT/FILE.lean`, with the compiled files that it imports on `LEAN_PATH`: first `P`, then `L0`, `L1`, .., then `UD`, the files `G..`, `H..`, `N..` and `X..`, last `Piece` (or `S0.E`, `S0.Piece`, ..). While Lean compiles such a file it reads only the files that it imports and starts no other program. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).
