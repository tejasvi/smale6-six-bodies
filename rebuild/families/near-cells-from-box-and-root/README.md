# Near cells, written from their boxes and roots

This folder writes 49,022 Lean files of the family `NPAMM1`; `MAP.tsv` says what each kind of file states. They stand below the
theorem `G1NPA.TOP.MAV1`. The other 29,352 files of the family, the cells `NPAMM1.PKN..` and `NPAMM1.PQN..`, are in the folder
`order-four-records-from-starting-points`, and its 15 general modules `NPAMM1.<Name>` are in the library.

## What the files say

The region is cut into cells. A cell is a box `w0 <= w <= w1`, `q0 <= q <= q1`, `t0 <= t <= t1` in three real parameters. Over such
a box 120 solutions of polynomial systems in seven complex unknowns are followed, in five classes (`FNR.PNa`, `PNb`, `PNeP`, `PNeM`,
`PNf`), and besides them a root of one further equation.

| file | number | content |
|---|---|---|
| `R0` .. `R3` | 24,468 | 30 solutions each. For every solution a tube over the whole box (centre, slopes in the parameters, 14 radii), and tests in Lean's kernel: the tube holds a solution for every parameter of the box, two quantities have no zero in it, and two more are positive there: one that belongs to the class, one that compares with the tube of `UD` |
| `UD` | 6,121 | the tube of the root of the further equation, the test that it holds one, and the parameter boxes of the five classes |
| `Piece` | 6,121 | the 120 solutions together and a test of every pair of them. It gives an object of the type `RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`: no point of the chart `LeadCoreS 1` with its parameters in the box of the cell has its pair `(u2, u3)` in the tube of the cell |
| `RAN<n>`, `RBN<n>`, `HBN<n>`, `HRB<n>` and `RRaM`, `RRaP`, `RRbM`, `RRbP`, `HFBM`, `HFBP` | 12,106 | owners: for one leaf of a tree over the parameters and one of four slots (N1, N2, F+, F-): every root pair of the leaf that passes the test of the slot lies in one of the named cells (`HRB`, `HFB`: several leaves in a file) |
| `RTA`, `RTB`, `RTH`, `RTJ` | 164 | routes: a leaf of the tree is closed by its four owners, up to forty leaves in a file |
| `V4N.*.B<n>` | 42 | four cells (`V4N`) are of another kind: some solutions are followed over two parts of the box, and the records have order four, up to 15 in a file. These 42 files are stored as they stand |

All numbers of the tubes are whole numbers in units of 2^-80, and every test is computed in Lean's kernel (`by decide +kernel`). A wrong
number would make Lean refuse the file, so nothing in this program has to be believed.

## How to call it

```
bash make.sh NPAMM1.PHN1W3.P100.R0 OUT         # one file, about one second
LANES=8 bash make.sh all OUT NPAMM1.PHN1W3     # every file of a group (the first two parts of the name)
LANES=8 bash make.sh all OUT                   # all files, 17 GB, about three hours of one processor in all
```

It needs Python 3 with numpy, and reads nothing outside this folder. If the `python3` of the system has no numpy, name another one in
front: `PYTHON=/path/to/python3 bash make.sh ..`

## How it works

1. Every text is a template with its row of a table (`data/texts`, `program/fill.py`): 12 MB for all files.
2. In the files `R` the long numbers are not stored. They follow from the equations of the class (`data/charts/rows.json.xz`), the
   box, and THE SOLUTION AT THE CENTRE OF THE BOX AS 14 DOUBLE NUMBERS: `program/branch.py` computes in double precision the slopes, the
   inverse of the matrix of derivatives and its slopes (centred differences, Newton's method at six neighbouring points), rounds them
   to whole numbers, and `program/records.py` writes them. Stored are the 14 numbers and 14 radii of every solution (`data/records`,
   105 MB; the format is explained at the beginning of `program/write.py`).
3. In 492 files, cells that begin at `w = 0` and a few beside them, some coordinates of the solutions are so small that their last
   bits do not stand in the text. There 28,264 small differences are stored too.

## Where the data come from

The boxes were found by a search that divides a box until all tests pass. A known solution was followed by Newton's method to the
centre of every box, and the radii were enlarged until the integer test held. That search is not part of this folder: its results are
read back out of the finished files and written again. The proof does not need it.

## Same bytes on every processor

All 49,022 texts were written with this folder and compared: 48,490 have the SHA-256 of the list of the sources, 532 the one in
`data/new_sums.tsv` (see "neutral head"), and none differs. One digit changed on purpose in one record was found, in that file and no other.

The files were made with numpy 2.5 on processors with AVX-512, and the last digits of `numpy.linalg` depend on the processor.
`program/small_matrices.py` therefore writes the inverse, the linear systems and the products of the small matrices out in single steps, and
`program/branch.py` does the same for the product of complex numbers where numpy has no fused steps (processors before about 2013). So no
setting is needed. Under Debian 13 with its own Python 3.13.5 and numpy 2.5.3 the same 63 files `R`, drawn by lot, had the right bytes
with all steps of the processor, and again with AVX2 and AVX-512 switched off in numpy.

neutral head: in 532 files some words of a comment that do not belong here are left out, with the same number of lines (528 files
`HRB<n>`, `HFBM`, `HFBP` at the end of the first comment; 4 files `Piece` of `V4N` in a line `-- condition 1`). `data/new_sums.tsv` has one
line for each of them: module, SHA-256 in the list of the sources, SHA-256 of the text as it is written here. All others have the
SHA-256 of the list.

The heads of the files name the first maker and program of each form. These short names have no other meaning; they stay because
Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. First `UD`, then `R0` .. `R3` (or the `B` files), then `Piece`, then the owners, then the
routes. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data
file and start no program.
