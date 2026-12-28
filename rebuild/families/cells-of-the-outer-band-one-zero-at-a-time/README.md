# Certified cells in a part of the outer band, one zero at a time

One program writes the packages `BLZ` and `BLZE` of input 33 (30,208 files, 44 GB of text out of 62 MB of data).

**What the files say.** The masses are `1, m1, m2, m3`, the lightest one being 1; the unknowns are ten complex numbers that satisfy ten equations (`Z10`). For each of 35 zeros the last file of the zero proves (`piece_kill`): there is a closed set `T` of masses and unknowns, a tube, such that over every mass of a part of the outer band there is exactly one solution of the ten equations in `T`, and this solution has the property `T1P`. The part of the band is `1 <= m1 <= 29/3`, `m1 <= m2`, `512 m2 <= m3` with a wall for `m2`: `m2 >= 11/10` for 18 zeros, `m2 >= 269/200` for 14, `m2 >= 9/8` for 3.

`T1P` (`GBC127A1.TP.T1P`) says, for every placement of the four bodies that fits the ten numbers: if `y_k` is a square root of 1 / (centred position of body `k`), then for any signs `a_k`, `b_k` and any `u > 0` the sum of `m_k a_k y_k` plus `i u` times the sum of `m_k b_k y_k` is not 0.

* `<package>.<zero><chart>c<number>` (23,001 files): cells, twelve or twenty in a file, 320,455 in all. The masses enter through three small parameters, in two charts for each zero (`Lb2` and `Lb3`, or `Lc2` and `Lc3`). A cell is a small box of the three parameters with a polynomial for every unknown, an approximate inverse and radii, all as whole numbers. The kernel computes a row test over these numbers; from it follows that over every point of the box there is exactly one solution within the radii.
* `..P<number>` (2,563) and `..T` (70): the tree of the cells of one chart, in parts. At every wall between two cells it is tested that both hold the same solution.
* `..Ka<number>` (4,469) and `..K` (70): the property `T1P` at the solutions in the cells.
* `<package>.<zero>J` (35): the two charts joined, with one more cell where they meet.

## How it is called

    bash make.sh BLZ.Z1151b3c1026 OUT

writes `OUT/BLZ/Z1151b3c1026.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file of cells takes two to three seconds. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:BLZ.Z1213`.

* `program/band.py`: finds the module and writes it.
* `program/cells.py`: one cell. Newton steps from the recorded start point, the solutions at 729 points of the box, polynomials through them, an approximate inverse, everything rounded to whole numbers; then radii that pass the exact test; then the text of the cell.
* `program/numbers.c`, `program/fused_exact.h`: the steps in double precision, in a fixed order.
* `program/kernel.c`: the exact test in whole numbers, the same that Lean's kernel makes.
* `program/charts.py`: the equations in the four charts.
* `data/cells_<package>.<zero><chart>.xz`: a line for every file of cells, with number, box, start point (ten complex numbers) and setting (growth of the radii, smallest radius) of each cell. A small cell on a wall between two others starts from the value of a neighbour's polynomials there; this value is recorded in the same way.
* `data/matrices.xz`: the constant matrices of the fit.
* `data/short.xz`: the 7,207 texts of the other kinds as they are.
* `data/frame.json`: the first and last lines of a file of cells.

The boxes and the start points came out of a search that halved a box whenever its test failed. The search is not part of this folder.

## The same bytes on every machine

The polynomials are fits in double precision. They were first made with numpy on three kinds of processors, and the last digits of a matrix library depend on the processor: in which pieces a long sum is added, which products are rounded alone. `numbers.c` does every such step in the order that belongs to each kind, with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), and `matrices.xz` holds the constant matrices for each kind. So nothing depends any more on the processor, on a library or on its version. The kind belongs to the family: `BLZE.Z1064b3` and `BLZE.Z1224c3` were made on an Intel processor with AVX-512, `BLZE.Z1103b3`, `BLZE.Z1113b3` and `BLZE.Z1277c3` on one without AVX-512, the 65 others on an AMD processor with AVX-512.

Before the first cell the program solves a few small systems and holds the results against a sum. If a compiler changes the order of the operations, it says so and stops with code 3.

**Tested.** Every one of the 23,001 files of cells was made with this program on an AMD processor (Zen 4) under Python 3.13.5 and has the published SHA-256 (17 processor hours in all); the 7,207 short texts have it as well. One file in twenty, 1,177 from all families, was made on an Intel processor (Sapphire Rapids) under Python 3.14.4, and 157 files once more as a processor without the fused instruction makes them: all of them the same bytes.

## Compiling

Lean 4.35.0, options `-j 1 -DElab.async=false`. A file reads nothing but its imported modules. The head of every text names its first maker and program in short; these names mean nothing beyond that.
