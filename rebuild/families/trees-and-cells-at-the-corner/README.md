# Trees and cells at the corner

The packages `LWF` and `LWZ` of input 33, without the names `LWZ.Z1266..`, `Z1295..`, `Z1324..`, `Z1331..` (they are made by another program). They belong to the masses near a corner of the outer band, where two of the three small parameters go to zero and five solutions of the equations stay close to one curve. The masses are given by three parameters (the charts `LW1K`, `LW1A`, `LW1Sm`, `LW1Sp`), the unknowns are ten complex numbers.

* `LWF.<box>c<k>`: up to 12 cells. A cell is a small box of the parameters with a polynomial for every unknown, an approximate inverse and radii, all as integers; `ok` says that over the cell there is exactly one zero within the radii (row test in integers, by `decide +kernel`), `kill` that this zero has the property `T1P` (GBC127A1.TP.T1P). `LWF.<box>k` holds the second form of that test for cells where the first one fails.
* `LWZ.<box>..`: for each of the five solutions the whole root box as a tree of such cells with the test of every wall between two of them: `q` the tree, `good` its test, `piece` (exactly one zero over every mass of the box) and `kill`. Large trees stand in parts, `..z<g>p<i>`; `..b2s<i>` are bridge cells, small cells across a wall that has no common point.

| names | boxes | program |
|---|---|---|
| `LWF.Gr<n>`, `LWZ.GKr<n>` | round the curve of the five zeros | `fam_g_v1`, `v2`, `v5` |
| `LWF.Cr<n>`, `LWZ.FKr<n>` | the corner itself; `E` at the edge of the region, `P` parts of a root box, `N` a zero with both signs of one unknown, `X` cut across cells, `k` kills | `emit_lwfam`, `emit_lwloc`, `emit_lwedge`, `emit_lwpart`, `emit_lwneg`, `emit_lwfast`, `tree_kill` |
| `LWF.Sr<n>`, `LWZ.FSr<n>`; `Rr`, `FRr`; `Nr`, `FNr` | the strip, the rim, and ten boxes of the strip with one zero in the other sign | `strip_v2`, `strip_v3` |
| `LWZ.Z1267..`, `Z1293..`, `Z1294..`, `Z1323..` | root boxes of the first four zeros | `emit_lw_v1`, `v2`, `split_tree` |

`split_loc` and `split_b2` write the large trees again in parts, with the same names and statements. `emit_lwfast` runs `emit_lwedge` or `emit_lwpart` with a faster search for the tree; six of the largest boxes were made so, in two editions of that search (`older` in `data/steps.tsv` names the first).

## How it is called

    bash make.sh LWZ.FKr195k OUT

writes `OUT/LWZ/FKr195k.lean` and all other files of the same root box. It needs a C compiler and `python3` with `numpy`. It reads nothing outside this folder (`INPUTS.tsv`: none). A box takes 2 seconds (the middle one of all), the longest 29 minutes, with 64 at a time on a busy machine. Many files at once: `PK2K=pk2k.so DIGITS=digits.so python3 program/write_files.py OUT @LIST LANES`, one module a line, with the two C files compiled as in `make.sh`.

* `program/write_files.py` finds the box of a module and runs its steps; `data/steps.tsv` names them: box, step, variant, kind of last digits.
* `program/kit/`: the polynomial and interval arithmetic in integers, in Python and (`pk2k_v1.c`) in C, the same integers that Lean makes; the search for trees; `digits.c`, `digits.py`: the steps in double precision, see below.
* `data/*.jsonl.gz`, `data/cells/`: the boxes: for every cell its centre, half widths, an approximate zero and degrees. They were searched: a cell whose test fails is halved. `boxes_from_50000.jsonl.xz` holds the finished cells of the boxes with numbers from 50000 on, one line a box.
* `data/fit.xz`: the constant matrices of the fits, a row for every kind of last digits.

## The last digits

The polynomials are floating-point fits. A matrix library chooses the order of its sums, and which products are fused with a sum, by the processor, the C library has its own last digits for the length of a complex number and for powers, and the last digits of the files follow. The files were made with `numpy` 2.5.3 and glibc 2.43 on processors of three kinds; `data/steps.tsv` names the kind of every step:

| in `data/steps.tsv` | made on |
|---|---|
| `amd512` | AMD with AVX-512 |
| `intel512` | Intel with AVX-512 |
| `avx2` | processors with AVX2 only |

`program/kit/digits.c` does every such step (values and derivatives of the equations, Newton's method, inverses, linear systems, long sums, the value of a cell at a point) in the fixed order of the kind, and the constant matrices stand in `data/fit.xz`. The few powers where that C library did not give the number rounded once stand in `data/powers.tsv`. So the published bytes come out on every processor of the kind x86-64, without a setting; tried with `numpy` 2.2.6 and 2.5.3 and with glibc 2.41 and 2.43. It has to be compiled with `-ffp-contract=off`, as `make.sh` does. `make.sh` tries the compiled files first and ends with code 3 and one sentence when a compiler does not keep the order.

In `digits.c` the order of the operations is that of OpenBLAS and `numpy` (BSD licence); `length.c`, the length of one complex number, is taken from the C library glibc (LGPL-2.1-or-later). Their notices stand in the heads of the two files.

## What was run

Every box was run with these programs as they stand here, on one machine (an AMD processor of the kind Zen 5, 64 processes, 20 processor-hours): 32,742 files of 4,093 boxes; 32,168 have the published SHA-256, the other 574 are the files `LWZ.FKr<n>P..` with the neutral phrase (see below). Of the 5,106 steps 2,227 are of the kind `intel512`, 1,066 `avx2`, 1,813 `amd512`. Every box was run a second time as an older processor would do it (`numpy` without AVX2 and AVX-512, `digits.c` without fused instructions): all the same. 1,113 files, drawn by lot over all ways of making a box, were written on an Intel processor, and 66 with `make.sh` in a plain Debian 13 (Python 3.13.5, glibc 2.41, g++ 14.2), once with `numpy` 2.5.3 and once with 2.2.6: all the same.

The other 59 files go out as texts (`texts.list`): the trees `LWZ.FKr596E..` of one box at the edge of the region. Its cells and its first tree are written by the program; the search for the other trees was run in a form that is not kept, and today's form finds other trees over the same cells.

The head of every text names its maker and program, as the published text does. In the files `LWZ.FKr<n>P..` one phrase of the stored head is written without a clock time (neutral head, the number of lines is the same); with the old phrase in its place every one of them has the published SHA-256, `data/new_sums.tsv` has, for each, the published SHA-256 and the one of the text as it is written here.
