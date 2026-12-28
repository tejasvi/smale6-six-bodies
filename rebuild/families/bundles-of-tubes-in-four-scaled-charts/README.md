# Bundles of tubes in four scaled charts

This folder writes all 1,004 Lean files of the package `E3SWKP`. They are used in input 33, below the last theorem `D3ASM1.LastThmR23`, by the packages `E3SWR`, `E3HWF`, `E3SWT` and others.

## What the files say

The equations are those of the central configurations of four bodies, written in charts with eleven complex unknowns and three real parameters `w`, `s`, `c`. `program/charts.py` holds them. There are four charts: two sides of a surface (`CS..` with `1 - s^2`, `CN..` with `1 + s^2`), each with two ways to scale the unknowns with powers of `w` (`Z2`, `Z5`). `CNZ5V4` has the same polynomials as `CNZ5V3`, written with `g = c w^2`.

A file holds up to 136 cells, mostly between three and ten; five files (`LB5_CNZ2_000`, `LB5_CNZ2_001`, `LB5_CSZ2_000` to `LB5_CSZ2_002`) only refer to the same cells in another file. A **cell** is a box of the three parameters (`pcs`) with a tube around one zero over it:

* `cenSt` the centres of the eleven unknowns as polynomials of degree 6 in the parameters, `ySt` an approximate inverse of the derivative as polynomials of degree 3, `radN` and `rinN` outer and inner radii, all as whole numbers;
* `light_ok`, `check_row_rin` one test in whole numbers for the whole box, computed by Lean's kernel;
* `tube` for all parameters of the box the equations have exactly one zero in the outer tube, and it lies strictly inside;
* `loc` every zero in the outer tube lies in the inner one.

Five files `ChartE3SW<chart>` hold the equations of a chart as a straight-line program.

## How to call it

```
bash make.sh E3SWKP.LZP1_CNZ5_010 OUT  # one file, some seconds
bash make.sh all OUT 16                # all files, 16 processes side by side: a quarter of a processor hour, 2.5 GB
```

It needs Python 3.8 or later without further packages, a C compiler (`cc`, or `CC=...`) and the program `zstd`. `PYTHON=/path/to/python bash make.sh ...` takes another Python. Nothing outside of this folder is read.

## How a file is made

`data/<part>.start.zst` holds for every cell an approximate zero at the centre of its box, `data/<part>.radii.zst` the radii, `data/<part>.text.zst` the frame of the text. `program/tube.py` carries the zero by Newton steps to 9 x 9 x 9 points of the box, fits the polynomials, inverts the derivatives, fits these too, and rounds everything to multiples of 2^-64. `program/cells.py` puts the numbers into the frame.

For 1,107 of the 14,581 cells the approximate zero is not kept to the last digit. For them the table has the zero as it stands in the file, and `data/<part>.change.zst` the differences in the last places between the numbers computed from it and those of the file.

Nothing of this has to be believed: Lean tests the numbers exactly. Where the boxes and the approximate zeros come from does not matter for the proof. They were found by dividing a box until the test passes; that search is not part of this folder.

## Same bytes

All 1,004 texts were written anew with this folder and held against the published list of SHA-256 sums: every one is the same, but for the neutral head of two files.

**Neutral head.** Two files that only refer to other cells, `LB5_CNZ2_000` and `LB5_CSZ2_000`, are written with a neutral head: in the comment `/-! .. -/` a note on when and by whom the two copies were compared is left out; the number of lines is the same, and nothing else is changed. `data/new_sums.tsv` has the sum of the published text and the sum of the text as written.

The numbers come from double precision. The files were made with a matrix library on three kinds of processors, and the last digits depend on the kind: on the order in which a sum is added, and on which products are rounded alone. `program/numbers.c` does every such step in the order of each kind, and `data/fit.txt.zst` holds the constant matrices of the fit as each kind computed them; the first letter of a part (`a`, `b`, `c`) names the kind. So the texts do not depend on the processor or on a library; the processor only has to have a fused multiply-add instruction (nearly all since about 2013), because the C library may round some cases otherwise where it has to imitate it.

The program holds every text against its sum. If one came out otherwise, for instance because a compiler fuses products that `numbers.c` keeps apart, it is written all the same, the program says so and ends with code 3. Such a text would state the same theorems.

The files keep the heads under which they were compiled. A head names the programs that wrote the file first and their makers, because Lean stores it inside the compiled file.
