# Solutions near a vanishing first mass: each enclosed and excluded

A program that writes 22,270 Lean files byte for byte. They belong to inputs 24 to 27 of the proof.

| files | number | what they hold |
|---|---|---|
| `D3PTMN3BLnLeaf_<cell>_v2_s` | 10,805 | one cell each |
| `D3PTMN3BLnLeafB_<row>_b<k>_v2_s` | 1,978 | several small cells; 44,693 cells in both kinds together |
| `S0SL.<row>_R<root>.b<k>` | 9,487 | the cells of one row and one root, put into a list for the next step (`S0SC.*`): most of them read from the files above, 7,113 cells of other rows written out here |

The files have 8.2 GB, nearly all of it digits. The program computes these digits anew from a table with approximate solutions in double
precision (`data/`, 55 MB). It takes up to ten seconds for a cell on one processor, together about 90 hours.

## What the files say

Three masses `m1 + m2 + m3 = 1` with a small `m1`, and a number `t` near 1, are described by three real parameters:

    nu = m1^(1/3),    A = (m2 - m3) / ((1 - m1) m1),    Tau = (1 - t^3) / m1.

A cell is a box in these parameters: `nu` between 0 and 1/64 (`_r3` in the name) or between 1/64 and 41/1024 (`_r4`; for some rows `_r22` to `_r24`,
three parts of it), and a rectangle in `A` and `Tau`. To each point belongs a pair `(u2, u3)`, a zero of a quartic equation and a linear one; `R1`, `R2`, `R3` in the name say which zero is meant.
For this pair five equations in the unknowns `x, y, h12, h13, h23` remain. When `m1` goes to 0, some of their solutions run into `x = y = 0` in
step with `nu`. These are the solutions treated here, in the unknowns `X, Y, h12, h13, H` with

    x = nu X,    y = nu Y,    h23 = H / nu,

in which the equations stay regular at `nu = 0`. The other solutions stand in other files of the same inputs.

A file holds for every cell

1. **the root** (`RD`, `root_ok`): two polynomials of degree 6 in the three parameters of the box, two radii, and an approximate inverse of the
   Jacobian. The kernel computes with whole numbers that at every point of the box exactly one pair `(u2, u3)` lies within the radii, and that
   neither number vanishes there (`rootLnOK`);
2. **a tube for each solution** (`C<n>`, `c<n>_ok`): the same for the five unknowns, over the whole box and for all pairs `(u2, u3)` in the tube of
   the root (`lnClassOK`);
3. **its exclusion** (`K<n>`, `k<n>_ok`). For the configurations that the proof looks for, two polynomials `N` and `L` in these unknowns satisfy
   `N = k L` with the real number `k = 1 + (t + 1/t)^3`, which is never below 9. The check shows one of these on the whole tube: `|N| < 9 |L|`
   (`t4d`); `N / L` is not real (`t3d`); `|N| > 9.057 |L|`, together with `k <= 9.057` on the box (`kh`, or `lnKHdOK`, which computes the same
   from a difference and so loses less).

So no solution in these files belongs to a configuration that the proof looks for.

A number `n` that is missing in a file has been dealt with on a larger cell, or is still open there: then it comes back on the four quarters of the
cell, or in a file that reads this one, or in another chart. The end of a cell's name says how its rectangle was cut: `nT` is the whole rectangle
of the row, `n0` to `n3` are its quarters, `n00` to `n33` their quarters.

The files `S0SL.*` take the cells of one row and one root, at most 120 solutions in a file. Each solution comes back as an entry of a list,
`E<n> : Ent`: its five scales and, for each unknown, a disc (centre and radius, in units of 2^-60) that holds it on the whole cell. `good` says of every
entry (`EntOK`): it stands for one solution, which lies in its discs at every point of the cell and does not belong to a configuration that the proof
looks for. `link_ok` and `in_ok` tie the box and the root of the cell to those of the whole row (`S0SR.*`). 6,181 solutions that the file of their cell does not hold are written out here
with numbers of their own and with one more test: `N / L` is not real, computed with an approximate inverse of `L` (`LnC.lnCOK`). The cells of some
rows have no file at all; they stand here as a whole, with the same tests.

The tests are defined in the library, in `D3PTMN3BLnRoot_v1_s`, `D3PTMN3BLnCls_v1_s`, `D3PTMN3BLnKill_v1_s`, `KLiftMK1b.LnK.KHdV1_s`, `S0SV.EntV1` and `S0SV.KillLnV1`, together with
the theorems that say what a passed test means (`lnRoot_uzero`, `lnClass_rows`, `lnKill_lead`, `lnKHd_lead`, `entL_ok`, `entLC_ok`).

## How the numbers come about

| file | what it does |
|---|---|
| `small_mass.py` | the equations, and the two polynomials of the exclusion |
| `nodes.py` | equations as lists of additions and multiplications, and their derivatives |
| `tubes.py` | one tube: follows the solution from the centre of the box to 16^3 points on `abs(z_k) = 1`, takes the polynomial of degree 6 out of a Fourier transform, inverts the Jacobian at the points, rounds all coefficients to multiples of 2^-60, and asks for the radii |
| `engine.c`, `engine.py` | the two inner loops: Newton's method at many points, and the exact test of a tube in whole numbers, step by step as the kernel does it; the radii are the first ones that pass |
| `inverse.c` | the inverses of small complex matrices, digit for digit as the matrix library of the first run gave them |
| `leaf.py` | one cell: shortens the numbers of a tube as far as the test still passes, looks for the exclusion in the same exact arithmetic, writes the Lean text |
| `row_files.py` | the files `S0SL.*`: the discs of the solutions, and the numbers of those that no other file holds |
| `make_texts.py` | the names, the tables, and the comparison with the published sums |

`data/rows.tsv` has the rectangle of each row of cells, `data/joined.tsv` the cells of every joined file. `data/starts/` has a line for each cell: `u2` and
`u3` at the centre, then for every solution its number, ten powers of two (the scales of the equations and of the unknowns) and the five unknowns at
the centre, all in hexadecimal digits. `data/first_form.txt` names 448 cells whose files were written before the test `lnKHdOK` existed; they
have one import line less. `data/sums.tsv` has the SHA-256 of every file.

Five tables belong to the files `S0SL.*`: `data/whole/` has the cells that no other file holds, in the form of `data/starts/`, and `data/tests/` says for each
solution of these cells which test excludes it and with which numbers (none is named for the fifth one); `data/further_starts.txt` has 37
solutions of other cells that only these files hold; `data/cells_of_files.tsv` names the cells of 64 files that do not follow the rule (cells in
the order of their names, at most 120 solutions in a file); `data/own_numbers.txt` says how the numbers of a solution were shortened, where it was not
done in the usual way (`own_numbers` in `row_files.py`).

The approximate solutions come from a search: all solutions at the centre of a row, then Newton's method from the centre of a cell to the centres of
its quarters. The search is not repeated here. The table keeps every binary digit that it gave, because the last ones decide which radius passes first.

Nothing is proved by this program. If a digit is wrong, Lean refuses the file.

## Use

    bash make.sh NAME OUT             one file, for example D3PTMN3BLnLeaf_S0S_r00c26_r3_R1_n12_v2_s
    bash make.sh @LIST OUT LANES      the names in the file LIST, one a line, LANES of them at a time
    bash make.sh all OUT LANES        all files

A file `S0SL.<row>_R<root>.b<k>` is written to `OUT/S0SL/<row>_R<root>/b<k>.lean`, every other one to `OUT/<name>.lean`.

Every text is held against its SHA-256; one with another sum is named, and the program ends with a fault. Calls may run side by side into the same OUT.

## What it needs

Python 3 with numpy, and a C compiler (`PYTHON=.. CC=.. bash make.sh ..` for others than `python3` and `cc`), on a processor with AVX2 and fused
multiply-add (since about 2013). The folder reads nothing from outside, and no setting is needed.

The last digits come from double precision, so the order of the operations counts. `engine.c` and `inverse.c` fix it; from numpy come only products and
sums of complex numbers and the Fourier transform. numpy 2.5.3 and 2.5.5 gave the same digits on AMD and Intel processors, with and without
AVX-512. A version of numpy that rounds otherwise may give other last digits: such a text is as good for Lean, but it is not the published one, and
`make.sh` says so.

## How it was tested

All 22,270 files were written with this program from this data and compared with the published list of SHA-256 sums: 22,270 of 22,270 are the same (12,683 of them
made on AMD processors, 9,587 on an Intel one, with Python 3.14.4 and numpy 2.5.3).

98 files, one of every kind (30 kinds of cells, 68 kinds of `S0SL.*`), were also made on a bare Debian 13 with its own compiler (g++ 14.2) and Python
3.13.5, without a network: 98 of 98 the same. 47 files were made again without AVX-512, with another setting of numpy's matrix library, with the C
library's variants for other processors, and with a C library whose functions had been made wrong in the last binary digit on purpose: 47 of 47 the same
each time. When one digit of the table of starts is changed, the program names the file and ends with code 3.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1, as for all files of the proof. The files were compiled with `-j 1 -DElab.async=false`, the files
`S0SL.*` with `-j 1`.
