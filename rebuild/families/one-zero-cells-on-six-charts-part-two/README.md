# Cells with one solution on six charts, part two

26,885 Lean files `T9BTM...`: five files for each of 5,377 cells. They stand below the theorem `D3ASM1.LastThmR23` (input 33). The folder `one-zero-cells-on-six-charts` writes the files of 19,409 more cells of the same family by the same calculation. The cells here were made on processors of three kinds, and the program has one setting for each (see below). `names/` lists the files, `MAP.tsv` counts them. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

    bash make.sh T9BTM.CVm.T9KVm1C OUT         one file
    bash make_many.sh NAMES OUT                all files named in NAMES; the five files of a cell share one computation

## What a file says

The equations are ten polynomial equations in ten complex unknowns, with three real parameters made from three ratios of masses rho1, rho2, rho3. Near the edge rho2/rho3 = 0 of the region the unknowns grow or vanish at different speeds; six charts take that out. `program/charts/` has the equations in each chart, and the head of each file says how its parameters and unknowns go back to the ratios of masses.

| chart | cells here | where |
| --- | --- | --- |
| Q | 1,482 | along the edge |
| QS | 36 | the corner where also x = (rho1^(-1/2) + rho2^(-1/2))^2 goes to 1 |
| A | 3,855 | the corner where also rho1 goes to 1 |
| L | 1 | a thin layer inside chart A |
| Vm, Vp | 2, 1 | below and above that layer |

A cell `<c>` is a small box of the parameters together with one solution over it.

* `T9BTM.<c>` holds the certificate as whole numbers: the box (`pcs`), centres of the ten unknowns as polynomials of degree 6 in the box coordinates (`cenSt`), an approximate inverse of the linear part with entries of degree 3 (`ySt`), radii (`radN`, `rinN`).
* `T9BTM.<c>K` has three small checks of these data.
* `T9BTM.<c>R` has the test, one computation with whole numbers for the whole box, evaluated by the kernel (`decide +kernel`). In 2,068 cells (form "light" in the table) a faster test on the same numbers is evaluated, and the statement follows from it.
* `T9BTM.<c>T` says what the test means. `tube`: for every point of the box there is exactly one solution of the ten equations within the radii `radN` of the centres. `loc`: every solution there lies within `rinN`.
* `T9BTM.<folder>.<c>C` (folder `C`, `CA`, `CL`, `CVm`, `CVp` by the chart) turns this into statements about ratios of masses. `facts`: the set of solutions that belongs to the cell is closed and holds finitely many for each point. `hlink`: every solution of the equations `Z10` is a zero in the chart. `kill`: every solution of `Z10` in the cell has the property `T1P` (a certain sum never vanishes, whatever signs one takes). It comes from discs for five quantities of the solution and one test with fractions. `cell` puts them together.

## What the program does

`data/cells.tsv.xz` has one line a cell: name, chart, form, the box, the solution at the middle of the box, 20 numbers to the last bit, and the kind of processor. `program/kernel.py` follows the solution by Newton's method to 9 x 9 x 9 points of the box, inverts the linear part there, fits the polynomials and rounds them to whole numbers. Then it looks for radii with which the exact test passes (`program/row_test.c`, whole numbers only). `program/discs.py` computes the numbers of the last file in exact arithmetic. `program/write_texts.py` puts the numbers into the lines that are the same in all files (`data/forms/`).

Nothing in the numbers has to be believed: with a wrong number the kernel refuses the test.

## Where the table comes from

The boxes were found by a search: a box whose test failed was halved along the direction that helped most, and Newton's method led from the solution of the box to those of its halves. The search is not part of this folder. The start values are stored to the last bit because the last digits of a certificate hang on them. For the cells of this folder they had not been kept. They were computed again in the way the search had made them, from its first point, halving by halving, and for the last 31 of them by trying: Newton's method at the middle of a box ends in some thousand different last digits, and only the right ones give the published certificate.

41 more cells of the family are in neither folder. Their start values were not found, so their texts are stored.

## Does the same text come out?

Yes. All 26,885 files were written by this folder and compared with the list of the Lean sources by SHA-256: every one is the same byte for byte. This was done with the Python 3.13.5 of Debian 13 (C library 2.41) and numpy 2.5.5 on an AMD processor with AVX-512, which wrote all three kinds.

The last digits hang on numpy, on the kernels of its library for matrices, and on the length of the pieces in which that library takes a long sum (it follows the processor's cache). The last field of the table says on which kind of processor a cell was made:

| kind | cells | made on | the program needs |
| --- | --- | --- | --- |
| a | 801 | AMD processors with AVX-512 | any processor with AVX-512 |
| b | 1,270 | Intel processors with AVX-512 | any processor with AVX-512 |
| c | 3,306 | processors without AVX-512 | any processor with AVX2 and FMA |

For each kind the program starts numpy once more with the settings of that kind (`program/kernel.py`), takes the long sums in pieces of the right length (`program/product.c`) and reads the fixed matrices of the fit from `data/fit.xz`. Where the processor lacks what a kind needs, or with another numpy than 2.5.2 to 2.5.5, the program writes no file of that kind, says so and ends with code 3. Should a text still come out with other last digits on some machine, `rebuild.py` of this release, which holds every text against its published sum, names it.

## Versions and time

Python 3.13 or 3.14 with numpy 2.5 (2.5.3 and 2.5.5 were used), a C compiler, a processor with AVX-512. Half a second for a cell. Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. While it compiles, a file reads nothing but its imports.
