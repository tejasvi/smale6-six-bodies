# Twelve tubes near the end of a chart

`program/make_cells.py` writes 29,606 of the 29,620 Lean files `MmInt1.EndData_<tag>` (inputs 24 to 27) from two tables. A file belongs to one cell: a square of the masses m1, m2 (m3 = 1 - m1 - m2) times an interval of a number T that is small and starts at 0 or a little above.

`bash make.sh MODULE OUT` writes one file, `bash make_many.sh NAMES OUT` all files of a list.

## What a file says

Near T = 0 a configuration of this kind solves seven equations in seven complex unknowns, and there are twelve solutions, each with its mirror image (three of the unknowns with the other sign). The file holds a tube for each of the twelve over the whole cell: polynomials of degree 6 in the three real parameters for the unknowns, seven radii and an approximate inverse of the derivatives. The kernel computes with these whole numbers. The last theorem, `E_ok : E.OK`, collects what follows for every lead point over the cell (with the premises `LeadBulkS` of the library) whose value u2 is the only root in the stated disc:

- each of the twelve tubes holds a genuine solution (`IsGenuine`);
- every genuine solution in the tubes meets the exclusion criterion `KillAtBN0` of the library;
- x and y of these solutions lie in the discs that the file writes down;
- two different tubes have no solution in common, not even up to the mirror image.

There are three forms. They differ in the way the radii and the last test are computed, and import `MmInt1.EndBlkV1M` (plain), `EndBlkSV1` (sharp) or `EndBlkSGV1` (factor); `program/end_cell.py` says what that means.

## The tables

- `data/one_cell_as_texts.tar.zst`: the other 14 files, one cell in an older form (`m24m13_1_c0`), stored as texts (19 MB plain, 8 MB packed).
- `data/cells.tsv`: the cells: tag, form, square of masses and number of the root u2, and five whole numbers over 2^30 (middle of the masses, half side, middle and half length of the interval of T). The cells were found by halving where a larger one did not close.
- `data/boxes.tsv`: for every square and root the point (u2, u3) at T = 0 from which the program starts, to 30 digits, and the labels of the twelve solutions, which the texts repeat in comments.

Nothing in the tables has to be believed: a wrong number would make a test fail, here and in Lean.

## How a file is made

At T = 0 the twelve solutions follow from one polynomial of degree 12 (`start.py`, 40 digits). The program follows them in floating point into the cell and around a torus in the three parameters, takes Taylor coefficients by Fourier sums (`numerics.py`, `newton.c`), and rounds them to whole numbers at the scale 2^60. From there on everything is computed in whole numbers, exactly as the Lean checker does it (`models.py`): radii, bounds, separation.

## Same bytes

The first steps are in floating point, so their last digits depend on the numerical library. All files were made with numpy 2.5.5 with the Haswell kernels of OpenBLAS and with AVX-512 switched off in numpy; `numerics.py` sets both, so every x86-64 processor with AVX2 gives the same digits. `newton.c` uses plain double operations in a fixed order and has to be compiled without fused operations, as `make.sh` does. All 29,620 files were written by this folder and compared with the list of the Lean sources by SHA-256: every one is the same byte for byte. This was done with the Python 3.13.5 of Debian 13 (C library 2.41) and numpy 2.5.5 on AMD processors; numpy 2.5.3 with Python 3.14.4 gave the same bytes for files drawn by lot. With another numpy than 2.5, or without AVX2, the program writes nothing, says so and ends with code 3.

The heads of the files name their maker and the program that wrote them first. These short names stay, because Lean keeps such a head inside the compiled file.

## Versions, time, options

Python 3.13 or 3.14 with numpy (2.5.5 or 2.5.3) and mpmath 1.3.0, a C compiler, and `zstd` for the 14 stored texts. With gmpy2 a file takes about half a minute on one processor, without it two to three minutes; the bytes are the same. Lean 4.35.0 with `--threads=1 -DElab.async=false`. The program reads nothing outside of this folder (`INPUTS.tsv`: none). Lean reads nothing but the imported files while it compiles these.
