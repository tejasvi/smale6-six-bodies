# Leaves of small tubes: six kills by a tree of cells

A tube is the neighbourhood of one solution of the chart equations over a small box of masses; its certificate (exponents, centre polynomials and radii, all whole numbers) stands in a certificate module, a Lean file of its own with one namespace for each tube. A leaf of this folder says for one tube: the certificate has its soundness facts (`NKSound`), and the part of the tube over a region of masses has the six kills (`Kill6`: the exclusion `KillT` for the tube itself, for its two images when the six numbers R (unknowns 4 to 9) are multiplied by a third root of unity (`omegaR`), and for the mirror images of these three (`negD`)). In Lean: `theorem lf_T<k> {H : List HS} : LeafG H GiStd cert`, with `structure LeafG` of the library file `FarBoxP1/GlueGV1.lean`; the region is given by the list `H` of half-spaces in the three mass ratios.

The proof halves the box of the three coordinates until one exact test passes in every cell. The program looks for this tree and writes it down, with the numbers that the test needs in each cell.

## Files of one leaf

For the leaf `BKXL0000P052Y.G000T4` (tube `T4` of the certificate module `BKXL0000P052C.V000`):

* `...G000T4B`: the certificate once more as a literal, the ten root cubes and their checks;
* `...G000T4Q0`, `Q1`, ..: the tree in parts of at most 8 cells (6 in one package);
* `...G000T4`: the upper nodes and the theorem `lf_T4`.

`H<n>T<k>` belongs to the module `C<n>` (first version of the check of certificates), `G<n>T<k>` to `V<n>` (second version). The last letter of the package (Y, V, Z) becomes C in the name of the certificate package.

## How to write a file again

    bash make.sh BKXL0000P052Y.G000T4Q0 OUT

writes all files of this leaf below OUT. THE TEXT OF THE CERTIFICATE MODULE HAS TO STAND THERE FIRST, here `OUT/BKXL0000P052C/V000.lean`: the certificate is read out of it. These 15,683 modules (`BK...C`, listed in `names/certificate_modules.txt` and named in `INPUTS.tsv`) are written by the folder `certificates-of-small-tubes` of this release; three of them, for the samples, lie in `data/certificates`.

`data/packages.tsv` has one line a package: name, form of the text, degree, largest number of cells in a part, and all its leaves with their number of parts. So it is also the full list of the files.

* form `first`: a node is given by its path from the root (`program/write_first.py`);
* form `second`: every node is stated once, its numbers packed into one integer a cube (`program/write_second.py`);
* degree 2 or 3: total degree of the root cubes and degree of the expansions of the powers.

`program/tube_tree.py` holds the root cubes with their exact radius and the halving, `program/cell_record.py` the test of one cell in exact integers.

## What repeats and what does not

All 63,931 leaves (256,576 files) were written again: every file has the SHA-256 of the list of the Lean sources.

Everything that is written is exact arithmetic, only root guesses, scalings and the constant inverse of a matrix of 7 by 7 numbers are found in floating point and then rounded. Two things are fixed for this reason, so that every x86-64 processor with AVX2 writes the same text: `program/make.py` names the kernels of the linear algebra library (one leaf, `BKXB0002P009Y.H000T9`, has another last digit with the kernels for AVX-512), and length and square root of a complex number are written out in `program/cell_record.py`, because C libraries differ there. If another library should ever give another last digit in some number, the text is another one but as good: Lean checks every number.

Tested with Python 3.14.4 on glibc 2.43 and with Python 3.13.5 on glibc 2.41 (Debian 13; 120 of 120 leaves, drawn over the packages), both with numpy 2.5.3 (OpenBLAS 0.3.34). About 3.6 seconds a leaf, one processor, less than 0.3 GB of memory. The files take about 145 GB as plain text.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of each file names the program that wrote it and two makers of programs. The heads are left as they are; for this reason these names stand in one line of each of the two writers.
