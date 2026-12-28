# Certificates of the neck cells, from boxes and roots

The program writes 30,773 Lean files `PKU5.C..`, byte for byte: 101 GB of text out of 85 MB of tables, 475 cells, 751,222 certificates. The files of the folder `cells-neck-nineteen-sectors` read them.

## What a file says

In every cell of the neck some of the 120 solutions (mostly 30) shrink to the origin of the chart when the parameter d goes to 0. In rescaled unknowns U2, V3, X, Y, C12, C13, C23, W they stay apart, and these files certify them, box by box, in four charts (K0, U, Lb, Ls; T2 is chart U with a second way to rule a solution out). A leaf `PKU5.C<cell><chart><path>` is one box of three parameters; the letters and digits of the path are the halvings that led to it. The first two unknowns are common to all solutions of a box: the leaf holds one certificate for this pair and one for each solution, for all eight unknowns:

* centres, polynomials of degree at most six in the three parameters (complex coefficients, integers over 2^64);
* an approximate inverse of the matrix of derivatives, polynomials of degree at most three;
* inner and outer radii. The test (`okU`, `okJ`; the kernel evaluates it, `decide +kernel`) is a Krawczyk test in integers for the whole box at once. When it is true, then for every parameter of the box there is a solution of the equations within the inner radii of the centres and no other one within the outer radii (`CertZ`);
* the same solution as a short record (`R1`, `R2`, .. with their pair `R0`) and lower bounds for its nine or ten outputs (`recU`, `rec_..`): the quantities K3c and K3fc, which rule the solution out when they do not vanish, and the denominators and differences that must not vanish for this conclusion.

`..P<n>` holds up to twelve leaves in one file, each in its own namespace. `..Rec`, `..Rec2`, .. turn the tests into statements: for all parameters of the box there is exactly one solution of the equations in the tube of the record, and on the whole tube the outputs keep their lower bounds (`TubeFactsDC` of `PTMCore1.DepV2`, `dep_facts`); then follows one block of facts for each solution in the form that the cells read.

## How it works

`data/cells/<cell>.json.zst` holds, for each box, its middle and half width as fractions and the solutions at its middle: the class and eight complex numbers with all their digits. They are the result of a search: a known solution is followed from a neighbouring cell to the middle of the box by Newton's method, and where a certificate fails the box is cut into halves (`program/py/c5_cell_v9.py` is one edition of this search, here for reading; the starting solutions that it wants are not in this folder and not needed). From the table on nothing is searched: `program/py/c5_leaf_v3.py` takes Newton steps, solves at the nodes of the box, fits the polynomials, inverts, takes the radii (`program/pk2kit/pk2k/digits.c`), rounds everything to integers and tests exactly (`program/pk2kit/pk2k/pk2k_v3.c`). `c5p5_pack_v1.py` or `c5p5_pack_v2.py` puts the leaves together, `c5p5_recsplit_v1.py` cuts the record file into parts; `data/cells.tsv` says for each cell which of them and with which numbers. `data/charts` holds the equations of the four charts for the nineteen sectors as straight-line programs, `data/charts-second-route` those of T2.

    LANES=8 PYTHON=python3 bash make.sh PKU5.C383XRec OUT

writes all files of cell 383X to OUT/PKU5, because the certificates of a cell are computed together: 157 files, 283 MB, about 3 minutes with 8 processes. The smallest cells take seconds, the largest (12,678 certificates) needs 1.5 GB for its texts. In all about 110 processor hours. A file that already stands in OUT is not computed again, so the other names of a cell cost nothing; several calls may run side by side into one OUT. All cells, one after the other:

    grep -v '^#' data/cells.tsv | cut -f1 | while read -r c; do bash make.sh "PKU5.C${c}Rec" OUT < /dev/null; done

## Versions, and why processor and library hardly matter

Python 3, numpy, python-flint, a C compiler and zstd; tried with Python 3.14.4, python-flint 0.9.0, gcc 15.2 and numpy 2.3.5, 2.4.1 and 2.5.3. The last digits of a fit hang on the order in which long sums are added, and on the places where a processor adds and multiplies with one rounding. The files were first computed with numpy and the library OpenBLAS on several kinds of processors, so they have three forms of last digits; column 6 of `data/cells.tsv` names the form of each cell (a, b, c). `program/pk2kit/pk2k/digits.c` writes these steps out one by one: the long products of the fits, in blocks of 256 (a), 128 (b) or 192 (c) terms; the small linear systems and inverses, as the library takes them on processors with AVX-512 (a, b) or without it (c); the values and gradients of the equations; the sums of the multiplier polynomials. The matrices of the fits themselves are tables (`data/fit/fit-1` for a and b, `data/fit/fit-2` for c: doubles of 84 x 729, 20 x 729, 10 x 27, 729 x 10, 729 x 3, 512 x 84, 20 x 512 and 56 x 512 entries, one after the other). So the digits hang neither on the kind of processor nor on the version of numpy any more, and no setting is needed: any processor with a fused multiply-add will do (x86-64 since about 2013; tried on AMD and Intel processors and with the three versions above).

The texts were compiled with Lean 4.35.0, Mathlib at commit 56a005855ea1, `-DElab.async=false`. Lean reads nothing but the imports while it compiles them. The folder needs nothing from outside (`INPUTS.tsv`).

## The comment at the head of a file

Lean stores the comment `/-! .. -/` of a file in the compiled file. It names the programs that wrote the file and working names of their makers. The comments are kept as they were, because the compiled files would be other ones without them.

## What was tried

* The folder wrote every cell once with `make.sh` on AMD processors, and every file was compared: all have the SHA-256 of our list. (The program writes all files of a cell; in 12 cells it writes some that our list does not hold, because nothing reads them. After this comparison only `make.sh` got its lock and the placement in one step, and `digits.c` the notice in its head; the compiled code is the same.)
* Thirteen cells of all three forms (413 files) were written again on Intel processors, and four cells with each of the three versions of numpy: the same files.
* In a bare Debian 13 with Python 3.13.5 and gcc 14.2, 23 small cells of all ten kinds of rows in `data/cells.tsv` gave the same files, on AMD and on Intel.
* A fault planted in a table (one box moved by 1/8388608, or one coordinate of a solution rounded to twelve digits) gives other files.
