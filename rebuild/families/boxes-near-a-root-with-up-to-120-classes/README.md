# Boxes near a root, with up to 120 classes of solutions

Near each of two roots of a limit equation the solutions of the chart equations fall into 120 classes. A file group of this folder treats one small box of the three parameters near one root: every class gets a polynomial (degree 8 in the three parameters), an approximate inverse and radii, together a tube, and Lean's kernel computes in whole numbers the test of every tube (`tubeBC`, in groups `chunkBC`) and the test that tubes of different classes are apart (`sepB`). The last file of a group puts the answers together to one chart piece of the cover (`piece : RGK1.D3G.PieceC (CHTail.LC.LeadCoreS 1)`, under the hypothesis that there are at least 120 records or without it).

516,174 Lean files, all with the prefix `NRL1B`. A name reads: package, box (`B23o64x101o256x45o64x1o64x1o256x1o64` = centre 23/64, 101/256, 45/64 and half widths 1/64, 1/256, 1/64), root (`R1`, `R2`) and kind of the file:

* `..RecV1` (61,042): the numbers of the box: `RU` for the root itself, `RC0`, `RC1`, .. for the classes, and which pairs of classes are kept apart by which key;
* `..Ch<k>V1` (144,443): the kernel's test of up to ten classes;
* `..Sep<k>V1` (200,550): the kernel's test that tubes of different classes are apart;
* `..V1` (61,042): everything put together, theorem `piece`;
* `..KTV1` (1,842): key tables for the joins;
* `..R1.E..`, `..R2.S..`, `..R2.A..` (47,255): joins of two or three groups over one box.

## How to write a file again

    bash make.sh NRL1B.MfsA.B23o64x101o256x45o64x1o64x1o256x1o64xr2xaQ3f5761f8.R2RecV1 OUT

SHORT FILES (455,132, everything but `..RecV1`) are filled into templates: `program/fill.py` with the tables `data/short/*.xz` (45 MB; the head of the program says how such a table is built). Under a second to some seconds a file, or all files of a package at once: `python3 program/fill.py data/short all OUT NRL1B.MfsA`.

NUMBER FILES (`..RecV1`) are not stored: they are computed from box and root by `program/record.py`. `data/records.tsv.xz` has one line for each: module, name of the record (its kind, centre and half widths of the box), root, form, and for a family (a few classes on a smaller box) which classes; the head of `record.py` explains the fields.

1. The start values. `lp1_seedcont_v6.py` follows the 120 solutions from one reference point (`data/solutions_at_the_reference_point.json`) to the centre of the box, for some families by way of the centre of the larger box they were cut from; `lp1_e2lowseeds_v1.py` does it for the twelve solutions that run off when the third parameter tends to zero, in a chart of their own; `nf_seedpair_v2.py` takes four solutions from the curves on which two solutions meet (`data/curves.json`).
2. `lp1_gen_box_v8.py` or `lp1_gen_box_v13.py` follows every solution around the box, takes the Taylor coefficients by a Fourier transform, inverts the derivative, finds radii that pass, and evaluates the same tests as the kernel, in whole numbers (`ptmc1_*.py`; the same numbers faster in `exact_checks.c`).
3. `emit_tab_leaf_v16g.py` or `emit_tab_leaf_ns_v3.py` writes the text.

## The last digits

The polynomials are found in floating point, and the files were made on several kinds of processors with one library for linear algebra, which has other kernels for each. The field FORM of the table says how to repeat it, on any x86-64 processor with AVX2:

* `8`: the solutions are followed with the digits of numpy, `8c`: with those of `tracker.c`, `13`: numpy's in the chart of the twelve;
* `a`, `d`: small linear systems and inverses are solved with the digits of a processor with AVX-512 or of one without. `linear.c` gives both on every processor; the call that follows a solution over the box is there too, twice as fast as numpy.

C libraries differ in the last digit of the length and the square root of a complex number: `same_digits.py` has them written out, and `same_digits.c` is laid in front of the C library while numpy runs (`LD_PRELOAD`). All fused operations in the C files are written out, so every compiler gives the same digits. Where another library gives another last digit, the file is another one but as good: the kernel tests every number.

Versions: Python 3.14.4 on glibc 2.43 (all files) and Python 3.13.5 on glibc 2.41 (Debian 13; there all short files and two drawn samples of 180 and 423 number files, all of them the same), numpy 2.5.3, python-flint 0.9.0, any C compiler for x86-64.

One processor, .3 GB of memory: about 10 seconds for a family, 10 to 35 for twelve classes, one to two and a half minutes for 108 to 120 classes. The files take 508 GB as plain text, the number files 505 GB of it.

## What was compared

All 516,174 files were written again with the programs of this folder: every one has the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of a number file names the program that wrote it, one maker and the record; the heads of some 7,000 of the short files (key tables, joins and last files of a box) name programs and makers too. The heads are left as they are.
