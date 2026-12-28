# Leaves near a root, across the surface where twelve classes run off

Over a small box of the parameters there are 120 classes of solutions near a root of the limiting equation. On a surface that crosses the region twelve of them run off to infinity. The leaves of this folder lie across that surface: the crossing classes are caught in a chart of their own, the others in the three usual charts, so that one leaf holds all 120 classes, or 108 when the twelve classes that belong to small t are caught elsewhere (folder near-root-partner-leaves).

This folder writes all leaves of `PVF1L` (2,916 leaves) and `PMVCL` (1,343 leaves): 92,616 files. `MAP.tsv` says what each kind of file states.

## Call

    bash make.sh MODULE OUT          PYTHON=/path/to/python3 chooses the Python

* A leaf is some twenty texts. All but one hold tests and no digits; they are written at once, together.
* `RecV1` holds the records. Nothing of them is stored here. They are searched anew out of the box, which stands in the name of the leaf (three centres, three half widths), and out of one reference point (`data/reference_PM.json`, 78 KB): `follow.py` leads the classes from the reference point to the centre of the box, `start_list.py` and `start_crossing.py` put the start points into their charts, `make_record.py` fits the models over the box, takes the approximate inverses, enlarges the radii until the exact test in integers passes, and looks for the exclusion and the separation; `leaf_texts.py` writes the text (some 34 MB).

A record takes some two and a half minutes on one processor and 0.3 GB of memory; all 4,259 take some 180 processor hours. Different modules can run side by side.

## What repeats to the byte

* Tests of the leaves: all 88,357 texts were written again, every one has the sum of the list of the Lean sources.
* Records: all 4,259 were searched anew by the programs of this folder in a plain Debian 13 (Python 3.13.5, glibc 2.41, gcc 14.2, no network), and every text has the right sum (1,757 in form A, 2,502 in form B).

The search uses floating point before the exact test, and three things in it would hang on the machine of the reader. The matrix library inside numpy (OpenBLAS) takes other routines on processors with AVX-512 than on processors with AVX2 only; our records were made on both kinds, so their last digits come in two forms. And the absolute value and the square root of a complex number have other last digits in older versions of the C library than in the one that we used (glibc 2.43). `program/fixed_order.c` and `program/fixed_order.py` write these steps out, operation by operation: the linear systems, inverses and products of small matrices in both forms, and the absolute value and the root. `program/linear.c` does the same for the many small systems of the search, and `program/exact.c` multiplies the polynomials with whole coefficients, one coefficient after the other; both only save time. The two C files with linear systems follow the order of the operations of OpenBLAS (BSD licences, the notices stand in the files); the absolute value and the root follow published formulas. `data/leaves.tsv` names the form of each leaf (`A` as with AVX-512, `B` as with AVX2) and the first 16 digits of the sum of its text. The last unknown starts at a root of a polynomial of degree four. `np.roots` gives other last digits with other versions of the C library, so the root is refined in whole numbers and rounded once; 78 leaves end on another last digit that way, and for them `data/leaves.tsv` holds the start value of our first computation. So a leaf of either form comes out with our digits on any x86 processor with AVX2. (The whole run was made on AMD processors; four records were also made on an Intel processor: the same bytes.)

`make.py` compiles the three C files with the C compiler that it finds (`cc`, `gcc`, `clang` or `CC=...`), compares the sum of the text, and tries the other form when it is not right. When neither gives our digits it says so and ends with code 3; such a record has passed the same exact tests, and the names and statements of its theorems are the same. Without a C compiler numpy itself is asked for the routines; then the form `A` needs a processor with AVX-512, and a record takes eight times as long.

Records of both forms were also made on a processor that has no AVX-512 (four by name, three of them of form `A`): the same bytes.

Versions tried: Python 3.13.5 with glibc 2.41 and Python 3.14.4 with glibc 2.43, both with numpy 2.5.3 and python-flint 0.9.0. The texts with the tests need nothing but Python.

## Compiling

Lean reads nothing but the imported modules. All files were compiled with `-DElab.async=false --threads=1 --tstack=1048576`.

## Names in the texts

The head comment of a text names the program that wrote it and the file name of its record; both stand there as they did, so that the sums are right.
