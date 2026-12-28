# Partner leaves near a root, searched out of their boxes, and the joins

Over a small box of the parameters there are 120 classes of solutions near a root of the limiting equation. A base leaf (another folder) catches 108 of them, in some families 104 and in some a tree of classes. The other twelve run off when t tends to 0. A **partner leaf** catches these twelve in rescaled unknowns, over a box in (tau, m2, sig) with t = sig^2, one leaf for each of the two roots; some leaves use a box in other charts. A **join** puts a base leaf and a partner leaf together, a **joined piece** adds the tubes of a third chart where the count would stay below 120.

This folder writes all partner leaves (`NPGPME`, `NPKPME`) and all joins (`NPGPMJ`, `NPKPMJ`): 189,478 files. `MAP.tsv` says what each kind of file states.

## Call

    bash make.sh MODULE OUT          PYTHON=/path/to/python3 chooses the Python

* A join is written from names (`data/joins.tsv`), at once.
* A partner leaf is five texts. Four of them (`Ch0V1`, `Ch1V1`, `Sep0V1`, `V1`) hold no digits and are written at once.
* `RecV1` holds the record: twelve tubes, their polynomial models, inverses and radii. Nothing of it is stored here. It is searched anew out of the box, which stands in `data/leaves.tsv` (three centres, three half widths), and out of one reference point for each of the two labels (`data/reference_*.json`, 78 KB each). `start_points.py` with `follow.py` leads the twelve classes from the reference point to the centre of the box. `make_record.py` fits the models over the box, takes the approximate inverse, enlarges the radii until the exact test in integers passes, and looks for the exclusion and the separation. `leaf_texts.py` writes the text (about 2.8 MB).

A record takes about 25 seconds on one processor and less than 0.1 GB of memory; all 31,511 take some 220 processor hours. Different modules can run side by side.

## What repeats to the byte

* Joins: all 31,923 texts were written again, every one has the sum of the list of the Lean sources.
* Tests of the leaves: all 126,044 texts, the same.
* Records: all 31,511 were searched anew by the programs of this folder in a plain Debian 13 (Python 3.13.5, glibc 2.41, gcc 14.2, no network), and every text has the right sum (25,288 in form A, 6,223 in form B).

The search uses floating point before the exact test, and two things in it would hang on the machine of the reader. The matrix library inside numpy (OpenBLAS) takes other routines on processors with AVX-512 than on processors with AVX2 only; our records were made on both kinds, so their last digits come in two forms. And the absolute value and the square root of a complex number have other last digits in older versions of the C library than in the one that we used (glibc 2.43). `program/fixed_order.c` and `program/fixed_order.py` write these steps out, operation by operation: the linear systems, inverses and products of small matrices in both forms, and the absolute value and the root. `program/linear.c` does the same for the many small systems of the search, and `program/exact.c` multiplies the polynomials with whole coefficients, one coefficient after the other; both only save time. The two C files with linear systems follow the order of the operations of OpenBLAS (BSD licences, the notices stand in the files); the absolute value and the root follow published formulas. `data/leaves.tsv` names the form of each leaf (`A` as with AVX-512, `B` as with AVX2) and the first 16 digits of the sum of its text. So a leaf of either form comes out with our digits on any x86 processor with AVX2. (The whole run was made on AMD processors; four records were also made on an Intel processor: the same bytes.)

`make.py` compiles the three C files with the C compiler that it finds (`cc`, `gcc`, `clang` or `CC=...`), compares the sum of the text, and tries the other form when it is not right. When neither gives our digits it says so and ends with code 3; such a record has passed the same exact tests, and the names and statements of its theorems are the same. Without a C compiler numpy itself is asked for the routines; then the form `A` needs a processor with AVX-512, and a record takes five times as long.

Records of both forms were also made on a processor that has no AVX-512 (four by name, three of them of form `A`): the same bytes. One leaf was compiled in both forms: Lean accepts both, all five files.

Versions tried: Python 3.13.5 with glibc 2.41 and Python 3.14.4 with glibc 2.43, both with numpy 2.5.3 and python-flint 0.9.0. The joins and the tests of the leaves need nothing but Python.

## Settings in `data/groups.tsv`

The smallest t of the path from the reference point, the first radius of the last unknown, whether the zero block of the inverse is kept exactly zero, the bound of the corrector. They differ between the families because the bases ask for smaller or larger discs.

## Compiling

Lean reads nothing but the imported modules. All files were compiled with `-DElab.async=false --threads=1`; most of `NPGPME` and `NPGPMJ` also with `--tstack=1048576`.

## Names in the texts

The head comment of a text names the program that wrote it and the file name of its record; both stand there as they did, so that the sums are right.
