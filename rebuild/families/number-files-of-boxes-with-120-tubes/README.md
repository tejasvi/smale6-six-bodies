# Boxes with 120 tubes in three groups of charts: the number files

This folder writes 13,624 Lean files, the names in `names/number-files.txt.zst`: number files `..RecV1` of the packages `NPBS3`, `NPBS3P`, `NPBS3W` and `NPBS3C`. They are used in inputs 24 to 27. The short files of the same boxes (the tests and the piece of the box) come from the folder boxes-with-up-to-120-tubes-short-files.

## What the files say

Near each of two roots (`R1`, `R2`) of a limit equation the solutions of a system of polynomial equations fall into 120 classes. A number file belongs to one small box of the three parameters (`CS` is its centre, `HS` its half widths, whole numbers over 2^60). For every class it holds one tube:

* a polynomial in the three parameters for each unknown (degree 8, coefficients as whole numbers, written in hexadecimal digits),
* radii, an approximate inverse of the derivative,
* one or two tests that keep the tube away from the points that do not count, and keys that tell two tubes apart.

`RU` is the tube of the unknown `u`, `RC0` to `RC119` are the tubes of the classes, `R` the list of them, `KSM`, `KNM`, `SGM` tables that say which key tells two of them apart. `box_ok` is the only theorem of the file. Whether the numbers are right is decided in the files `Ch`, `Sep` and `V1` of the box, by the kernel.

| package | files | parameters |
|---|---|---|
| `NPBS3`, `NPBS3P` | 6,306 | mu, theta, t |
| `NPBS3W` | 2,355 | the same with w = t / mu^6 in the place of t |
| `NPBS3C` | 4,963 | twelve charts at the corner mu = theta = t = 0 |

## How to call it

```
PROCESSES=8 bash make.sh NPBS3C.CQW_16_0_0R1RecV1 OUT
```

It needs Python 3.14 with numpy 2.5.3, python-flint 0.9.0, sympy 1.14.0 and mpmath 1.3.0, an x86-64 processor with AVX2, and better also a C compiler (see The last digits). A file needs about four to ten minutes of one processor and .3 GB of memory a process; the files with the kind 32 and those of the chart `UW` with the kind 22 (2,932 in all; the table names chart and kinds) need 15 to 30 minutes and 4 GB a process. `PROCESSES` says among how many processes the classes are shared.

## How a file is made

1. `program/seeds_lab_v1.py` finds 96 of the 120 classes (or all) from their limits for mu to 0 and follows them to the centre of the box.
2. `program/xseeds_lab_v3.py` and `program/xeb_seeds_lab_v2.py` find the classes that belong to a third solution of the limit equation, with sixty digits: they run off or cross each other, so they have charts of their own.
3. `program/mm_band_gen_s3.py` follows each solution over the box, takes its polynomial by a Fourier transform and looks for radii with which the test passes. This test is the same calculation with whole numbers that the kernel repeats later (`ptmc1_*.py`; faster in `exact_checks.c`).
4. `program/number_file.py` calls the steps and writes the text.

`data/equations.tsv.xz` has the equations of the 161 kinds of tubes as straight-line programs, one line a kind. `data/number-files.tsv.xz` has one line for each file: name of the record, chart, box, kinds, which list of tests, which setting of the processor, and the first words of the head. The first lines of `program/number_file.py` explain the fields.

## The last digits

The polynomials are found in floating point, and their last digits depend on the machine in two places. The linear algebra library inside numpy (OpenBLAS) takes other steps on a processor with AVX-512 than on one without. Both kinds of processor were used for these files; the letter in the table says which: `a` with AVX-512, `d` without. And the C library, which numpy asks for the length and the square root of a complex number, rounds one number in ten differently from version to version.

Two small C files take both away. `program/linear.c` solves the small systems (up to 12 rows), inverts, multiplies, and follows a solution over the box, with the digits of either kind of processor. `program/same_digits.c` gives lengths and square roots with the digits of version 2.43 of the GNU C library. With a C compiler a processor without AVX-512 does as well: 124 files, at least one of every form and letter, 95 of them with the letter `a`, came out there with the published bytes. Without a compiler numpy's own library does this work, set to the letter of the file; then the files with an `a` (11,833 of 13,624) need a processor with AVX-512.

With another version of numpy the last digits may still differ. Such a file says the same about its box, and Lean tests its numbers in the files `Ch`, `Sep` and `V1` as it tests ours. But it is another file, with another sum.

## Same bytes

Every file of this folder was written with this program, and its SHA-256 sum was held against the published list of sums of the Lean texts: all 13,624 are the same. (1,488 of them were written with the edition before the last one, which held more in memory and is the same otherwise.) The run took 2,500 processor hours on machines with AVX-512 and version 2.41 of the GNU C library. The two samples were also written with version 2.43: the same bytes.

## Heads

The stored head of a file names the program that printed it and the record by short names, some with the short name of its maker. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file. In some files the three tables of keys carry the word `noncomputable`; their texts were printed again from the compiled files.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## What is not here

Number files of merged boxes (`NPBS3C...MRecV1`, 730) and of 43 parts of larger boxes go out as texts in the folder number-files-of-pairs-and-merged-boxes-as-texts, and 29 files, for 25 of which this program finds fewer than 120 tubes, in the folders last-number-files-as-texts (19 files) and last-names-as-texts-2 (10 files).
