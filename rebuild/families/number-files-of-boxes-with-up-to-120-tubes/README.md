# Boxes with up to 120 tubes: the number files

This folder writes 22,504 Lean files, the names in `names/number-files.txt.zst`: all `NRL1.<package>.<box>.R<r>RecV1` but the packages that the last section names. They are used in inputs 24 to 27. The short files of the same boxes (the tests and the piece of the box) come from the folder boxes-with-up-to-120-tubes-short-files.

## What the files say

Near each of two roots (`R1`, `R2`) of a limit equation the solutions of a system of polynomial equations fall into 120 classes. A number file belongs to one small box of the three parameters; the name of the module gives its centre and its half widths (`B1o128x101o512x105o256x1o128x1o512x1o256`: centre 1/128, 101/512, 105/256, half widths 1/128, 1/512, 1/256). For every class it holds one tube:

* a polynomial in the three parameters for each unknown (degree 8, coefficients as whole numbers, written in hexadecimal digits),
* radii, an approximate inverse of the derivative,
* one or two tests that keep the tube away from the points that do not count, and keys that tell two tubes apart.

`RU` is the tube of the unknown `u`, `RC0`, `RC1`, .. are the tubes of the classes, `R` the list of them, `KSM`, `KNM`, `SGM` tables that say which key tells two of them apart, `CS`, `HS` the box. `box_ok` is the only theorem of the file. Whether the numbers are right is decided in the files `Ch`, `Sep` and `V1` of the box, by the kernel.

7,818 files have 94 to 120 tubes (24 to 32 MB of text), 7,735 have the twelve classes that run off when the third parameter tends to zero, 6,951 have 1 to 11 tubes that another box over the same place lacks.

## How to call it

```
bash make.sh NRL1.E2f4.B17o64x35o256x55o64x1o64x1o256x1o64.R2RecV1 OUT
```

It needs Python 3.14 with numpy 2.5.3 and python-flint 0.9.0, an x86-64 processor with AVX2 (for most files AVX-512), and better also a C compiler (see The last digits). One processor needs 10 to 40 seconds for a file with up to 12 tubes and three to five minutes for one with 108; `PROCESSES=8 bash make.sh ..` shares the classes among eight processes. Memory: .4 GB a process.

## How a file is made

1. `program/lp1_seedcont_v6.py` follows the solutions from one reference point (`data/solutions_at_the_reference_point.json`) to the centre of the box, by Newton steps. Boxes beside a curve on which two solutions run together use `mm_seeds_v3.py`, the twelve classes with a chart of their own `lp1_e2lowseeds_v1.py`.
2. `program/lp1_gen_box_v8.py` (also `_v13`, `_v16`, `mm_gen_box_v4.py`) follows each solution over the box, takes its polynomial by a Fourier transform and looks for radii with which the test passes. This test is the same calculation with whole numbers that the kernel repeats later (`ptmc1_*.py`; faster in `exact_checks.c`).
3. `program/number_file.py` calls the two steps and writes the text.

`data/number-files.tsv.xz` has one line for each file: name of the record, number of tubes or names of the classes, which of the programs, which setting of the processor, and the first word of the head. The first lines of `program/number_file.py` explain the fields.

## The last digits

The polynomials are found in floating point, and their last digits depend on the machine in two places. The linear algebra library inside numpy (OpenBLAS) takes other steps on a processor with AVX-512 than on one without. Both kinds of processor were used for these files; the letter in the table says which: `a` with AVX-512, `d` without. And the C library, which numpy asks for the length and the square root of a complex number, rounds one number in ten differently from version to version.

Two small C files take both away. `program/linear.c` solves the small systems (up to 12 rows), inverts, multiplies, and follows a solution over the box, with the digits of either kind of processor. `program/same_digits.c` and `same_digits.py` give lengths and square roots with the digits of version 2.43 of the GNU C library. Without a compiler numpy's own library does this work. It is set to the letter of the file in either case, so the files with an `a` (16,461 of 22,504) need a processor with AVX-512; on another one the program stops at them with `Illegal instruction`. For the files with `d` a processor with AVX2 is enough. (Tried on a processor without AVX-512: five files of either letter, from all five kinds of way in the table; the five with `a` stopped, the five with `d` have the published bytes.)

With another version of numpy the last digits may still differ. Such a file says the same about its box, and Lean tests its numbers in the files `Ch`, `Sep` and `V1` as it tests ours. But it is another file, with another sum.

## Same bytes

All 22,504 files were written with this folder as it lies here, and the SHA-256 sum of every one was held against the published list of sums of the Lean texts: all are the same. This took 390 processor hours on x86-64 processors with AVX-512 and version 2.41 of the GNU C library; the three C files were compiled once, by gcc 15.2. The three samples were also written on a machine with version 2.43: the same bytes.

## Heads

The stored head of a file names the program that printed it and the record by short names, some with the short name of its maker. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## What is not here

1,065 number files of boxes where one tube holds two solutions (`NRL1.PP..`) go out as texts in the folder number-files-of-pairs-and-merged-boxes-as-texts, and eleven files (ten of `NRL1.Base1`, one of `NRL1.S1`), whose last digits this program does not give, in the folder last-names-as-texts-2.
