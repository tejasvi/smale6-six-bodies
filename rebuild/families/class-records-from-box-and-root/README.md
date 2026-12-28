# class-records-from-box-and-root

A program that writes the number files of twelve packages, byte for byte: 36,863 Lean files out of 5.6 MB of programs and tables. A file with the letter a in its line of `data/records.tsv` needs an x86-64 processor with AVX-512, one with the letter c a processor with AVX2. In 26,135 of the 36,863 files one word of the head is left out (see below, "The head").

    bash make.sh NF2N.S1o128x229o512x15o64x1o128x1o512x1o64xf35.R2RecV1 OUT

| package | files | a file has | what it is |
|---|---|---|---|
| `NF2M` | 4,674 | 108 classes, about 29 MB | boxes near a root for small values of the third parameter |
| `NF2N` | 13,393 | 12 classes, about 3 MB | the partner boxes: the twelve classes that run off when the third parameter tends to zero, in rescaled unknowns |
| `NF2A` | 1,268 | 92 to 119 classes, 25 to 34 MB | boxes near a root for the other values |
| `NF2D` | 96 | 106 to 116 classes | such boxes, a few classes left to other records |
| `NF2E` | 29 | 100 to 117 classes | the same, other classes left out |
| `NF2H` | 23 | 100 to 117 classes | the same, again other classes left out |
| `NF2T` | 103 | 120 classes, about 32 MB | boxes with all classes in one record |
| `NF2G` | 3,971 | 4 classes, 1.1 MB | the four classes beside a curve on which two of them meet |
| `NF2S` | 2,938 | 1 to 4 classes, about 0.8 MB | a few classes over a smaller box, one test on rescaled numbers |
| `NF2X` | 3,694 | 1 to 14 classes, about 1.2 MB | a few classes over a smaller box |
| `N3BH1` | 3,374 | 12 classes, about 3 MB | the twelve classes that run off, in charts of a thin strip beside a face |
| `NFV` | 3,300 | 2 pairs of classes, 1.3 MB | two larger tubes, each around two solutions that come close to each other |

## What such a file says

It holds numbers, and one small theorem, `box_ok`: there is one centre and one positive half width for each of the three parameters (in `NFV` a second one, `hcs`: the list of centres has three entries). The name has the box, three centres and three half widths (`3o128` is 3/128), and the number of the root, 1 or 2, of the limiting equation. Over the box there are 120 classes of solutions near this root. For a class the file has one certificate `RC0`, `RC1`, ..: a polynomial of degree 8 in the three parameters for each unknown, which follows the solution over the box, an approximate inverse of the derivative (polynomials of degree 4), radii, the inequalities that keep the tube away from the walls, and enclosures of a few keys; `RU` is the certificate of the last unknown, which all classes have in common. `KSM` names, for every pair of classes, the key in which their tubes lie apart. In `NFV` there are `DR0`, `DR1` (the larger tubes), `H0`, `H1` (hulls that hold both solutions of a pair) and `AT0`, `AT1` (the cover by small discs) in their place. The numbers are whole numbers in units of 2^-60, packed into long hexadecimal numbers.

The short files beside it (`..Ch<k>V1`, `..Sep<k>V1`, `..V1`) let the Lean kernel compute that the certificates are right and that the tubes lie apart. They stand in other folders as texts; with `ALL=1` in front `make.sh` writes them too, beside the number file.

## How the numbers are found

1. **Start.** `data/solutions_at_the_reference_point.json` has the solutions at one point; they are followed to the centre of the box by Newton steps (`lp1_seedcont_v6.py`; for `NF2N` and `N3BH1` then into the rescaled unknowns, `lp1_e2lowseeds_v1.py`, `lp1_e2lowseeds_lab_v1.py`). For `NF2G` and `NFV` the start is a point of a curve on which two solutions meet (`data/curves.json`, `nf_seedpair_v2.py`).
2. **Certificates.** `lp1_gen_box_v8.py` (`NF2N`, `N3BH1`: `lp1_gen_box_v13.py`, `NFV`: `nf2_genpair_mk_v3.py`) follows every solution over the box, fits the polynomial, rounds it, and enlarges the radii until the test in whole numbers passes. It is the test that the Lean kernel repeats; `exact_checks.c` computes it quickly, and without a C compiler the Python form gives the same whole numbers.
3. **Text.** `emit_tab_leaf_v16g.py` (`NF2N`: `emit_tab_leaf_ns_v3.py`, `N3BH1`: `emit_tab_leaf_ns_v5.py`, `NFV`: `nf2_emit_pairrec_mk_v3.py`) writes the Lean files.

The equations stand in `data/kind_*.json` and `data/equations_*.json` as straight-line programs. One line of `data/records.tsv` belongs to a file: its name without `RecV1`, the letter (below), the name of the record in the head of the text, the set of equations and tests, the classes (a list; a list of those left out, after `-`; a curve; in front of a `|` a larger box to whose centre the solutions were followed first, with `c:` if that was done in the way of the letter c), and the disc of the last unknown (a two-power, or after `r` the radius in units of 2^-60); for `NFV` the curve and the number in the head; last the first 16 digits of the SHA-256 of the file.

## The head

The head `/-! .. -/` of a text names the program that wrote it and the record file it was written from. In 26,135 files the published head has the name of one of our folders in front of the name of the record file. The program leaves this word out (a neutral head); nothing else is changed, and the number of lines stays the same. `data/new_sums.tsv` has for each of these files the SHA-256 of the published text and the SHA-256 of the text that the program writes. Lean stores the head in the compiled file, so the compiled file differs there too; names, statements and proofs are the same. All other files, 10,728, are the published texts byte for byte.

## The last digits

Step 2 uses floating-point numbers. The files were made on several kinds of processors, and the last digits of small linear systems (numpy with OpenBLAS) differ between processors with AVX-512 and without it. `linear.c` works these systems out in single operations, in both ways (its steps stand in the order of OpenBLAS and NumPy; their notices are at the head of the file). For the rest the program asks numpy's library for the routines of the processor on which the file was made, so a file with the letter a needs a processor with AVX-512; without it the program may stop with an error and write no text. The letter in `data/records.tsv` says in which way a file was made:

| letter | files | as on a processor |
|---|---|---|
| a | 31,467 | with AVX-512 |
| c | 5,396 | with AVX2, without AVX-512 |

A capital letter (94 files) means that the solutions were followed over the box by the small C library `tracker.c` in place of numpy. `same_digits.c` gives the square root and the absolute value of complex numbers the digits of the C library glibc 2.43, with which the files were made. What was tried stands below, under "What was compared".

The program compares its file with the sum in the table. If it should differ (no C compiler, or another kind of processor), it says so and ends with code 3; such a text has other last digits than the published one, and Lean was not run on it. The files that stand above these ones (the short files, the joins) were compiled only with the published digits, so do not mix them with a text that ended with code 3.

## Versions and time

Python 3.14.4 (3.13.5 gave the same files), numpy 2.5.3, python-flint 0.9.0, mpmath 1.3.0, and a C compiler (gcc or clang); without one the program runs as well, slowly, and some files then come out with other last digits. `PYTHON=/path/to/python3` chooses the Python, `PROCESSES=n` the number of processes (default 8), `CC` the compiler; `LINEAR`, `EXACT_CHECKS`, `TRACKER` and `SAME_DIGITS` may name the four libraries when they are compiled already. A file of `NF2G`, `NF2S`, `NF2X` or `NFV` takes 5 to 15 seconds of processor time, one of `NF2N` or `N3BH1` 15 to 25 seconds, one of the others 1.5 to 3 minutes, divided by the number of processes.

## What was compared

Each of the 36,863 files was written anew by the program, and the SHA-256 of the text was held against the list of published sums (for the files with a neutral head after putting the word back that is left out here): all are equal. 27,540 of them were written with the programs exactly as they lie here, the other 9,323 with the state before the last small changes, in which one C file and two loops of another one were replaced by forms that give the same digits. 237,575 of the short files beside them were written in the same runs and compared too: all are equal.

A draw of 45 files, three of each kind, came out the same (1) with this folder under a plain Debian 13 (Python 3.13.5, glibc 2.41, gcc 14.2, numpy and python-flint from the Python package index) on an AMD processor with AVX-512, (2) on an Intel processor with AVX-512, (3) on an AMD processor, in a test copy with numpy set to the other kernels.

## What it reads

Only this folder; nothing from another one.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Lean reads no other file and starts no program while it compiles such a text.
