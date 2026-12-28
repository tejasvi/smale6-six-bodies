# Tubes of the near roots on boxes of the masses: the records

A program that needs almost no table. It writes 28,694 Lean files of the package `MMN1B`, the ones whose names end in `RecV1`: 16,504 with 104 records (`KB`, 29 MB of text each) and 12,190 with 12 records (`KE`, `KF`, 3.5 MB each). As texts they would be 55 GB packed. For 67 of these files the program gives other last digits; their texts lie packed in `data/stored`, and `make.sh` writes them from there. 12 further names (`texts.list`) go out as texts.

The same programs also write 16,504 files `MMN1B.KW.B<box>skipR<root>` with the last four classes of each of the larger records (0.8 MB each), the 367 records of the package `MMOK1B` on boxes at the outer edge (182 `KB`, 185 `KE`), and 552 records `KL.S<box>x3` for small T, in a chart whose third parameter is the square root of T.

    bash make.sh MMN1B.KE.B9o64x127o256x23o64x1o64x1o256x1o64xonly.R1RecV1 OUT

writes `OUT/MMN1B/KE/B9o64x127o256x23o64x1o64x1o256x1o64xonly/R1RecV1.lean`. Everything follows from the name: the centres 9/64, 127/256, 23/64 and the half widths 1/64, 1/256, 1/64 of a box in three parameters (cube root of a small mass, second mass, cube root of T), and the number of an outer solution (`R1`, `R2`).

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

Near an outer solution the equations split off an inner problem with 104 classes of solutions (12 of another kind for `only`). A file holds for each class, as integers in units of 2^-60:

* `cen`: its unknowns as polynomials of degree 8 in the three parameters of the box;
* `Y`: an approximate inverse of the linear part, polynomials of degree 4;
* `rad`: radii; `keys`: some functions of the unknowns, as polynomials with radii, by which two classes are told apart; `atoms`: which inequality excludes the class;

and the tables `KSM`, `KNM`, `SGM`: for each pair of classes the key that separates them. The files `..Ch0V1`, `..Sep0V1` and so on (folder `tests-and-joins-of-the-near-roots`) let the kernel check the tests on these integers. A record that is wrong would make them fail; nothing is believed because it stands here.

## How the program works

* `program/make.py`: reads the name, calls the two programs below and writes the text.
* `program/make_w.py` with `program/w_tubes.txt` and, for degree 10, `program/w_tubes_10.txt`: the same for the names `KW`: the two programs below are asked for the four classes in the chart W alone, and their numbers are put into the frame. By which key two of the four are told apart, 5 as a rule and 7 or 8 in some files, is not in the name; the program takes the keys that give the sum of the table.
* `program/make_outer.py`: the same for `MMOK1B.KB`: there the classes for which no inequality excludes them stand at the end of the record.
* `program/make_low.py`: the same for the names `KL`, with `program/lib/lp1_e2lowseeds_v1.py`, `lp1_seedcont_v6.py` and `lp1_gen_box_v9.py`, the programs of the search for small T, and `data/rows_NAs.json`, `rows_NBs.json`, the equations of its two charts.
* `program/lib/mm_seeds_v3.py`: follows the solutions from one known point (`data/start_solutions.json`) to the centre of the box.
* `program/lib/mm_gen_box_v4.py`: takes each solution round a torus of 12 x 12 x 12 complex points about the box by Newton steps, gets the polynomials by a Fourier transform, rounds them (52 bits for the centres, 32 bits for the inverse), and widens the radii until the same integer test that Lean makes passes.
* `program/lib/exact.c`, `linear.c` with `fast_exact.py`, `fixed_linear.py`, `fast_build.py`: the polynomials with whole numbers and Newton's method in C, the same numbers some eight times faster than in Python; without a C compiler Python does it.
* `data/kind_*.json`: the equations and tests of the kinds of records, as straight-line programs.
* `data/sums.tsv.xz`: the first 16 digits of the SHA-256 of our texts.
* `data/stored/`: the 67 texts that are stored, packed with xz; `program/stored.py` writes them.

## The last digits

The centres have 52 bits, so their last digit hangs on the order in which small systems of equations are solved, and numpy takes that from the processor. Our files were made on machines with and without AVX-512. `program/same_linear_algebra.py` with `program/fixed_linear.c` solves these systems in plain C in the order of the one or of the other kind of processor, so the processor of the reader does not matter. It needs a C compiler (`cc`); without one numpy does it, and part of the files get other last digits. `make.py` takes the first order, then the second, until the text has the sum of the table, and after them degree 10 in place of 8 (and 5 in place of 4 for the inverse), which a few boxes have.

The GNU C libraries 2.41 (Debian 13) and 2.43 do not agree in the last digit of the length of a complex number; `program/lib/same_digits.py` computes it as 2.43 does, whatever stands on the machine. Some square roots in the start values still take their length from the library: under 2.41 about three in a hundred of the files `KW` and more than half of the files `KL` come out with other last digits. `make.sh` then ends with code 3 (for a file `KL` after some ten minutes, because every order is tried first), and `rebuild.py` makes such a file again with `files/same_digits.c` in front, which gives ours (tried in a plain Debian 13: 241 names, 221 of them `KW`, and some fifty of the files `KL`, all right). Who makes files `KL` without `rebuild.py` puts it in front from the start; the head of that file says how.

If no order gives the sum of the table, the file is written all the same, with other last digits. The program has then made the same integer tests on it; Lean accepted the four such files `KL` that were tried, and the twelve finished files directly above them hold unchanged; other kinds were not tried.

The 16,504 files `KW`, the 367 records of `MMOK1B` and the 552 records `KL` were written and compared in the same way, on processors with AVX-512: every one has the sum of our list.

Versions: numpy 2.5.3 and python-flint 0.9.0 (FLINT 3.6.0) with Python 3.14.4 or 3.13.5.

Tested: all 28,694 files were written with this program on processors with AVX-512 and compared with the sums of our list: 28,627 were the same. For the other 67 the small systems are nearly singular on the way from the known point to the box; the last digits of a start value were others when our file was made, or the way stops at a bound that it had just passed then. These 67 texts are stored. Before that, names drawn at random had come out right in a plain Debian 13 (Python 3.13.5, g++ 14.2) with the AVX-512 parts of numpy switched off (227 of 228) and under Ubuntu 26.04 (Python 3.14.4, numpy 2.5.5). The program ends with code 3 when no order gives the sum.

A file with 104 records takes about a minute and a half of one processor for each order, one with 12 records or a file `KW` about ten seconds, and the compiler ten seconds more. The files `KL` take two minutes and more, those of `MMOK1B.KB` some five. Who makes many files calls `COMPILED=FOLDER bash make.sh MODULE OUT`: then the C programs are compiled once and kept in FOLDER. `PROCESSES=..` says how many run at a time (12 if nothing is said; some 100 MB of memory each).

The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
