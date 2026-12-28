# Leaves of the near part: one box and one root each

This folder writes 1,764,818 Lean files: every module of `NPGPML`, `NKW2` and `NKW3` that belongs to a leaf whose name does not begin with `PMmr`, `MPmr`, `PMmf` or `MPmf` (those have a folder of their own), and the W files of such leaves in `NPGOWNH1`, `NPGOWNH3`, `NPGOWNH4` and `NPGOWNH6`. They stand below `RCCOV1L.NPGPM.TopV14` and `RCCOV1L.NPGMP.TopV14`.

## What the files say

A leaf is a box in the three parameters tau, m2, t (the first two give the masses: m1 = tau^3, m2, and m3 = 1 - m1 - m2) together with one of two roots, r1 or r2. The box stands in the name: `PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1` is the box with centre (tau, m2, t) = (23/64, 429/1024, 425/512) and half widths (1/64, 1/1024, 1/512), root 1. `PM` and `MP` are the label cases (1, -1) and (-1, 1). A tube follows one solution of a polynomial system over the whole box: centres (polynomials in the three parameters) and radii for every unknown, an approximate inverse, and what the further tests need (kill atoms, keys). The kernel computes the test of a tube (`tubeBC`, `chunkBC`) with whole numbers.

* `NPGPML.<leaf>RecV1` holds numbers, and a small test of the box (`box_ok`): the box, 104 to 120 tubes, the tube of the root itself (`RU`), and the keys that tell the tubes apart. 14 to 36 MB each.
* `NPGPML.<leaf>Ch<i>V1` holds the test of every tube, `Sep0V1` that the tubes are pairwise apart, `V1` puts both together: the family `reg` of the leaf and its `piece`. With fewer than 120 tubes this `piece` has the count as a hypothesis, and the missing tubes stand in other files. `WxV1` prepares what the W files need. 2 to 40 KB each.
* `NKW2.KWT.<leaf>.R<r>..` (`NKW3`: with one more way to decide a tube; `NPGOWNH<n>.W.KWT`, `NPGOWNH<n>.MPW.KWT`: other package names) holds the same for four further tubes, of a kind of their own called W. `NKW2.P.<leaf>V1`, `NKW3.P.<leaf>V1`, `NPGOWNH<n>.W.P.<leaf>V1` join these four with the 116 tubes of the leaf to a piece without that hypothesis. The numbers of the four tubes take 0.4 to 0.9 MB, the other files up to 40 KB.

## How to write a file

    bash make.sh NPGPML.PMnhB23o64x429o1024x425o512x1o64x1o1024x1o512r1V1 OUT

`make.sh` calls `program/leaf.py` with `python3` (another one: `PYTHON=/path/to/python bash make.sh ..`).

* 1,455,446 of the files follow from the name and one line of `data/leaves.tsv`. They need nothing but Python and one second.
* 309,368 files (`RecV1`) need the search: start points out of the box alone, then the record. One search a leaf, 208,032 in all; it writes all `RecV1` files of its leaf. It needs numpy, python-flint and mpmath. With a C compiler it takes one to two minutes of processor time, without one about ten; the digits are the same. `LEAF_PROCESSES=8` spreads it over eight processes, the digits do not depend on their number.
* 4 files are the records of two leaves that came out of another search. They go along packed in `data/texts`, the program unpacks them: `MPnzB5o32x109o512x51o256x1o32x1o512x3o256r2`, `MPnzB5o32x111o512x51o256x1o32x1o512x3o256r2`.

Nothing is read from outside of this folder.

## Where the data come from

* `data/leaves.tsv`: one line a leaf: the form of its texts, its W files, the way of its search, the processor kernels under which it was searched, the first digits of the SHA-256 of our record texts.
* `data/forms.tsv`, `tables.tsv`, `routes.tsv`: the 34 forms of the texts, the names they use, the 30 ways of the search (N, S, W, M: four editions of one search with different start points; K: the search for the boxes next to the neck).
* `data/kinds`, `data/starts`: the programs of the equations as tables, and the start points at a few reference masses, from which the program follows them to the centre of the box. No other finished record goes along.
* `program/texts` holds the five editions of the writer and the writers of the W files as they ran. The programs are the ones we used: their comments were taken out (the syntax tree of every file was compared before and after), then file names and paths were changed. One thing is newer than our run: `exact.c`, `linear.c` and three small programs beside them (in `program/near/core` and `program/nearw/core`) do the same steps five times faster; they give the same digits, see below. From the tables in `data/kinds` only fields with notes were left out.

## The same digits

The search uses floating point numbers for its first guess and integers for the certificate, so the numbers in a record depend on the last digit of the guess. We get our bytes with Python 3.14.4, numpy 2.5.3 (with its own OpenBLAS), python-flint 0.9.0, mpmath 1.3.0 and the C library glibc 2.43 in its build for x86-64-v3, on a processor with AVX-512. Python 3.13.5 gives them too.

Many systems give three functions (hypot, cabs, csqrt) other last digits, an ordinary Ubuntu 26.04 with the same version of glibc too. The program looks at one number, and where it is another one it compiles `program/same_digits.c`, which gives these functions our last digits, and lays it in front of the search; it needs `cc`, `gcc` or `clang` for that, or `SAME_DIGITS=FILE.so` with the file compiled before. Without it about one record file in twenty comes out with other last digits under glibc 2.41 (Debian 13).

Without AVX-512 the last digits can differ as well; the text then has another sum, and the program says so at the end. Lean accepted all such records that were tried: three single ones, with the finished files directly above them unchanged (3 of 3), and three whole leaves written on a processor without AVX-512, file by file (27 of 27). All `RecV1` files of a leaf have to come out of one search; the other files hold no numbers.

A part of the leaves was searched on processors without AVX-512. `leaves.tsv` names the kernels (A or H) and the program sets them itself. For 25,085 leaves we do not know them: the program tries both and keeps the one whose text begins with our digits. If the digits do not come out under these kernels, it searches once more under the other ones. The first digits also decide between two editions of the writer that differ in three words, and between the heads of the W files, which name the file of their record.

## What was tested

* All 1,455,446 files that need no search: written with the programs and tables of this folder and compared with the list of the Lean sources, every one has its sum.
* All 309,368 record files were made with the programs and tables of this folder, by `make.sh`, one search a leaf: every one has its sum. The 4 stored texts come out of `make.sh` with their sums too. Median processor time of a search: 80 seconds.

Lean reads nothing but the imported modules while it compiles these files.
