# Kills of certified tubes

A program that writes 8,801 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the files `LBHCK6.<zero>K<j>` of input 33, which close 210,033 tubes.

A tube is the neighbourhood of one solution of the equations over a small box of masses. Its certificate stands in a module of the package `LBHCRB`, up to 25 certificates a module. The file `LBHCK6.<zero>K<j>` takes the tubes of the certificate module `LBHCRB.<zero>C<j>` and proves for each of them, in the namespace `<tag>N<number of the tube>`:

* `theorem k6`: for every set `M` of masses inside the set that belongs to the certificate (`MsetNK`), the tube over `M` has the six kills (`Kill6`): no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, has its point in the tube, in one of its two images when the six numbers R are multiplied by a third root of unity (`omegaR`), or in the mirror images of these three (`negD`).
* `theorem facts`, where the certificate is in the standard chart: for closed `M` the facts of a tube (`TubeFacts`), a bound (`LBdd`) and the six kills together.

The whole tube, or up to 64 pieces of it, is ruled out by one of six tests in whole numbers, which the kernel computes: `eChk` (energy), `hChk` (hold on all three rotations with the heavy pair in pair form), `pChk` (hold or cone with any pairs in pair form), `fChk` (cone), `dChk` (two heavy bodies), `t1ChkE` (one or two dominating bodies). The program looks for the pieces and for the numbers that a test needs, and writes them down.

## How to write a file again

    bash make.sh LBHCK6.rbN_Z0900K33 OUT

THE TEXT OF THE CERTIFICATE MODULE HAS TO STAND THERE FIRST, here `OUT/LBHCRB/rbN_Z0900C33.lean`: the certificates are read out of it. The folder `tubes-up-to-infinite-mass-ratios` of this release writes these texts; `names/certificate_modules.txt.zst` has their names; four small ones, for the samples, lie in `data/certificates`. `bash make.sh @LIST OUT LANES` does all modules of a list, each in a process of its own.

* `data/kills.tsv.gz`: one line a file: its name, the edition, the tag, the numbers of the tubes that it closes.
* `program/make.py`: reads the certificates and calls the writer. `program/write_kills.py`: the text of a file. The files were written in six editions of one program; they differ in the kinds of tests that were tried and in the names of theorems on pieces.
* `program/pc_emit_v8.py`, `program/pc_emit_v4.py`: how a tube is cut and which test is tried. The other files are the tests, step by step in whole numbers as Lean computes them, and the search for their numbers. The comments at their heads describe also command lines that are not here.
* `program/same_digits.py`: the length of a complex number, the same in every build of Python.

## What repeats

Every one of the 8,801 files was written once by this program as it lies here, under Python 3.13.5 (Debian 13), and its SHA-256 is the one in the list of the Lean sources. One file in ten (880) was written a second time under Python 3.14.4, with the same result.

The numbers that are written are whole numbers; the search for them uses some floating point numbers as guesses.

Needs Python 3.11 or later, nothing else. Mostly 5 to 60 seconds a file on one processor, some ten minutes for the files of one zero (`rbPB2_286`).

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of each file names the program that wrote it and the makers of two programs. The heads are left as they are; for this reason these names stand in one line of `program/write_kills.py`.

## The other files of the package

215 files of `LBHCK6` were written in other ways; they are among the texts of this release (folder `corner-charts-unions-and-kills-as-texts`).
