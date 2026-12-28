# Tests over tubes: no central configuration with positive masses inside

A *place* is a small box of three parameters (s, and a complex number x + iy). A *tube* is a box of parameters t = s^3, x, y together with centre polynomials and radii that hold exactly one solution of the equations (the folder `tubes-close-pairs` makes the theorems about the tubes themselves). The Lean files made here take such tubes and show, by a check that the kernel evaluates, that none of the solutions inside belongs to positive masses. The files `JKFar.QL..` show another thing: no end of a curve of solutions with m4/m0 in the stated range has its block there (`KillQ`, by `RG.RestBoxKillAll`), apart from ends that other files treat.

| files | what |
|---|---|
| `JKFar.P<place>..` | tubes of the solutions that keep apart in the place: the quotient of two masses keeps away from the positive numbers |
| `JKFar.QS<place>..` | the same for solutions that come close to each other, and for members of pairs |
| `JKFar.Q<place>..` | the same for both members of a pair held in one tube |
| `JKFar.QL<place>..` | a bound of Hoelder type with one light body, both members of a pair |

## How a file is made

    bash make.sh JKFar.PV30M7Y8AB1 OUT       one file
    bash make.sh V30M7Y8 OUT                 all files of a place
    JOBS=16 bash make.sh V30M7Y8 OUT         with 16 processes

Needed: Python 3.11 or later, or 3.9 and 3.10 in a version since September 2022 (3.9.14, 3.10.7), standard library only (tried: 3.9.25, 3.10.20, 3.11.15, 3.13.13, 3.14.4), a C compiler (`cc`, or `CC=..`), `zstd`. The texts are the same to the byte on every processor.

`make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

* `data/files/<place>.txt.zst` holds the texts with gaps: where a file quotes the centre polynomials and the radii of a tube stands a sign @, and the line before the text names the tubes in their order.
* `data/starts/<place>.tsv.zst`: for every tube chart, orders, box (exact fractions), start value (all digits). `data/numbers/`: tubes whose start value is not at hand any more: the root and the differences to what the program computes from it, or (216 tubes) the numbers themselves.
* `program/tubes.py` computes the centre polynomials from there (its head explains how; `numbers.c` is its C part; the same two files as in the folder `tubes-close-pairs`), `program/make_files.py` fills the gaps.
* `data/radii/<place>.tsv.zst`: for every tube its radii, the numbers that stand in the published texts. The program reads them and computes nothing about them; the checks in Lean decide.
* The other numbers of a text (fitted polynomials G, h, r1, r2 of low degree, their margins, the cuts of the s-range) are data here: they came out of a small least-squares search for every tube; they are only hints, the check in Lean decides.
* `data/where.tsv.zst`: the place of every file. `data/new_sums.tsv.zst`: for every file the SHA-256 of the text that Lean compiled and the SHA-256 of the text as this folder writes it (the two differ in the first comment, see below).

## Tested

All 37,806 files were written by this program from the tables of this folder, and the SHA-256 of every text was held against the text that Lean compiled: 37,806 of 37,806 are the same to the byte, but for the first comment (see below). This comparison ran on an AMD processor (glibc 2.41, Python 3.14). The program compares its own arithmetic with `data/trial.txt` before it starts. The table `data/radii/` was taken from the texts that the previous edition of this folder wrote: a text gave its radii only after its SHA-256 had been found equal to the published one, so every number in it stands in a published text.

Again at your place, with 32 processes: `RAW=answers.tsv JOBS=32 python3 program/make_files.py --sums data/new_sums.tsv.zst` (some 7 processor hours; a place behind it, V30M7Y8 for instance, takes minutes).

## Time

About .02 seconds of one processor a tube, one to a few seconds a file; 150 MB a process.

## neutral head

The first comment of the original texts names a maker and a program; here it is written without them, on the same lines. Nothing else differs, and the compiled files are the same.
