# Tubes: the solutions of the equations over small boxes of parameters

A *place* is a small box of three parameters (s, and a complex number x + iy). Over every point of a place the seven equations of the problem have 120 solutions. A *tube* is a theorem about one of them: over a box of parameters t = s^3, x, y there is exactly one solution within stated radii of given polynomials. The Lean files made here hold nothing but such theorems, one to twenty-five in a file, each with one check that the kernel evaluates (`rowB .. = true`).

| files | what |
|---|---|
| `H17LP.<place>.Q<n>`, `KL1T..` | tubes of the solutions that keep apart in the place, whole or halved |
| `H17LP.<place>.S<n>` | tubes of the solutions that come close to each other somewhere in the place, and members of pairs, whole or halved |
| `H17LP.<place>.P<n>` | tubes for a pair of solutions as one regular zero of twelve equations |

## How a file is made

    bash make.sh H17LP.W30M10Ym3l0.Q100 OUT  one file
    bash make.sh W30M10Ym3l0 OUT             all files of a place
    JOBS=16 bash make.sh W30M10Ym3l0 OUT     with 16 processes

Needed: Python 3.11 or later, or 3.9 and 3.10 in a version since September 2022 (3.9.14, 3.10.7), standard library only (tried: 3.9.25, 3.10.20, 3.11.15, 3.13.13, 3.14.4), a C compiler (`cc`, or `CC=..`), `zstd`. No numpy, no settings; the texts are the same to the byte on every processor.

`make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

* `program/make_files.py`: from the name of a file to its text; its head explains the tables.
* `program/tubes.py`: the certificate of a tube. From the box and ONE start value it computes the solution at 729 or 1331 points of the box (Newton), fits polynomials of degree 6 or 8 to it and polynomials of degree 3 to the inverse of the derivative, and rounds everything to multiples of 2^-64. It does not compute the radii: they are read from `data/radii/`.
* `program/numbers.c`: every step in double precision whose last digits would otherwise depend on the processor or on the version of a library, written out in a fixed order.
* `program/write_tubes.py`: the Lean text.
* `data/files/<place>.tsv.zst`: for every file its tubes, for a halved tube the axes of the cuts, the kind of digits, and the second kit of each row test.
* `data/starts/<place>.tsv.zst`: for every tube that a search found: chart, orders, box (exact fractions), start value (all digits).
* `data/numbers/<place>.tsv.zst`: tubes whose start value is not at hand any more: the root out of the text and the differences of the centre and inverse polynomials to what the program computes from it.
* `data/radii/<place>.tsv.zst`: for every tube (written as in `data/files`) its radii, the numbers that stand in the published texts. The program reads them and computes nothing about them; the check `rowB .. = true` in Lean decides whether they hold.
* `data/charts.json`: the equations as straight-line programs. `data/fit.xz`: the constant matrices of the fit. `data/trial.txt`: a sum with which the program finds out whether your compiler keeps the order of the operations; it stops if not.
* `data/new_sums.tsv.zst`: for every file the SHA-256 of the text that Lean compiled and the SHA-256 of the text as this folder writes it (the two differ in the first comment, see below).
* `names/`: the names of the files, by kind.

## The last digits

The texts contain all digits of the polynomials, so a computation has to repeat to the last bit. The original searches ran on three kinds of processors, whose matrix libraries add in different orders: 1 = AMD with 512-bit steps, 2 = Intel with 512-bit steps, 3 = processors with AVX2 only. The kind stands beside every tube; `numbers.c` holds the three orders written out. A tube may stand in the texts with the digits of one kind while its halves were cut from the same tube computed on another; the tables say so for each of them.

## Where the start values come from

The 120 solutions in the middle of a place are found from its two masses; each is followed through the place, and a box is halved until every piece has a certificate. Solutions that come close to each other were covered together, a close pair as one zero of twelve equations. That search is long (some hundred processor hours) and is not repeated here: a start value is only a hint, Lean checks what follows from it.

## Tested

All 699,750 files were written by this program from the tables of this folder, and the SHA-256 of every text was held against the text that Lean compiled: 699,750 of 699,750 are the same to the byte, but for the first comment (see below). This comparison ran on an AMD processor (glibc 2.41, Python 3.14). The program compares its own arithmetic with `data/trial.txt` before it starts. The table `data/radii/` was taken from the texts that the previous edition of this folder wrote: a text gave its radii only after its SHA-256 had been found equal to the published one, so every number in it stands in a published text.

Again at your place, with 32 processes: `RAW=answers.tsv JOBS=32 python3 program/make_files.py --sums data/new_sums.tsv.zst` (some 28 processor hours; a place behind it, V28M6Y4 for instance, takes minutes).

## Time

About .025 seconds of one processor a tube, a fraction of a second to a second a file; 150 MB a process. Lean needs ten seconds to some minutes for a file and reads nothing but the text.

## neutral head

The first comment of the original texts names a maker and a program; here it is written without them, on the same line. Nothing else differs, and the compiled files are the same.
