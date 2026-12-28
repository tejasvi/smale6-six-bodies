# Corner pieces and window pieces

This folder writes the 127,166 Lean files `PMC1P.*`: 4,891 pieces of 26 files each.
What a piece says (its last definition `piece`, of type `PieceC (LeadCoreS 1)`): over one box of three parameters there is no point of the chart that satisfies the lead equations and has its root pair in a small group around one of the two near roots.
How: once the parameters and the root are given, the other unknowns solve a polynomial system that has at most 120 solutions up to a change of sign (a theorem that every piece uses). The files give 120 tubes. Over the whole box each tube holds exactly one solution, no two hold the same one up to sign, and on every tube a test holds that rules out a point of the chart there.

`bash make.sh MODULE OUT` writes one file; `bash make.sh ALL OUT` writes the 122,275 files that hold no numbers (a few seconds).

## The 26 files of a piece `C<record>R<root>`

* `..RecV1`: the numbers. The box; for each of the 120 tubes the centre (seven to nine polynomials of degree 8 in the three parameters), the radii, the inverse of the derivative (degree 4), the test and the keys; for each of the 7,140 pairs the key that keeps the two tubes apart.
* `..Ch0V1` to `..Ch11V1`: ten tubes each pass the check. 7,332 of these files use a compiled form of the same check with the same statements.
* `..Sep0V1` to `..Sep11V1`: rows of pairs; for every pair a key takes different values on the two tubes.
* `..V1`: the join. It checks the tube of the root, the signed keys and the tests, and puts the piece together.

## Programs

* `program/make_piece.py`: finds the piece in the tables and calls the others. `program/texts.py` writes the Lean texts.
* `program/record.py`: the numbers of one record, by four programs one after the other: `seeds_band.py`, `seeds_onshell.py`, `seeds_crossing.py` (start values: closed limits at the edge of the region, then continuation to the centre of the box) and `tubes.py` (Newton steps, continuation to 12^3 points of a torus around the box, Fourier coefficients, rounding to fixed point; then in exact integers the radii, the tests and the keys, with the same check that Lean computes).
* `program/lib/`: the equations of the families, polynomials in three variables with fixed point coefficients, the check of a tube.

Nothing that these programs find is believed: Lean checks the numbers. A record with other last digits would do as well, as long as the check answers yes.

## Data

* `data/rows.tsv`: one line a record (4,034): chart, centre and half widths of the box, the parameters at the centre, the families of solutions near root 1 and root 2, the order in which the tests are tried on two families, the form of the processor (see below). The boxes lie in the corner region and in the window next to it; together with pieces of other families they cover both (files `MPCORN1.Cov*`). They were found by splitting a box until all 120 tubes pass.
* `data/pieces.tsv`: one line a piece (4,891): record, root, version of the table, form of the `Ch` files.
* `data/kinds/`: for each chart and family the equations, the outputs of the tests and the keys as straight programs, and the tests themselves as short formulas. They say the same as the kinds in the packages `PMC1`, `PMC1E2`, `HRA2`, `PXH1`, `PXC1`, `NPXLC1` and `HKP3`.

## Versions and time

Python 3.14.4 with the packages of `requirements.txt` (numpy 2.5.3, python-flint 0.9.0, mpmath 1.3.0, sympy 1.14.0). `PYTHON=/path/to/python bash make.sh ..` chooses another Python, `PROCS=8` the number of processes. The program needs nothing from outside this folder (`INPUTS.tsv`: none).
The C library matters for some records. The files were made with glibc 2.43 (Ubuntu 26.04); other builds and older versions give other last digits for the absolute value and the square root of a complex number, and some start values hang on them: under Debian 13 (Python 3.13.5, glibc 2.41) those of 9 of 160 records drawn by lot. One `RecV1` file of each of these nine records was made there: seven came out the same, two with other last digits; one more such file was found by a second tester, with the same digits on an Intel and on an AMD processor. The cure is `same_digits.c` in this folder (written for this release out of published formulas, no code of another library): compile it once, `cc -O2 -ffp-contract=off -fPIC -shared -o same_digits.so same_digits.c -lm`, and put it in front, `LD_PRELOAD=$PWD/same_digits.so bash make.sh MODULE OUT`. With it the start values of all 160 records were the same under Debian 13, and all three files that had come out otherwise were as published.
The last digits depend on the processor: 3,452 records were first made on processors with 512 bit instructions (AVX-512), 582 on older ones with 256 bit. `program/record.py` reads this from the last column of `data/rows.tsv` and chooses the routines of OpenBLAS and numpy by the environment (`OPENBLAS_CORETYPE`, `OPENBLAS_L2_SIZE`, `NPY_DISABLE_CPU_FEATURES`); what is set outside already stays. So one machine with AVX-512 gives both kinds (shown on one kind of processor, see below); on a machine without it only the 582 can be expected to come out the same, which was not tried.
The numbers of a record take 0.2 to 3 processor hours, with both roots up to 5 (measured on busy machines); all 4,034 records together take some 4,000 processor hours. A process needs up to 1.6 GB of memory towards the end of a record, with both roots more. A `RecV1` file has 3.6 to 32 MB, all of them together some 110 GB. When both roots of a record are pieces, both files are written. All other files take a fraction of a second.
`make.sh` ends with code 0 when a `RecV1` file has the checksum of `data/sums_neutral_head.tsv`, and with code 3 and one sentence when the last digits are others; the sentence names what is different on this machine, if that is known (no AVX-512, another version of numpy, a setting from outside). The file is written all the same.

## What repeats

All 122,275 files without numbers were written and compared with the list of the Lean sources: all have the checksum of the list, the joins after their old head was put back.
All 4,891 `RecV1` files (4,034 records) were written again by the programs of this folder and compared: all the same byte for byte, apart from the head. 4,309 of these files are of the 512 bit form, 582 of the 256 bit form; they have 3.6 to 32.0 MB.
This was done with the versions above (glibc 2.43) on processors with AVX-512; what an older C library changes is told above. The choice of the routines matters: with those of the newer processors the files of the 256 bit form come out with other last digits in the inverse of the derivative, and the other way round. `tubes.py` works with floating point numbers before it rounds, so another processor or version of numpy may change last digits too. Then the text differs, `make.sh` says so, and the check in Lean decides whether the numbers are good: all four such files that were tried, written on an AMD processor without AVX-512, were accepted, and the finished files directly above them hold unchanged (12 of 12 tried).

## Neutral head

The head comments of the files `..RecV1` and `..V1` named the maker and its program. Here these words are left out, with the same number of lines; nothing else is changed. So these 9,782 texts have other checksums than the list of the Lean sources. The other 117,384 texts have the checksums of the list. `data/sums_neutral_head.tsv` gives the SHA-256 of all 9,782 texts as this folder writes them; each sum of a `RecV1` file comes from a text that has the checksum of the list when its old head is put back.

## What Lean reads while it compiles

Nothing but the imported modules. The files were compiled with `--threads=1 -DElab.async=false`. A `Ch` file takes 2 to 6 minutes and 10 to 45 GB, a `Sep` file about one minute and 9 GB.
