# Leaves of small tubes: one exclusion for all pairs of signs

A program that writes 67,288 Lean files byte for byte: `bash make.sh MODULE OUT`.

A tube is the neighbourhood of one solution of the chart equations over a small box of masses; its certificate (exponents, centre polynomials and radii, all whole numbers) stands in a certificate module, a Lean file of its own with one namespace for each tube. A leaf of this folder says for one tube: the certificate has its soundness facts (`NKSound`), and the part of the tube over a region of masses has the six kills (`Kill6`: the exclusion `KillT` for the tube itself, for its two images when the six numbers R are multiplied by a third root of unity (`omegaR`), and for the mirror images of these three (`negD`)). In Lean: `theorem lf_T<k> {H : List HS} : LeafG H GiStd cert`, with `structure LeafG` of the library file `FarBoxP1/GlueGV1.lean`; the region is given by the list `H` of half-spaces in the three mass ratios. The sister folder `leaves-of-small-tubes-six-kills` proves the same statement in another way for other tubes.

The proof cuts the tube into at most 16 pieces (halves along one of its three coordinates, at most five cuts deep). On every piece one exact test shows that every zero of the equations in it has the property `T1P`, pair of signs by pair of signs (`KZL.leafT1`). The program looks for the pieces and for the numbers that the test needs, and writes them down.

## Files of one leaf

For the leaf `BKXE0214P003T.G000T4` (tube `T4` of the certificate module `BKXE0214P003C.V000`):

* `...G000T4`: the theorem `lf_T4`; with up to four pieces everything stands here;
* `...G000T4B` where there are more than four pieces: the certificate once more as a literal;
* `...G000T4P0`, `P1`, ..: the pieces, four in a file.

`H<n>T<k>` belongs to the module `C<n>` (first version of the check of certificates), `G<n>T<k>` to `V<n>` (second version). The last letter T of the package becomes C in the name of the certificate package.

## How to write a file again

    bash make.sh BKXE0214P003T.G000T4B OUT

writes all files of this leaf below OUT; `bash make.sh @LIST OUT LANES` does it for all modules of a list. THE TEXT OF THE CERTIFICATE MODULE HAS TO STAND THERE FIRST, here `OUT/BKXE0214P003C/V000.lean`: the certificate is read out of it. These 5,034 modules (`BKX..C`, listed in `names/certificate_modules.txt` and named in `INPUTS.tsv`) are written by the folder `certificates-of-small-tubes` of this release; three of them, for the samples, lie in `data/certificates`.

`data/packages.tsv` has one line a package: its name and all its leaves with their number of piece files. So it is also the full list of the files.

* `program/make.py`: reads the certificate and calls the writer. `program/write_tube.py`: the pieces and the text of a leaf.
* `program/kzl_twin_v1.py`: the test in whole numbers, step by step as Lean computes it, and the search for its numbers. The other files are the arithmetic that it uses; parts of them serve other tests and are not called here.
* `program/same_digits.py`: see below.

## What repeats and what does not

Every one of the 67,288 files was written once by this program under Python 3.13.5 (Debian 13), and its SHA-256 is the one in the list of the Lean sources. One leaf in ten (1,591 leaves, 6,718 files) was written a second time under Python 3.14.4, with the same result. After these runs three small things were changed that write nothing: the line of `program/make.py` that starts the processes (every leaf now has a process of its own), the name of one function that is not called here, and a comment.

Everything that is written is exact arithmetic. Only guesses (four square roots, the order in which pairs of signs are tried) are found in floating point and then rounded to whole numbers. Two builds of Python differ in the last digit of the length of a complex number; `program/same_digits.py` writes this one step out, so that every build gives the same digits. Python 3.13.5 and 3.14.4 on Linux give the same texts.

Needs Python 3.11 or later, nothing else. About 10 to 60 seconds a leaf on one processor, .3 GB of memory.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of each file names the program that wrote it and two makers of programs. The heads are left as they are; for this reason these names stand in one line of `program/write_tube.py`.
