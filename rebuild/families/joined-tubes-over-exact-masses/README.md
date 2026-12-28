# Joined tubes over exact masses

28,280 Lean files: the package `EQTJ` (25,501) and the package `EQTP` (2,779). The program writes every one of them, character for character. All 28,280 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same.

## What the files say

The ten equations (`Z10`) have the complex unknowns `d0, d1, d2, d3, R01, R02, R03, R12, R13, R23` and three positive masses `m1, m2, m3`:

    d0 + m1 d1 + m2 d2 + m3 d3 = 0,        Rab^3 (1 + da db)^2 = 1  for the six pairs a < b,
    d0 R01 + m2 d2 R12 + m3 d3 R13  =  d0 R02 + m1 d1 R12 + m3 d3 R23  =  d0 R03 + m1 d1 R13 + m2 d2 R23
                                    =  m1 d1 R01 + m2 d2 R02 + m3 d3 R03.

A tube (package `EQTU`) is a polynomial map: over a small box of masses it gives ten unknowns as polynomials of three mass parameters and one inner variable, and Lean has counted the solutions near it. Near the surface of masses `(m1/m2)^(1/2) + (m1/m3)^(1/2) = 1` no single tube reaches far, so 4,884 of them are joined.

* `EQTJ.<class>X..` and `XG..`: certified solutions at exact rational masses. A disc is a centre, ten radii and an approximate inverse matrix; Lean checks that exactly one solution lies in it.
* `EQTJ.<class>F..` and `T_<tube>`: over such a mass the solutions that belong to one tube are exactly those in the two or three listed discs, up to a change of sign of `d0, d1, d2, d3`. Two tubes with the same discs hold the same solutions there, and then along the whole common wall on that side of the surface.
* `EQTP.<tube>P`: some tubes have an equation with an extra factor. The file counts the zeros of that equation with multiplicity and gives the factor, so that its zero is told apart from the true solutions.
* `EQTJ.<class>S..`, `<class>C`, `<class>`, `<class>V1`: trees of cuts of the box of masses. Every leaf lies in a tube, every cut has one exact mass in front of the surface and one behind it where both sides hold the same solutions. The last file of a class gives one family of solutions over the whole range.

## How the program works

`data/text/` holds the texts without their long numbers, 33 MB in place of 5.3 GB (both packed). `program/places.py` computes the long numbers again, only with whole numbers, so every machine gives the same digits:

* a disc: Newton's method from a rough start (four to thirteen digits of `d1, d2, d3`, and which cube roots to take for the others), then the inverse of the matrix of derivatives, rounded at the scale 2^120. 141 of the 126,432 discs stand written out;
* a record `D : LBPT.Dat`, 106,112 of them: the packed polynomials of a tube taken at an exact mass, rounded at the scale 2^100. For these the program reads the text of the tube, `OUT/EQTU/<tube>.lean`. That is a file of the package `EQTU`, which the folder `certified-tubes-over-mass-boxes` writes: make it first; without it the program says which name is missing. (The one tube of the samples lies in `data/tubes/`.)

The program prints saved starts, saved places and saved trees. It is not the search that found the tubes and the trees.

## Use

    bash make.sh EQTJ.C2z3X014f OUT
    bash make.sh all OUT 16

The second line writes 11 GB into `OUT`, beside the texts of the tubes: 5 GB for the 4,884 texts that it reads, 99 GB for the whole package `EQTU`. The program needs Python 3.9 or later and `zstd`, nothing else. A file takes .1 to some 10 seconds, all of them two processor hours. Every file repeats to the byte.

Lean reads no data file and starts no program while it compiles these files. They were compiled with `--threads=1 -DElab.async=false`.

The heads of the files are the stored ones: they name the maker, its programs and the makers of the parts that a file uses.
