# Certified tubes over boxes of masses

90,118 Lean files, the package `EQTU`: 4,884 tubes with 18 files each (218 of them with 28 to 41). The program writes every one of them, character for character. All 90,118 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same.

## What the files say

The ten equations (`Z10`) have the complex unknowns `d0, d1, d2, d3, R01, R02, R03, R12, R13, R23` and three positive masses `m1, m2, m3`:

    d0 + m1 d1 + m2 d2 + m3 d3 = 0,        Rab^3 (1 + da db)^2 = 1  for the six pairs a < b,
    d0 R01 + m2 d2 R12 + m3 d3 R13  =  d0 R02 + m1 d1 R12 + m3 d3 R23  =  d0 R03 + m1 d1 R13 + m2 d2 R23
                                    =  m1 d1 R01 + m2 d2 R02 + m3 d3 R03.

A tube is a polynomial map: for three mass parameters in `[-1, 1]` and an inner variable `x`, a complex number with `|x| <= 1`, it gives a centre and a box for ten chart unknowns. The files of a tube `<tube>`:

* `Chart<tube>`: the ten equations in the unknowns of the chart, as a list of steps; `Link<tube>`: a solution of `Z10` in its chart form solves these equations.
* `<tube>`: the numbers of the map. `<tube>K`, `RS`, `LF`, `RA`, `RB..`, `R` (for some tubes also `YL`, `RAa..`, `RB.a.`): for every mass and every `x` exactly one point of the box solves nine of the ten equations.
* `<tube>LG`, `E`, `EA`: the tenth equation has no solution there for `|x| = 1`, nor for `255/256 <= |x| <= 1`.
* `<tube>T`: both statements in the words of the chart. `<tube>Z`: inside, the tenth equation has exactly the stated number of zeros (one to four), counted with multiplicity.
* `<tube>F`: the tube as one object of the region kit: for every mass at most that many solutions.
* `<tube>H` (for two tubes in parts `HD`, `HE.`): three second-order expressions have a real part `>= 0` at every solution of the tube.

## How the program works

`data/numbers/` holds the coefficients of the maps (744 MB), `data/text/` the texts without their long numbers (5 MB, one kind of file behind the other); as texts the package takes 99 GB, packed 3.3 GB. `program/tube_numbers.py` writes the packed integers of the main file again and computes the three long lists of `LF`, `LG` and `RA` (or `YL`): these are the values of Lean's own row program for the numbers of the tube, polynomials of degree 6 or 8 in the masses with 128-bit coefficients and a bound for everything cut off. Only whole numbers are used, so every machine gives the same digits.

The coefficients were found by a search in floating point on several kinds of processors and cannot be found again digit for digit; so they are saved, and this program is not the search.

## Use

    bash make.sh EQTU.EQG2z300013LF OUT
    bash make.sh all OUT 16

The second line writes 99 GB into `OUT`. The program needs Python 3.8 or later and `zstd`. If there is a C compiler (`cc`, `gcc` or `clang`, or the one that `CC` names), `program/taylor.c` is compiled once into `OUT/.build/`; before it is used its result for a test product is held against the Python. Then a tube takes one to three seconds and all files 2.5 processor hours. Without a compiler the same whole numbers are computed in plain Python, some 30 seconds a tube. Both ways give the same files, and every file repeats to the byte.

Lean reads no data file and starts no program while it compiles these files. They were compiled with `--threads=1 -Dlinter.all=false -DElab.async=false`.

The heads of the files are the stored ones: they name the makers and their programs.
