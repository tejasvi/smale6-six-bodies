# Certificates for the roots of the mixed quartic over boxes

2,312 modules `QSGap.<run>R.M<n>` (one root) and `QSGap.<run>P.M<n>` (a pair of roots). Each file holds some 10 to 100 theorems of
one form. `HexProp B Rb`: for all real (ρ2, ρ3, s) in the box B with s > 0 the mixed quartic at ρ2, ρ3, s³ has a root in the rectangle
Rb. `QCertProp B Dq`: for the same points the quartic has a factor of degree two all of whose roots lie in the rectangle Dq. The files
above put these boxes together where the leaves of the core and of the gaps need the places of the roots.

The programs write every one of these texts again byte for byte. The texts take 2 GB packed, this folder 3.5 MB.

    bash make.sh QSGap.PC1R.M2000 OUT        one module (and the others of its part)
    bash make.sh all OUT 32                  all of them with 32 processes

## What the programs do

`data/<run>/roots.jsonl.xz` and `pairs.jsonl.xz` hold the tasks, one line a box: the box and the wanted rectangle in whole numbers and
a point near the root. They came out of the covering of the core and of the gaps by boxes; the rectangles are those that the leaves
above use. `data/RUNS.tsv` says how a run is dealt out to parts, how many boxes go into one module and how often a box may be halved.

`program/roots.py` and `program/pairs.py` take a task, find the root at the centre with numpy, choose the scale from the motion of
the root over the box, run a Newton iteration in whole numbers and test the certificate with the same whole-number program that Lean
runs (`program/lib/`, a copy in Python, operation by operation, of the Lean files `MixTMOpsV4`, `MixTMCoreV6`, `MixTMCheckV1`). If the
enclosure does not fit into the wanted rectangle, the box is halved. Then they write the Lean text.

`program/one.py` finds the part of a module and calls them.

## Versions and time

Written with Python 3.14.4, numpy 2.5.3 and python-flint 0.9.0 on processors with AVX-512, with the C library glibc 2.43. python-flint
is used for long products only; without it the texts are the same and the programs some twenty times slower.

The start of a certificate (the root at the centre and its motion over the box) is computed in floating point and then rounded to a grid of
2^-60. Its last digits hang on two things.

* The C library: `make.sh` compiles `program/same_digits.c` (some forty lines) and lays it in front, so that older systems give the digits of
  glibc 2.43. Without a C compiler `make.sh` says so.
* The processor: the published texts need a processor with AVX-512. With AVX-512 switched off, 6 of 6 files of pairs (`QSGap.<run>P`) came
  out with other last digits, and 10 of 10 files of single roots (`QSGap.<run>R`) were the same. Lean accepts such files of pairs all the same
  (3 of 3 tried), and two published files directly above still hold over them. Write all modules that you need on one machine.

`make.sh` says at its start when the processor has no AVX-512. The program holds every text against the published sum in `data/sums.xz`: when
it differs, the text is written all the same, the program says so, and `make.sh` ends with code 3. The certificate is made and tested in
whole numbers in every case.

One module costs between 5 seconds (`LC1`) and two and a half minutes (`FB1`, pairs) of one processor when its whole part is written; a
module asked for alone costs the part in which it was written, from a quarter of a minute (`LC1`) to 36 minutes (`FB1`, pairs). All
2,312 modules together take about one day of one processor, an hour with 32 processes.

## Inputs

The folder needs nothing from outside: the tasks lie in `data/`, the checker in Python in `program/lib/`.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. The files import the library only (`DblQS.RootSideV1`, `DblQS.QSide2V1`,
`DblQS.CoverV1` and `MixTMKitLok160V1`), read no data file and start no program.
