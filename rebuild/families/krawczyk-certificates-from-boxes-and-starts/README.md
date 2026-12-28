# Krawczyk certificates, written again from boxes and starts (input 3)

`bash make.sh MODULE OUT` writes the Lean text of one module to `OUT/<its path>.lean`, byte for byte the file of the proof. `bash make_many.sh NAMES OUT LANES` does it for many at once (`NAMES`: a file with module names, or the word `all`). The family has 9,779 modules, `CLEBW1B.MK<..>.P.<root>_q<number>`, with 375,450 certificates. As texts they take 6.0 GB, packed 2.3 GB; the tables here take 85 MB.

## What a file says

A root is one branch of zeros of six equations in six complex unknowns over a region of three real parameters. The region is cut into boxes, and every file holds the certificates of up to forty of them, `D 0`, `D 1`, ..:

* `Ps`, `Ws`: each certificate is one packed number, 642 fields of the width `Ws`, whole numbers in units of 2^-80: centre and half widths of the box, the zero at the centre, its twelve radii (real and imaginary parts), its slope `V` in the three parameters, an approximate inverse `Y` of the Jacobian matrix and the three derivatives `Y1` of this inverse;
* `k0`, `k1`, ..: the certificate `D j` holds (`FCK1.OkD`): its half widths are not negative, and at every point of the box the six equations have a solution inside the region that the certificate states. The proof is a Krawczyk test in whole numbers, evaluated by the kernel;
* `cAll`: a second test of all certificates of the file (`chkM`), over their boxes in the chart (`CBs`) and with five rectangles that belong to the root;
* `sAll`: a third test, of sizes (`ksz3`), with numbers of its own (`ncL`).

The equations stand in the modules `CLEBW1BT.CV.S1`, `CLEBW1BT.CV.S2` and `WDL1.PC.Ch.mix1_face_MZ_k3_S_conj`, `WDL1.PC.Ch.mix3_face_MZ_k3_S_conj`. The files `CLEBW1B.MK<..>.R.<root>` put the pieces of a root together; they are not part of this folder.

## What the program does

`data/certificates` holds for every certificate its box, in the coordinates of the cell, and 24 small corrections; for the first one of a file, and for a few others, also a rough start. `program/certificate.cpp` computes the 642 numbers from them: the zero at the centre by Newton's method (every certificate starts from the one before), slope and inverse by elimination, the derivatives of the inverse from Taylor coefficients of first order, the radii by iteration, all in the order of operations of the program that found them. The corrections are the differences, in units of the last place, between the centre and radii so computed and those of the proof. Eight of the certificates do not come out in this way; their numbers are stored.

`data/frames` holds the texts without the packed numbers. `program/write_text.py` puts both together, and it writes a text only if its SHA-256 is the one in `data/sums.tsv.xz`; otherwise it says so and ends with code 3.

`data/graphs`: the equations of the four charts as lists of steps, with their derivatives.

## What it needs

An x86-64 processor (the program uses its 80-bit numbers), g++ with the library quadmath, Python 3 without any further package. `make.sh` compiles `certificate.cpp` at the first call; `CXX=..` names another compiler, `PYTHON=..` another interpreter. No setting, no special kind of processor: the fused steps (a b + c with one rounding) are the processor's own where it has them and written out exactly where it has not (`fused_exact.h`).

## Time

One file takes about a second (the program reads a block of 250 texts for it), the first call some ten seconds more for the compiler. All 9,779 files took one minute with 40 processes on a busy machine.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof. Lean reads no other file while it compiles these modules. The program reads nothing but this folder (`INPUTS.tsv`: none).

## Compared

Every one of the 9,779 modules was written by this program, and its SHA-256 is the one in the list of the Lean sources: 9,779 of 9,779; and once more, all of them, as on a processor without the fused step: 9,779 of 9,779. In an empty Debian 13 with nothing but this folder, its own compiler (g++ 14.2) and Python 3.13, 304 modules by lot and the four files with stored numbers among them came out the same: 304 of 304.

## What does not repeat

The head comments name the program that wrote the file first and its maker; they are stored in the compiled files and were left as they are.
