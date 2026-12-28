# Finer certificates of the far region

This folder writes the 44,915 Lean files whose names begin with `FARF.`, byte for byte. They belong to input 3 and go with the folder `certificates-far-region`, which writes the coarser certificates.

## What the files say

In the far region the equations of the problem are a system of six equations in six complex unknowns, with polynomial coefficients in three real parameters. A certificate follows one solution over a box of the
parameters: centre and half widths of the box (`c0_pc`, `c0_h`), the solution as polynomials of degree 8 (`c0_Xn`), an approximate inverse of the derivative as polynomials of degree 4 (`c0_Yn`), the radii of the tube
(`c0_rR`, `c0_rI`), and rectangles that hold the coordinates which later files compare (`c0_HC`, `c0_A2`). All numbers are whole numbers over 2^64. The test in `c0_ok` is a Krawczyk test over the whole box, computed
by the kernel; what it means is proved in the module `MixTMCheckV1` (`checkE_sound`). Where a certificate was too coarse for its later use, its box was cut, and every part has a certificate of its own:

* 22,482 files `..M<n>`: the finer certificates, mostly four a file, 91,531 together. The test is `W0AB.C0.checkC0` for one solution, `FAR.checkCI` for a solution near infinity, `FAR.checkPF` for two solutions that are
  followed together (eleven unknowns; 1,390 certificates).
* 21,877 files `..S<n>`: the tubes of these certificates lie inside the tubes of the coarser ones (`Y2SUB.subOK`, `W0ASUB.subOKN`), so that both speak of the same solution.
* 528 files `..U<n>`: the parts fill the box. A property that holds for all blocks (`certF`, `certFZ`, `certI`, ..) of the finer certificates holds for all blocks of the coarser one over its box.
* 28 files `..W<n>`: coarser certificates of two solutions, tested once more with a wider tube for the first unknown.

## How to write a file

    bash make.sh FARF.RAKM1M1 OUT           one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

Needed: a C++17 compiler with 128-bit integers (g++, or another one in `$CXX`) and xz. The program is compiled into OUT/.expand at the first call. Every text is held against its SHA-256 in `data/index.tsv.xz`; if one is
another, the scripts end with a fault. A file takes a few tenths of a second. Several calls may write into the same OUT at the same time.

## What the program does

The files hold 5.5 GB, the data of this folder 3.4 MB: a certificate is a function of its box and of the solution that is followed. A block in `data/` holds the texts with every certificate taken out; what stands there
is the kind of the equations, the number of low bits that are left out (20 and 30, in 943 certificates 8 and 18, in 104 certificates 10 and 20), and a rough zero with three or more digits, or `=` where the zero of the certificate
before is near enough. The box stands in the text. `program/certificate.inc` then goes the way of the search that found the certificates:

1. the zero at the centre of the box and the inverse of the Jacobian there, in double, both rounded to 48 binary digits;
2. ten Newton steps on polynomials with whole-number coefficients (`poly.h`, the arithmetic of the kernel's test), one degree more each time, then the inverse as polynomials by five steps Y (2 - J Y);
3. the low bits are rounded away;
4. the radii: the size of Y F and of 1 - Y J over the tube are whole numbers; a double iteration proposes the radii, whole numbers test them;
5. the rectangles: the values of a second list of instructions over the tube.

`lean.h` packs the numbers and writes the text. `program/equations.txt` has the systems and the coordinates as lists of instructions, as in the modules `FAR.P.*` and `FAR.P2.*`.

In 4,921 of the 91,531 certificates some digits of the solution or of the inverse were rounded the other way in the search, always by one unit: one digit in 1,268 of them, ten or more in 1,191. These corrections
stand in the block; everything after step 3 follows from the corrected digits. The arithmetic in double is written out (no fused steps, no library function but the square root), so that every processor and every compiler gives the same digits.

The boxes and the cuts were found by a search that halves a box until the certificate is sharp enough. That search is not part of this folder.

## Data

* `data/index.tsv.xz`, 44,915 lines: module, block, SHA-256 of the text.
* `data/b0001.xz` to `data/b0180.xz`: the blocks, some 250 texts each, neighbours together. The form of a block is described at the head of `program/expand.cpp`.
* `samples/`: five texts, as make.sh writes them.

## How it was checked

The program wrote every text of every block, and each of the 44,915 texts has the SHA-256 of the list of the Lean sources. `expand -check program/equations.txt BLOCK SUMS` (BLOCK = an unpacked block, SUMS = lines
`module TAB sha256`) does the same for one block in memory.

## What Lean reads while it compiles such a file

Only its imports.

## Heads

The comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
