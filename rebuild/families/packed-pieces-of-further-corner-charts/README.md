# Packed pieces of further corner charts

This folder writes 3,585 Lean files: those files of ten packages that contain packed pieces, long whole numbers of about 18,000 digits. They belong to input 20 (by way of `N6H20.HcV1`, those of `C143G35A` also of `C143NRS1J.ChainV1`). Every file comes out byte for byte. The other files of these packages contain no such number and are among the texts.

| package | files here | what a file says |
|---|---|---|
| `C3RCH` | 1,288 | links between pieces: `C3RCH.Ov.ovOK` answers `true` (the inner and the outer piece hold the same solution on a cell), or `C3ARIBF.GapS16V2.gapOK2` for the ends of a chain |
| `C3V2H1B` | 1,176 | views of pieces: `C3EV.pvEqB` says that a piece written out as a Lean expression is the packed one (24 pieces a file), and pieces of its own |
| `C3ASR1B` | 607 | lists of pieces with their lengths and slabs |
| `C143G35A` | 160 | pieces in chart O and views of them |
| `C3ARNR` | 153 | the same |
| `C3AEW` | 118 | lists of pieces, pieces in chart O and views of them |
| `C143T3E` | 56 | pieces in chart E |
| `C3CRW`, `C3ARIBHB`, `C3BWJ` | 27 | pieces in chart O, tests of ends, views |

The names stand in `names/`, one list for each package.

## What a piece is

A piece follows one solution of six polynomial equations in six complex unknowns over a box: a real parameter in an interval (the slab) and a complex one in a disc. The equations of a chart are lists of terms (`rowsIO`, `rowsIA`, `rowsIAP`, `rowsIBV` of `C3ARIBH1` and `rowsIinvK` of `C143CHL`; here `data/rows.txt`). A piece is one natural number that packs

* 70 whole numbers: box, scales of the unknowns, two radii, a contraction factor, and bounds for the six equations and for the 36 entries of a matrix;
* six polynomials in the two parameters, which follow the solution (unit 2^-60);
* 36 polynomials: a scaled inverse of the derivative.

`C143ESC.Pack.decode` unpacks it. `C3ARIBH1.PackCorn.pieceAllRN` is the test in exact whole numbers from which it follows that in the tube of the given radius around the polynomials there is exactly one solution over every point of the box; the kernel runs it (`decide +kernel`).

## How the numbers are written

The texts show 195,685 numbers and more than 22,000 views, but only 36,262 different pieces.

1. `data/pieces.txt.xz` has one line for each different piece: its box, the degrees, the two radii and the factor, and a start for the solution over the centre of the box.
2. `program/pieces.cpp` makes the whole number out of such a line. Newton's method leads from the start to the solution over the centre and from there to the 16 x 16 points on two circles around the box; a discrete Fourier transform gives the polynomials, rounded to whole numbers. All this is double arithmetic in a fixed order, the one in which the numbers were first computed with Python and numpy (`floats.h`, `linear6.h`, `circle.h`), and no function of a mathematical library is called but square root and fused product, so that every processor gives the same digits. Then the bounds follow in exact whole numbers (`exact.h`).
3. 32,121 of the 36,262 numbers come out in this way, digit for digit. 4,141 are kept in the table as they are: most of them belong to other charts, the others were reached from other starts.
4. `program/write.py` puts the numbers into the texts. `data/texts.xz` has the texts with signs in place of the numbers; a view is written out of the same number.

Nothing about the search has to be trusted: the theorems say only that the exact tests pass.

## Running it

`bash make.sh MODULE OUT` writes `OUT/<path of MODULE>.lean`, `bash make.sh all OUT 8` writes all files with 8 processes, and `bash make.sh all - 8` writes nothing and compares every text with `data/sums.tsv.xz` (module and SHA-256 of the Lean sources). It needs Python 3.8 or later (nothing beside its own library) and a C++17 compiler; `pieces` is compiled once into `build`.

`bash make_many.sh NAMES OUT 8` writes the texts of all modules that stand in the file NAMES, one a line, with 8 processes.

A piece takes .03 seconds, all files together twenty minutes on one processor. All 3,585 files (3.2 GB) were written once in this way, and compared once more with the program compiled for any x86-64 processor: every SHA-256 is the one in the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored heads of the files name their makers and the programs that wrote them first, nothing else.

## Notices

The order of the operations in `linear6.h` is that of OpenBLAS, the one in the transform of 16 points in `floats.h` that of pocketfft. Both are free software under the BSD 3-clause licence:

OpenBLAS: Copyright (c) 2011-2014, The OpenBLAS Project. pocketfft: Copyright (C) 2010-2022 Max-Planck-Society, author Martin Reinecke.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following conditions are met: 1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer. 2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in the documentation and/or other materials provided with the distribution. 3. Neither the name of the copyright holder nor the names of its contributors may be used to endorse or promote products derived from this software without specific prior written permission. THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
