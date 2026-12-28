# One zero of the equations over a band of masses, by cells and trees

A program with its tables. It writes 21,057 Lean files of the packages `BBK`, `CEDB01` and `LNSB1` byte for byte; `MAP.tsv` has one line for each kind,
and every name fits exactly one line. They stand below the theorem `D3ASM1.LastThmR23` (input 33).

## What the files say

A system of ten complex equations in ten unknowns depends on three real parameters, the masses `m1`, `m2`, `m3` (the first body has the mass 1). The three packages
treat the band of masses in which the last body has at least 512 times the mass of the one before (`512 m2 <= m3`). They follow single zeros of the system through
this band: in the coordinates of a chart the band is cut into small boxes, each with a certified tube (a cell), and a tree or a group says how the tubes are joined.

| names | number | content |
|---|---|---|
| `BBK.<name>c<n>`, `CEDB01.<name>c<n>`, `LNSB1.<name>c<n>` | 17,825 | cells: for each small box the certificate `D` (integers), its test by the kernel (`chk`, and `chkF` in a short form), and that the tube holds exactly one zero over every mass of the box (`ok`, `o`, `piece`); in `CEDB01` and `LNSB1` also the condition `T1P` at it (`k<i>`) |
| `BBK.<name>T`, `CEDB01.<name>T`, `LNSB1.<name>T` | 679 | trees and groups of cells: the tubes hold exactly one zero over every mass of a box or of a union of boxes, inside a region (`piece`) |
| `CEDB01.<name>P<n>`, `LNSB1.<name>P<n>`, `LNSB1.<name>GX<n>` | 1,601 | parts of the large trees and groups: neighbours fit (`c`, `x`), every cell is proved (`o`), `T1P` (`z`) |
| `BBK.<name>BDP`, `BBK.<name>J` | 130 | the trees of one zero in two or three charts joined to one piece over a whole part of the band |
| `BBK.<name>K` | 775 | `T1P` at every zero of a tree or of a joined piece (`kill`, `piece_kill`) |
| `CEDB01.<name>R`, `LNSB1.<name>R` | 45 | the regions of the masses, root boxes, test points |
| `LNSB1.L2P1S`, `LNSB1.L2Q1S` | 2 | cells with two zeros each, out of the package `BPAIR`, as the leaves of one tree of boxes |

`<name>` stands for one zero and one chart. `T1P` is a condition on a zero of the system: for all bodies' places that belong to it, all signs `a`, `b`, every choice of
the four square roots `y` and every real number `t > 0`, the weighted sum of the `y` with the signs `a` plus `i t` times the one with the signs `b` is not 0.

## What the program does, and what it is not

The certificates come out of searches in floating point whose start values are not in this folder; the program prints the saved texts and is not one
of those searches. Nearly all of a cell are the long numbers of its certificate: `cenSt`, the zero as polynomials in the three parameters, and `ySt`, an
approximate inverse of the derivative as polynomials, both fitted by least squares to values at points of the box. `program/cells.cpp` computes the same zero
and the same fits anew out of the box, with more digits than a double number has, and `data/<package>/cells-<n>.zst` keeps only the differences to the saved
numbers: the rounding of the search. All other characters of a text stand in `data/<package>/texts.zst`. All steps are plain operations on double numbers in a
fixed order, with no function of a library, so every processor and every compiler gives the same bytes.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `program/cells.cpp` | the long numbers of a cell, packed and opened again (`enc`, `dec`) |
| `program/print_texts.py` | puts a text together and holds it against its SHA-256 |
| `program/make_data.py`, `program/systems.py` | how `data/` was made out of the finished texts, and `data/systems.txt` out of the files of the charts |
| `data/systems.txt` | the ten equations of every chart as a list of instructions, one line a chart (the same file in this folder and in `one-zero-near-ends-of-the-masses-by-cells-and-trees`) |
| `data/<package>/cells-<n>.zst`, `texts.zst`, `index.tsv.zst` | the differences (written with the digits 0 to f), the rest of the texts, and for every module its places in both and its SHA-256 |

Needed: `python3` (3.8 or newer, nothing beside its own library), `zstd`, and a C++ compiler (C++17; `CXX=clang++` names another one than `g++`).
The program is compiled once into `OUT/.program`.

## Tested

Every one of the 21,057 texts was put together again out of these tables and held against its SHA-256: 21,057 right, and the sums are those of the list of the
Lean sources. The tables were made with a program built for AVX-512, the test was run with one built for AVX2.

## Size and time

28.6 GB of texts become 1.9 GB: the long numbers of 206,112 cells take some 9 KB a cell. The other characters of all texts take 28 MB.
One text takes less than a second; all 21,057 took 65 seconds on 56 processors. Compiling the program takes some ten seconds, once.

## Compiling the texts

Lean 4.35.0. A file reads no data file and starts no program. The heads `/-! .. -/` name the program that wrote a file; they are stored
in the compiled file.
