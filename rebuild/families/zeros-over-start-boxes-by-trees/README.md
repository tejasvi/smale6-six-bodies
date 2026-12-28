# Zeros of the equations over start boxes, joined by trees

A program with its tables. It writes the 31,199 Lean files of the family `TBQ4E` byte for byte; `MAP.tsv` has one line for each kind,
and every name fits exactly one line. The files stand below the theorem `D3ASM1.LastThmR23` (input 33).

## What the files say

The equations depend on three real parameters (the mass ratios in the coordinates of the chart `Q4`). One zero of a system of ten
complex equations is followed over a start box of the parameters; the box is cut into small boxes, each with a certified tube, and a tree
says how the tubes are joined.

| names | number | content |
|---|---|---|
| `TBQ4E.<name>c<n>` | 24,395 | cells: for each small box the certificate `D` (integers), a check by the kernel (`chk`, or `chkF` in a short form), `ok` and `o`: the tube over the box holds a zero, and `k`: every zero in the tube satisfies the three inequalities `TriHoldQ` |
| `TBQ4E.<name>s<n>` | 4,889 | parts of the tree: at every wall the tubes of the two neighbours are joined, by an inclusion or by a small cell between them (`chk_ok`, `ok_all`, `k_all`) |
| `TBQ4E.<name>T` | 1,815 | the whole tree of a start box: `piece` (exactly one zero in the tubes over every mass of the box) and `kill` (every zero in them satisfies the inequalities) |
| `U<letter><n>..`, `C2W<n>C` | 89 | the pieces of many start boxes put together: the boxes, their common walls, their cover of the region, the union |
| `RB<n>`, `RH<n>`, `BC<n>` | 7 | unions of a few pieces |
| `WC<n>`, `WMZ<n>`, `A6Z<n>` | 4 | points at which two pieces hold the same zero |

`<name>` stands for one zero and one start box; the first letters tell the zero. `TriHoldQ` says that three real parts, those of one complex
number turned by 0, 120 and 240 degrees, are at most a bound that depends on the masses.

## What the program does, and what it is not

The certificates come out of a search in floating point whose start values are not in this folder; the program prints the saved texts and is not
that search. Nearly all of a cell file are the long numbers of its certificates: `cenSt`, the zero as polynomials of degree 6 in the three
parameters, and `ySt`, an approximate inverse of the derivative as polynomials of degree 3, both fitted by least squares to values at 9 x 9 x 9
points of the box. `program/cells.cpp` computes the same zero and the same fits anew out of the box, with more digits than a double number has,
and `data/cells-000.zst` to `cells-042.zst` keep only the differences to the saved numbers, some 12 bits each: the rounding of the search. All other characters
of a text stand in `data/texts.zst`. All steps are plain operations on double numbers in a fixed order, with no function of a library, so
every processor and every compiler gives the same bytes.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `program/cells.cpp` | the long numbers of a cell, packed and opened again (`enc`, `dec`) |
| `program/print_texts.py` | puts a text together and holds it against its SHA-256 |
| `program/make_data.py` | how `data/` was made out of the finished texts |
| `data/systems.txt` | the ten equations as a list of instructions, as in the library file `HPQ4.ChQ4Body` (its name here, `C147TB`, is the namespace that the texts open) |
| `data/cells-<n>.zst`, `data/texts.zst`, `data/index.tsv.zst` | the differences (written with the digits 0 to f), the rest of the texts, and for every module its places in both and its SHA-256 |

Needed: `python3` (3.8 or newer, nothing beside its own library), `zstd`, and a C++ compiler (C++17; `CXX=clang++` names another one than `g++`).
The program is compiled once into `OUT/.program`.

## Tested

Every one of the 31,199 texts was put together again out of these tables and held against its SHA-256: 31,199 right. The tables were made with a program
built for AVX-512 on an AMD processor, the test was run with one built for AVX2. 31,198 of the sums are those of the list of the Lean sources. One text,
`TBQ4E.UK83M`, has a changed head: a clock time was taken out of its first comment, which Lean stores, so its compiled file has another sum than ours;
statements and proofs are the same.

## Size and time

23.3 GB of texts become 1.46 GB: 24,396 texts hold the long numbers of 141,641 cells, some 10 KB a cell; the other characters of all texts take 41 MB.
One text takes less than a second; all texts took some six minutes on 8 processors. Compiling the program takes some ten seconds, once.

## Compiling the texts

Lean 4.35.0. A file reads no data file and starts no program. The heads `/-! .. -/` name the program that wrote a file; they are stored
in the compiled file.
