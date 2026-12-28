# One zero of the equations near the ends of the masses, by cells and trees

A program with its tables. It writes 14,711 Lean files of the packages `HBE.Hx`, `HBQ4E` and `Q31TE` byte for byte; `MAP.tsv` has one line for each kind,
and every name fits exactly one line. They stand below the theorem `D3ASM1.LastThmR23` (input 33).

## What the files say

A system of ten complex equations in ten unknowns depends on three real parameters, the masses `m1`, `m2`, `m3` (the first body has the mass 1). The packages follow
single zeros of the system in charts that reach to an end of the range of the masses, where a ratio of two of them goes to 0. In such a chart the masses
of a start box are cut into small boxes, each with a certified tube (a cell), and a tree says how the tubes are joined.

| names | number | content |
|---|---|---|
| `HBE.Hx.C.<name>`, `HBQ4E.<name>c<n>`, `Q31TE.<name>c<n>` | 9,866 | cells: for each small box the certificate `D` (integers), its test by the kernel (`chk`, or `chkF` in a short form), and that the box around the centre holds exactly one zero for every value of the parameters (`ok`); in `HBQ4E` and `Q31TE` also a condition at it (`k`) |
| `HBE.Hx.K.<name>` | 2,159 | `TriHoldQ` at every zero in the tubes of the cells of `HBE.Hx.C` (`tri_<i>`) |
| `HBE.Hx.T.<name>__<part>`, `HBQ4E.<name>s<n>`, `Q31TE.<name>s<n>` | 2,578 | parts of a tree: its cuts and neighbours fit, every cell in it is proved, the condition holds at every zero |
| `HBE.Hx.T.<name>_`, `HBQ4E.<name>T`, `Q31TE.<name>T` | 93 | whole trees: exactly one zero over every mass of the start box (`piece`), and the condition at it (`kill`, `kills`) |
| `HBE.Hx.G.<name>` | 12 | the trees of one zero near one end of the masses joined to one piece |
| `HBE.Hx.ChHgBody`, `ChHuBody`, `ChHxBody` | 3 | the ten equations of a chart as a list of instructions |

`<name>` stands for one zero and one start box. The trees over the cells `Q31TE.K<name>` stand in other packages. `TriHoldQ` says that three real parts, those of
one complex number turned by 0, 120 and 240 degrees, are at most a bound that depends on the masses. The cells `Q31TE.K<name>` have the condition `KQ2`: either `T1P`
(for all bodies' places that belong to the zero, all signs `a`, `b`, every choice of the four square roots `y` and every real number `t > 0`, the weighted sum of the `y`
with the signs `a` plus `i t` times the one with the signs `b` is not 0), or an inequality for the same complex number in all three rotations.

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
| `data/systems.txt` | the ten equations of every chart as a list of instructions, one line a chart (the same file in this folder and in `one-zero-over-a-band-of-masses-by-cells-and-trees`) |
| `data/<package>/cells-<n>.zst`, `texts.zst`, `index.tsv.zst` | the differences (written with the digits 0 to f), the rest of the texts, and for every module its places in both and its SHA-256 |

Needed: `python3` (3.8 or newer, nothing beside its own library), `zstd`, and a C++ compiler (C++17; `CXX=clang++` names another one than `g++`).
The program is compiled once into `OUT/.program`.

## Tested

Every one of the 14,711 texts was put together again out of these tables and held against its SHA-256: 14,711 right, and the sums are those of the list of the
Lean sources. The tables were made with a program built for AVX-512, the test was run with one built for AVX2.

## Size and time

11.5 GB of texts become .67 GB: the long numbers of 70,776 cells take some 9 KB a cell. The other characters of all texts take 14 MB.
One text takes less than a second; all 14,711 took 30 seconds on 56 processors. Compiling the program takes some ten seconds, once.

## Compiling the texts

Lean 4.35.0. A file reads no data file and starts no program. The heads `/-! .. -/` name the program that wrote a file; they are stored
in the compiled file.
