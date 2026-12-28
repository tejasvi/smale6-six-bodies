# Cells in corner and band charts

14,009 Lean files of two packages. 11,333 of them hold certified cells or tests on such cells, the others the trees, joints and short tests of the same packages.

| package | files | with cells | what the cells are |
|---|---|---|---|
| `LBMC1HS` | 10,057 | 9,261 | 9 equations in corner charts, wide boxes, with tests of signs |
| `T9PH1`, second name with H | 3,952 | 2,072 | 10 equations in charts next to a surface of the masses |

`MAP.tsv` has one line for each kind, 10,910 files together. The other 3,099 are the files `L` of `LBMC1HS`: the folder writes them too, because their centres are needed for the files `K` and `V`, but they are counted in the folder `certified-cells-of-further-families`, which writes the same texts.

A cell is a box of three real parameters together with

* the *centre* (`cenSt`, `cen0` ..): polynomials of degree 6 or 8 in the parameters for a solution of the equations in as many complex unknowns,
* `ySt`, `y0` ..: polynomials of degree 3 for an approximate inverse of the derivative,
* `radN`, `rinN`, `rad0`, `rin0` ..: radii,

all as whole numbers in units of 2^-64. The kernel computes an interval Newton test on them. What the theorems of each kind state stands in `MAP.tsv`.

## How it is called

    bash make.sh LBMC1HS.C11N.V140 OUT     one file, some ten seconds, most of them for the compiler
    bash make.sh all OUT 64                all of them, with 64 processes: less than a minute, 8.9 GB
    bash make.sh @LIST OUT 64              every module of a list, one name a line

With `-` for `OUT` nothing is written, and module and SHA-256 of each text are printed. It needs `python3` (3.8 or later, its own library only), `zstd`, and a C++ compiler (`CXX`, `c++`, `g++` or `clang++`). Nothing is read from outside this folder.

## What is computed, and what is kept

The long numbers of a cell are a least-squares fit at Chebyshev nodes. The first programs computed it in double precision with a numerical library, whose last digits hang on the processor, and these last digits are part of the texts. `program/cells.cpp` computes the same fits again, from the box that stands in the text and from the equations in `data/systems.txt.zst`: it finds the solution at the centre and at the nodes by Newton's method to some thirty digits, inverts the derivative, and fits the polynomials. It uses additions, multiplications and divisions in a fixed order and no library function, so every processor gives the same digits. What the tables keep are the differences to the saved numbers: rounding noise of the first program.

The files `K` and `V` of `LBMC1HS` have no cells of their own. They write the centre of the file `L` with the same number once more, with the imaginary parts turned, and one to seven further polynomials. The centre is taken from the file `L`; the further polynomials stand in the table with all their digits.

    data/cells-01.zst               0.56 GB in 394 frames (each one zstd frame): the texts without their long numbers, and the differences
    data/frames.tsv, names.tsv.zst  where each text stands, and its SHA-256
    data/systems.txt.zst            15 systems of equations as straight-line programs, taken from the Lean files of the charts

`program/write_cells.py` explains the form of these files, and holds every text against its SHA-256 before it writes it. `cells.cpp` can also go the other way (`enc`), by which the tables were made. The searches that found the boxes and the solutions are not part of this folder: Lean checks every cell, wherever it comes from.

The folder `cells-written-from-box-and-system` does the same for 38 other packages. Its program is an older edition of the one here; neither needs the other.

## What was compared

All 14,009 files were written by this folder, called as above with 64 processes, on a plain Debian 13 (g++ 14.2.0, Python 3.13.5, zstd 1.5.7, no network; an AMD processor of the Zen 4 generation), in 35 seconds, and the SHA-256 was taken from the written files: 14,009 of 14,009 are the texts of the proof.

When the tables were made, every one was opened again by a second build of `cells.cpp`, for plain x86-64 without fused multiply-add, and gave the same bytes as the build for AVX-512. Four changed signs were planted in the tables, one at a time, and the program was called for the one file: each time it named the text and stopped, and wrote nothing for it; the text beside it came out right. A call for several files names a faulty text too and writes the others, but it may not end by itself then: stop it by hand.

## The texts

All files are the texts that the proof was compiled from, byte for byte. Their heads name the programs that wrote them first.

Lean reads no other file and starts no program while it compiles these files. Lean 4.35.0; whether every file was compiled with `-DElab.async=false` is not known for each: the question mark in `MAP.tsv`.
