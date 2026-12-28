# Tests beside cells in corner charts

18,525 Lean files of the packages `LBMIXW` (13,098) and `E1H3W` (5,427); `MAP.tsv` has one line for each kind. The other 7,875 files of the two packages are the files `C` with the certified cells; the folder `certified-cells-of-twenty-three-families` writes those.

A cell is a box of three real parameters together with a *centre*: polynomials of degree 6 or 8 in the parameters for a solution of nine equations in nine complex unknowns, as whole numbers in units of 2^-64, with an approximate inverse and radii. The files `P`, `M`, `H` and `V` of this folder test signs on these cells. Each of them imports one file `C` and writes the centres of its cells once more, with the imaginary parts turned, and beside them one to some fifteen further polynomials.

## How it is called

    bash make.sh LBMIXW.RX1094.V0 OUT      one file, some ten seconds, most of them for the compiler
    bash make.sh all OUT 64                all of them, with 64 processes: half a minute, 5.7 GB
    bash make.sh @LIST OUT 64              every module of a list, one name a line

With `-` for `OUT` nothing is written, and module and SHA-256 of each text are printed. It needs `python3` (3.8 or later, its own library only), `zstd`, and a C++ compiler (`CXX`, `c++`, `g++` or `clang++`). Nothing is read from outside this folder.

## What is computed, and what is kept

The centres are least-squares fits at Chebyshev nodes. The first programs computed them in double precision with a numerical library, whose last digits hang on the processor, and these last digits are part of the texts. `program/cells.cpp` computes the same fits again, from the box and from the equations in `data/systems.txt.zst`: it finds the solution at the centre and at the nodes by Newton's method to some thirty digits, and fits the polynomials. It uses additions, multiplications and divisions in a fixed order and no library function, so every processor gives the same digits. What the tables keep are the differences to the saved numbers: rounding noise of the first program. The further polynomials stand in the table with all their digits.

    data/cells-01.zst               0.47 GB in 318 frames (each one zstd frame): the texts without their long numbers, the further polynomials, and boxes and differences for the centres of the files C
    data/frames.tsv, names.tsv.zst  where each text stands, and its SHA-256
    data/systems.txt.zst            5 systems of equations as straight-line programs, taken from the Lean files of the charts

`program/write_cells.py` explains the form of these files, and holds every text against its SHA-256 before it writes it. `cells.cpp` can also go the other way (`enc`), by which the tables were made. It is the same program as in the folder `cells-in-corner-and-band-charts`; neither folder needs the other.

## What was compared

All 18,525 files were written by this folder, called as above with 64 processes, on a plain Debian 13 (g++ 14.2.0, Python 3.13.5, zstd 1.5.7, no network; an AMD processor of the Zen 4 generation), in 26 seconds, and the SHA-256 was taken from the written files: 18,525 of 18,525 are the texts of the proof.

When the tables were made, every one was opened again by a second build of `cells.cpp`, for plain x86-64 without fused multiply-add, and gave the same bytes as the build for AVX-512. Four changed signs were planted in the tables, one at a time, one of them in a centre that is only read, and the program was called for the one file: each time it named the text and stopped, and wrote nothing for it. A call for several files names a faulty text too and writes the others, but it may not end by itself then: stop it by hand.

## The texts

All files are the texts that the proof was compiled from, byte for byte. Their heads name the programs that wrote them first.

Lean reads no other file and starts no program while it compiles these files. Lean 4.35.0; whether every file was compiled with `-DElab.async=false` is not known for each: the question mark in `MAP.tsv`.
