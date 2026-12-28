# Cells written from box and system

37,555 Lean files, 38 packages; `MAP.tsv` has one line for each kind. Most of them (28,689) hold certified cells, the others the trees, joints and lists of the same packages. A cell is a box of three real parameters together with

* `cenSt`: polynomials of degree 6 or 8 in the parameters for a solution of a system of 6 to 24 equations in as many complex unknowns (the *centre*),
* `ySt`: polynomials of degree 3 or 5 for an approximate inverse of the derivative,
* `radN`, `rinN`: radii,

all as whole numbers in units of 2^-64. The kernel computes an interval Newton test on them (`rowRinF`, `rowChk`, `rowRinTestG`, `certOKF`). What the theorems of each package state stands in `MAP.tsv`.

## How it is called

    bash make.sh K2LW.C31BM_0 OUT          one file, some five seconds, most of them for the compiler
    bash make.sh all OUT 64                all of them, with 64 processes: a minute or two, 42 GB
    bash make.sh @LIST OUT 64              every module of a list, one name a line

With `-` for `OUT` nothing is written, and module and SHA-256 of each text are printed. It needs `python3` (3.8 or later, its own library only), `zstd`, and a C++ compiler (`CXX`, `c++`, `g++` or `clang++`). Nothing is read from outside this folder.

## What is computed, and what is kept

The long numbers of a cell are a least-squares fit at Chebyshev nodes. The first programs computed it in double precision with a numerical library, whose last digits hang on the processor, and these last digits are part of the texts. `program/cells.cpp` computes the same fits again, from the box that stands in the text and from the system of equations in `data/systems.txt.zst`: it finds the solution at the centre and at the nodes by Newton's method to some thirty digits, inverts the derivative, and fits the polynomials. It uses additions, multiplications and divisions in a fixed order and no library function, so every processor gives the same digits. What the tables keep are the differences to the saved numbers, mostly 10 to 16 binary digits a number: rounding noise of the first program. Where a text holds the inverse in short fields (`unpY`), it is rounded so far that hardly any difference is left.

    data/cells-01.zst .. cells-03.zst   3.4 GB in 2,369 frames (each one zstd frame): the texts without their long numbers, and the differences
    data/frames.tsv, names.tsv.zst      where each text stands, and its SHA-256
    data/systems.txt.zst                879 systems of equations as straight-line programs, taken from the Lean files of the charts (some are not used)

`program/write_cells.py` explains the form of these files, and holds every text against its SHA-256 before it writes it. `cells.cpp` can also go the other way (`enc`), by which the tables were made. The searches that found the boxes and the solutions are not part of this folder: Lean checks every cell, wherever it comes from.

## What was compared

All 37,555 files were written by this folder, called as above, on a plain Debian 13 (g++ 14.2.0, Python 3.13.5, zstd 1.5.7, no network; an AMD processor of the Zen 4 generation), and the SHA-256 was taken from the written files: 37,555 of 37,555 are as they should be. On a machine with nothing else to do, 64 processes need little more than a minute. When the tables were made, every one was opened again by a second build of `cells.cpp`, for plain x86-64 without fused multiply-add, and gave the same bytes as the build for AVX-512. One changed sign in a table is noticed: in a call for one file the program names the text and stops, and writes nothing for it. A call for several files names a faulty text too and writes the others, but it may not end by itself then: stop it by hand.

## The texts

In 945 files a comment was changed: words that meant something only to their makers are gone from the head, the code is the same. For these `names.tsv.zst` gives the SHA-256 of the text that the proof was compiled from as well as the one of the text as it is written here. All other files are the texts of the proof, byte for byte. The heads name the programs that wrote the texts first.

Lean reads no other file and starts no program while it compiles these files. Lean 4.35.0, `-DElab.async=false`.
