# Pairs of solutions that come close: certificates over whole cells

16,410 files of the proof were put together from compiled files, their parts (folder `assembled-files`). This folder writes 45,493 of the 5,089,217 parts. None of these names is in the list of the 152,435,735 files of the proof, because the kernel read them inside of the assembled files. Whoever wants to make an assembled file again needs them.

They are certificates of the kind that the folder `pairs-that-come-close` explains: over a box of three parameters a system for a close pair of solutions has exactly one solution within stated radii, and both members of the pair lie in stated rectangles. There the pairs are followed over regions of a cell, here over whole cells.

| modules | number | content |
|---|---|---|
| `GP3F.KG3`, `GP3F.KG4` with `_g0_` | 34,551 | 12 certificates of a group of pairs over a whole cell |
| `GP3F.KG2` | 4,818 | the same for groups of the simplest branch, the first form |
| `GP3F.KR2`, `KS2`, `KC2` | 5,571 | one pair over a whole cell, three first forms of the member data |
| `GP3F.QG5` | 461 | 31 groups joined, four of them in parts `A`, `F<k>`, `D`, `L<k>` |
| `GP3F.KG4`, `GP3F.QRP` with a region | 92 | 46 pairs on regions of one cell |

The files that join the older forms stand as texts in the folder `joins-of-older-pairs-as-texts`.

## The program

It is the program of the folder `pairs-that-come-close` with four more forms of texts; its readme says how a certificate is computed from its box, a start value and a list of corrections in the last digit. New here: `KG2`, `KR2`, `KS2`, `KC2` in `program/texts.py`, the norms of the older direct form in `program/direct.py`, and entries of a table without a joining file in `program/tables.py`.

## Use

    bash make.sh GP3F.KR2.GZ.c130_0_328_331_9dd80504.M0 OUT     one file, a few seconds
    bash make.sh --blocks                 the names of the tables in data/
    bash make.sh --all c1022_k1_2 OUT 16  all files of one table with 16 processes
    bash make.sh --sums c1022_k1_2 16     module and SHA-256 of its text for all files of a table, writes nothing

It needs Python 3.9 or later without further packages, the program `zstd`, and a C++ compiler (`g++`, or the one named in `CXX`); `program/series.cpp` is compiled once into the folder for temporary files. If the package python-flint is there, its long whole numbers are used: the same results, two to three times faster. All files together are some 53 GB and take about 16 processor hours with python-flint. Nothing outside this folder is read.

## Where the data come from

The tables in `data/`, one for each cell, class and block (`single-pairs`: all pairs over whole cells), were read back out of the finished Lean texts. They keep what the search decided: the boxes, the degrees, from which solution to start, which of two denominators, and the last digits that rounding left open. In most tables a certificate takes about 40 bytes, in the worst 2,400.

## Same bytes

`sums-of-texts.tsv.zst` names every file with the SHA-256 sum of its text as this folder writes it. For 39,876 files this is the text that was compiled. The 5,571 files `GP3F.KR2`, `KS2`, `KC2` and the 46 files `GP3F.QRP` have a *neutral head* (third column of the table): one line of the comment at their beginning stands in the place of another, nothing else is changed. Lean keeps this comment inside the compiled file, so the compiled file of such a text has another sum than the one in `assembled-files`; its definitions and theorems are the same. `data/new_sums.tsv` has the sum of the text that was compiled beside the new one.

How this was tested: this folder has written all 45,493 files, and every one has the sum in that table. Somebody who had only this folder and its page wrote 320 files of all kinds on a bare Debian 13: every sum right. When the tables were made, every number of all 528,483 certificates was compared with the texts; written with their old heads, the files with a neutral head have the sums of the compiled texts, 5,617 of 5,617. If one correction, one stored choice or one edge of a box is changed by one unit, exactly the files that hold it get another sum.

The heads of the other files name, by a short name, the program that wrote them first (`program/heads.json`). These names have no other meaning. They stay because Lean keeps such a head inside the compiled file. The SHA-256 of the compiled files stands in the folder `assembled-files`, `data/sums_and_imports_of_parts.tsv.zst`.

## Compiling

    lean --threads=1 -DElab.async=false -o GP3F/X.olean GP3F/X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
