# Packed trees of the zoom chart

13,604 modules of input 1, `WZP<p>_<name>_m<k>`: 2.1 GB of Lean text out of 10.6 MB of trees. Each is one tree of cuts, checked in some hundreds of computations of Lean's kernel, 8.9 million in all.

    bash make.sh WZP1_3474_m004 OUT        one file
    bash make.sh WZP1_3474 OUT             all files of one group
    bash make.sh @LIST OUT 16              the modules and groups named in the file LIST, one a line, with 16 processes
    bash make.sh all OUT 60                all files, with 60 processes
    bash make.sh sums OUT 60               no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. Everything is done with whole numbers, so every machine gives the same bytes. Every text is compared with its SHA-256 (`data/sums.tsv.xz`) before it is written; the end code is 3 when one differs.

## What the files say

A box in five real coordinates of the zoom chart (`p` = 0 or 1, one of its two parts), given by whole numbers at a fixed scale, is cut into halves until every part is closed: by tests of the eight labels, or because it lies in a region that other files treat. A file holds

* `R`, the box, and `T0`, the top of the tree; `EL`, the boxes that `T0` leaves, computed from the two;
* `TR`, for each of these boxes one number: the rest of the tree there, with hints which test closes which label;
* `kcheck c<j> : ok <j>`: the kernel computes that the tree number j closes box number j, with nothing left over.

The files `WZAG..` join them: no solution off the slice, in the variables of the D form, has its coordinates in the box, apart from the regions that other files treat.

## What is stored, and what follows

A tree is stored as one row of signs, 206 million in all, with a mark where a new number of `TR` begins, and eight hints at every closed box. From this follow `T0`, `TR` and every line of the file. The last 16 digits of each number in `TR` stand there only to make it different from all others, and Lean takes them away again; they are the first 16 digits of the SHA-256 of `<module>:<number of the part>`, so they are not stored.

* `program/certificates.py`: the signs, the numbers and the texts; `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/trees.xz`: boxes, trees and hints, one stream for each of the 6,358 groups; `data/groups.tsv.xz`: their places in the tables;
* `data/sums.tsv.xz`: module and SHA-256 of its text.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Same bytes, neutral head

Every one of the 13,604 files was written by this folder and has the listed SHA-256. The texts have a neutral head: the first line, a plain comment, named the first maker and a folder, and that was taken out for this release. So the sums are not those of the list of the Lean sources; for every file it was tested that with the old first line put back it has the SHA-256 of that list. Lean does not store this comment, but it stores line numbers: in all 13,604 files the code begins on the same line as in the text that was compiled, and the whole text has as many lines (counted with the old first line put back).

All files together, written in 6,358 calls of `make.sh`, one for each group, took .35 processor hours (27 seconds with 48 processes). 160 files, by lot, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4. With one changed bit in one hint the program writes the 7 other files of the group, names the one that comes out otherwise, does not write it, and ends with code 3.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program. On the average the kernel needs some 17 minutes for one.
