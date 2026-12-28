# Certificates of one chart, for 24 labels

40,332 modules of input 1, `X29R<r>N<n>_m<k>`: 4.4 GB of Lean text out of 43 MB of trees. Each holds some hundreds of small boxes, 22.3 million in all, and one computation of Lean's kernel for each of them.

    bash make.sh X29R154N016_m004 OUT      one file
    bash make.sh X29R154N016 OUT           all files of one group
    bash make.sh @LIST OUT 16              the modules and groups named in the file LIST, one a line, with 16 processes
    bash make.sh all OUT 60                all files, with 60 processes
    bash make.sh sums OUT 60               no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. Everything is done with whole numbers, so every machine gives the same bytes. Every text is compared with its SHA-256 (`data/sums.tsv.xz`) before it is written; the end code is 3 when one differs.

## What the files say

A box in five real coordinates, given by whole numbers at a fixed scale, is cut into halves until a test closes every part. The test (`tcNQ`, in `TMQNX01Defs_v1`) is for one chart and for 24 labels, a cube root and three signs. A file holds

* `R`, a box, and `T0`, the tree that cuts it into small boxes; `EL`, these small boxes, computed from `R` and `T0`;
* `TR`, for each small box one number: a packed tree with hints that tells the test how to cut further and which way closes the box;
* `BN`, all small boxes once more as one number, so that each one can be taken out quickly; `kcheck bx` shows that it holds the boxes of `EL`;
* `kcheck ch<j> : okAt <j>`: the kernel computes that the test closes small box j, with nothing left over.

The files `X29R<r>N<n>G` (folder `joins-of-cells-from-their-trees`) and `X29R<r>Glue` join them: no solution off the slice, in the variables of the D form, has its coordinates in the large box, apart from the regions that other files treat.

## What is stored

A tree is one digit a node: 0 to 4 cut the interval with this number, 8 the box stands. For most groups a larger box `U` and a small tree `T` are stored, and the box `R` of file k is the box number k that `T` leaves; 811 groups have one box for each file. From `R` and `T0` follow the small boxes and the long number `BN`, two thirds of the text. `TR` stands as it is, one number for each small box. One number that is only named in the comment at the head of a file is stored too.

* `program/certificates.py`: the boxes and the texts; `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/groups.tsv.xz`: for each of the 5,500 groups its box and its places in the tables; `data/trees.xz`: the trees, one stream a group;
* `data/sums.tsv.xz`: module and SHA-256 of its text.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Same bytes, neutral head

Every one of the 40,332 files was written by this folder and has the listed SHA-256. The texts have a neutral head: the first line, a plain comment, named the folder of the first maker, and that was taken out for this release. So the sums are not those of the list of the Lean sources; for every file it was tested that with the old first line put back it has the SHA-256 of that list. Lean does not store this comment, but it stores line numbers: in all 40,332 files the code begins on the same line as in the text that was compiled, and the whole text has as many lines (counted with the old first line put back).

All files together, written in 5,500 calls of `make.sh`, one for each group, took .4 processor hours (28 seconds with 48 processes). 160 files, by lot, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4. With one changed end of the box `U` of one group the program names the 10 files that come out otherwise, does not write them, and ends with code 3.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program.
