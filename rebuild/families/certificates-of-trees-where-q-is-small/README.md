# Certificates of trees of boxes around the disc of small Q, input 1

A program, grade A: it writes the texts byte for byte, with a neutral head. 1,242,866 files, 20.8 GB of text, out of 331 MB of tables: `SQ0HK_..`, `SQ2HK_..`, `SQ3HK_..`, `SQ0LK_..`, `SQ3LK_..` (406,894) and `SQR1.._r..`, `SQhU1.._r..` (835,972).

    bash make.sh SQ0HK_1008_m000 OUT              one file
    bash make.sh SQ0HK_1008 OUT                   all files of one box; SQhU1bH: all files of one part
    bash make.sh all OUT 64                       all files, with 64 processes
    bash make_many.sh NAMES OUT 64                the files that the file NAMES names (one name a line), with 64 processes
    bash make.sh sums OUT 64                      no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) with its standard library and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

A file has a box, given by ten whole numbers in units of 2^-40: intervals for five real parameters, s and the real and imaginary parts of two complex numbers. It cuts the box into smaller ones, and Lean's kernel computes that the whole tree of cuts is accepted: at a cut one of the intervals is halved; at a test, a computation with Taylor polynomials in whole numbers has to show that the equations have no solution on the box; an end is allowed where nothing is open any more, or where the box lies in one of a few regions that other theorems treat.

The modules that join these files (texts, in another folder) draw the conclusion `KillOKSQh rho mlo mhi Reg B`, or `KillOKSQh1`: no point of the equations (`NSDFormPoint`) outside the regions `Reg`, in the region `NSRegQ rho mlo mhi` where Q/P is small, has its coordinates in the box; mu2 lies from `mlo` to `mhi`, and s = mu2^(-1/6).

| files | number | coordinates | masses | form |
|---|---|---|---|---|
| `SQ0HK`, `SQ2HK`, `SQ3HK` | 389,372 | s, u, Q/P | mu2 from 8 to 64 | ranges |
| `SQ0LK`, `SQ3LK` | 17,522 | s, u, Q/P | mu2 from 1 to 8 | ranges |
| `SQR1Hi`, `SQR1R8Hi`, `SQR1SLHi`, `SQR1SL3Hi`, `SQR1V3Hi`, `SQhU1..H` | 735,091 | s, 1/u, Q/P | mu2 from 8 to 64 | slabs |
| `SQR1Lo`, `SQR1SLLo`, `SQR1SL3Lo`, `SQR1V3Lo` | 100,881 | s, 1/u, Q/P | mu2 from 1 to 8 | slabs |

In the names with `_r` the letters after it say how the box was cut out of the first one: the number of the interval, and l for its lower or u for its upper half.

Two forms:

* ranges: `R` is the box, `T0` the tree of its cuts, `TR` has for each box that is left at its ends a small tree of cases with at most one test, and `okRange s c = true` covers c of them at a time;
* slabs: the tree is cut into chunks, each a small tree with its own box, and a chunk may use what the chunks that hang on it say. Six numbers hold everything: `tslab` the trees, `oslab` where each begins, `bslab` the boxes, `aslab` the open labels, `kslab` and `koslab` which chunks hang on which. `okRangeG okAt a n` covers n chunks from number a on.

## How the program works

* `data/trees.tsv.xz`: one line a file: name, number of its form, two numbers (ranges: how many tests at most are left at an end of `T0`, 0 = the places are marked by points in the string, and how many boxes one step of the kernel takes; slabs: how many ends a chunk has at most, and how many chunks one step takes), the box, and the whole tree as one string of digits. The digits (base 16) in the order in which the tree is walked through: 0 to 4 cut an interval, first the lower half, then the upper; 5, n and n digits: a test with this mask; 9, k, l and k + 16 l digits: a test with a long mask, which says how the computation is to be done; 6 nothing open; 7, n and n digits: a region.
* `program/trees.py` (ranges) and `program/slabs.py` (slabs) cut the tree into its parts, compute the boxes of all parts, pack everything into numbers and fill them into the form;
* `data/forms.json`: the 16 forms, the lines that are the same in many files;
* `data/index.tsv`: the tables are cut into blocks of up to 4,000 files, each a stream of its own; here stands where a block begins;
* `program/write_files.py`: the command above, `program/write_names.py`: the one for a list of names; `data/sums.tsv.xz`: module and SHA-256 of its text.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The first lines of each text, a plain comment, were written anew for this release, as many lines as there were before (three or four in the first form, two in the second). From the next line on the texts are the ones that were compiled. Tested for all 1,242,866: the text that was compiled was read, its SHA-256 held against the published list, and everything below its head compared with what the program writes; every one is the same. The compiled files do not hold the comment.

## What was compared

`bash make.sh all` of this folder wrote all files, and the SHA-256 sums of the files on the disk are the ones of `data/sums.tsv.xz`; Python 3.13.5 and 3.14.4. A changed digit in a tree is seen (end code 3). `bash make_many.sh` with the names of all files wrote the same files.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0, options `--threads=1 -DElab.async=false`.
