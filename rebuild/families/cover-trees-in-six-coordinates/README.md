# Cover trees in six coordinates

159,093 modules of input 1: the 158,336 certificates of 44 covers and the 757 files that join them; 1.03 GB of Lean text out of .65 MB of trees. The first programs took one large tree of cuts for each cover, cut it into certificates by a fixed rule, and wrote the files that join them by a second rule. The program here does the same.

    bash make.sh TFC_f2_c00003 OUT       one file
    bash make.sh TKC_f1qh0286 OUT        all certificates of one tree
    bash make.sh NSVTopTFC_f2 OUT        all joins of one cover
    bash make.sh @LIST OUT 16            the modules, trees and covers named in the file LIST, one a line, with 16 processes
    bash make.sh all OUT 60              all files, with 60 processes
    bash make.sh sums OUT 60             no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. A single file takes at most about a second and .1 GB of memory. Everything is done with whole numbers, so every machine gives the same bytes. Every text is compared with its SHA-256 (`data/sums.tsv.xz`) before it is written; the end code is 3 when one differs.

## What the files say

They treat solutions off the slice, in the variables of the D form, near u = infinity, around two places where 1/P = 1 and 1/P = -1. There the charts are polar: two numbers t and s tell where one is along the place, a third one how far away from it, and (u3, Re w, Im w) in which direction; the direction runs over the surface of a cube, so that u3 or Re w or Im w is 1 or -1. At the first place 1/P = 1 + rho^2 w, with the distance rho; at the second one t = a v and 1/P = -1 + v^6 w, with the coordinates a and v. There is one cover for each side of the cube. The equations give the cube of Q/P; each cover treats one of the three roots, or, where the table says so, the two others.

| covers | certificates | first box |
|---|---|---|
| `TFC_f2` .. `f5` | 11,127 | first place, sides Re w = 1, Re w = -1, Im w = 1, Im w = -1; t up to 1/4, rho up to 13/20, s from 1/2 to 1 |
| `TFG_f2` .. `f5` | 22,718 | the same for the two other roots |
| `TKC_f0`, `f1` | 66,670 | first place, sides u3 = 1 and u3 = -1 |
| `TKG_f0`, `f1` | 1,375 | the same for the two other roots |
| `TCAr0`, `r1` | 10,261 | first place, sides u3 = 1 and -1, close to t = 0 and one point w0 of the side: t = lambda^5, w = w0 + lambda^8 eta |
| `TCBpr0` .. `r3`, `TCBmr0` .. `r3` | 3,435 | the same with t = mu^5 tau, w = w0 + mu^8 omega and omega on the four sides of a square; `p`: u3 = 1, `m`: u3 = -1 |
| `TMOFCr2` .. `r5` | 3,465 | second place, sides Re w and Im w = 1 and -1 |
| `TMOFGr2h` .. `r5h` | 20,695 | the same for the two other roots |
| `TMOKCr0v3`, `r1v3` | 13,022 | second place, sides u3 = 1 and -1 |
| `TMOKGr0`, `r1` | 3,987 | the same for the two other roots |
| `TMLACr0`, `r1`; `TMLBpCr0` .. `r3`, `TMLBmCr0` .. `r3` | 1,277; 304 | second place, close to t = 0 and one point of the side, as above |

* **Certificates** (`<cover>_c<n>`, `<cover>p8_c<n>`): `chunk : treeCheck 0 box 255 tree = (true, [..])`, computed by Lean's kernel. The tree halves the box again and again; at every end the box is closed by the tests of all eight labels, or by a region test, and the smaller boxes in the list are left over. The boxes are given by whole numbers, in units of 2^-40.
* **Joins** (`NSVTop<cover>_g<n>`): `k_c<n>` says that the box of certificate n holds no solution: the lemma `treeChunk` of the library takes the certificate and the theorems for the boxes that it leaves over. `root`, in group 0, says it for the first box of the cover, for instance `KillOKTpCl .. Reg box`: a point whose coordinates lie in the box, and that is no point of the region `Reg`, which other files treat, does not exist on this branch of Q/P.

## The rules

One certificate may not hold more than 40, 24 or 12 ends, by the cover. From the bottom of the tree up, wherever the two halves of a box together have more, the larger one becomes a certificate of its own. So neither the boxes of the certificates nor their numbers are stored: they follow from the first box and the tree. A certificate is written as one theorem, or, for the dearer ones (`p8`, `TKC`), as parts of at most 8 ends and one term that joins them. In the two covers `TKC_f0` and `TKC_f1` 736 places each of the top tree (`qt`) are holes: there a tree of its own begins (`qh<number>`).

The joins hold at most 300 certificates a file; which ones follows from the same trees.

* `program/pieces.py`: the first rule and the texts of the certificates;
* `program/joins.py`: the second rule, the sentence of each kind of cover, the texts of the joins;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/trees.xz`: the trees, one stream each; `data/covers.json`: for each cover its first box, the largest number of ends and the module of its tests;
* `data/trees.tsv.xz`: the places in the tables; `data/sums.tsv.xz`: module and SHA-256 of its text.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Same bytes, neutral head

Every one of the 159,093 files was written by this folder and has the listed SHA-256. The texts have a neutral head: the first line, a plain comment, named a folder of the first maker, and that was taken out for this release. So the sums are not those of the list of the Lean sources; for every file it was tested that with the old first line put back it has the SHA-256 of that list. Lean does not store this comment, but it stores line numbers: in all 159,093 files the code begins on the same line as in the text that was compiled, and the whole text has as many lines (counted with the old first line put back).

All files together, written in 1,602 calls of `make.sh`, one for each tree and one for the joins of each cover or large hole, took .6 processor hours (45 seconds with 56 processes). 231 files, by lot, of every cover, both forms and every kind of join, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4, and with Python 3.14.4 on AMD Zen 5. With one changed number in the first box of `TKG_f0` the program names the 607 files that come out otherwise, does not write them, and ends with code 3.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program. The certificates take the kernel one and a half minutes each on the average.
