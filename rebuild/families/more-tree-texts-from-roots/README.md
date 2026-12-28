# More trees of enclosures from their roots

30,758 Lean files of fourteen packages, 14.0 GB as texts. The program writes them again byte for byte out of 41 MB of tables: the texts without their long numbers, and for each tree its box, its split pattern and the solution in the middle of the box. It is the computation of the folder `tree-texts-from-roots`, where seven other packages stand; the program here knows six charts more, and its tables have one more kind of line (`ADD`, below).

## What a file says

Over a box in the masses `m2`, `m3` (`m1 = 1`; the mass `m5` follows from the solution) the solutions of a system of six polynomial equations in six complex unknowns are followed. The box is split into quarters, these again, until on every leaf one quadratic polynomial in the masses for each unknown, an approximate inverse of the Jacobian and six radii pass a Krawczyk test in integer arithmetic. Leaves that touch agree on their common edge. In most packages a second test shows one of these things (`kill code`): 1 the enclosed solution is real, and only solutions that are not real are in question here; 2 the square of its mass `m5` is not real; 3 the real part of that square is not positive; 4 a determinant (`detMs`) is not 0; 5 that determinant divided by `m5` is not 0; 6 and above, one more kind (`tm2h_killProd`). Five packages have the Krawczyk test alone; the exclusion follows in other files. The kernel repeats all of this by computing one boolean function on the numbers.

| package | files | trees | leaves | charts | kill codes |
|---|---|---|---|---|---|
| `C143CH3` | 10,138 | 9,425 | 601,670 | 0, 3 | 1, 2, 4, 5 |
| `C143ZmdR` | 3,278 | 208 | 151,612 | 111, 112, 113, 114 | Krawczyk alone |
| `C143NRE` | 3,121 | 122 | 557,987 | 2, 3 | 1, 2, 3, 5 |
| `C143CRX` | 2,447 | 1,881 | 119,454 | 7, 71 | 1, 2, 4 |
| `C143NRL` | 2,392 | 29 | 161,252 | 101, 102 | Krawczyk alone |
| `C143NRCS` | 2,217 | 249 | 479,526 | 7 | Krawczyk alone |
| `C143NRS2F` | 2,187 | 8 | 147,206 | 7 | Krawczyk alone |
| `C143NRC10AT` | 1,577 | 4,652 | 168,761 | 71 | 1, 2, 3, 4 |
| `G35T45` | 1,313 | 1 | 110,080 | 3 | 2, 3 |
| `C143NRB` | 835 of 6,986 | 10,696 | 55,972 | 0, 1, 2, 3, 5 | 1, 2, 3, 4, 5, 7 |
| `C143NRCT` | 750 | 352 | 126,472 | 7 | Krawczyk alone |
| `C143NRC10DF` | 407 | 59 | 68,564 | 71 | 1, 2, 4 |
| `C143C10R` | 92 | 950 | 42,161 | 7, 8 | 1, 2, 3, 4 |
| `C143DS1PX` | 4 | 468 | 468 | 0, 1, 2, 3 | 1, 2, 7 |

Charts 0 to 3 and 5 use the six unknowns or their quotients, 7, 8 and 71 are charts for small `m3`. `G35T45` is one tree of 110,080 leaves over one box. In 101 and 102 the second parameter of a box is the square root or the cube root of `m3`, and the unknowns are scaled by powers of `m2`. In 111 to 114 a box lies in two other parameters of the masses; these are the four charts of a wedge. The Lean modules `C143E4H` and `C143ZmdW` define them.

Of `C143NRB` only the part that has trees is here; its other files are texts in `texts-zones-seams-escapes`.

## Data

* `data/skeletons.tar.zst`: each text with the byte 1 in the place of every packed number. One text (`C143NRC10AT.K.P1`) stands there whole: it has two trees under one name.
* `data/trees.tsv.zst`: key, chart, box (middle and half width in both parameters, units of 2^-60), pattern, solution in the middle (twelve real numbers). Keys: `s|package~group|box|number` for a tree that is spread over several definitions or files (`group`: the beginning of the file names that belong together, because two groups can have trees of the same box and number); `/` and a path behind it where only a part of the tree stands in the texts; `c|module|definition|place` for a term of a list, `definition` = its number among the definitions of the file that hold trees. Pattern: `S` = split into quarters (lower left, lower right, upper left, upper right), else one letter a leaf, `a` + 3 * kill code + class of the inverse (0 constant, 1 linear, 2 quadratic; kill code 9 = no second test); a `!` before the letter: the radii of the other of the two passes (see the head of `program/leaf_emit.c`).
* `data/single.tsv.zst`: key and a line of one of these kinds. `SET leaf` and six radii in units of 2^-60 (125,659 leaves): the radii that the texts have there, where they follow neither of the two passes. `CEN leaf` and twelve numbers (24,896 leaves, nearly all in `C143NRB.BT..`): the middle of the leaf, where the first program had stopped Newton's method a little before the root. `ADD leaf place:difference ..` (24,959 leaves): what has to be added to numbers of the leaf, mostly a few units in the last digit of the inverse, for the same reason. `BEG path` and twelve numbers (85 nodes of `G35T45`): a start for Newton's method at one node, where the way down from the root would end at a neighbouring solution.
* `data/whole.tsv.zst`: key, pattern and all packed numbers of eight trees that this program does not give: two in one more chart (191 leaves of `C143CRX`) and six single leaves.

The four tables are ordinary `.zst` files made of many blocks; the `.idx` files say where a block begins, so that one text is found at once.

    bash make.sh MODULE OUT                                  one file
    bash make_many.sh NAMES OUT [N]                          all files that are named in the file NAMES (one module a line), on N processes
    python3 -I -B program/fill.py --all PREFIX OUT           all files whose module name begins with PREFIX, on one process

`make.sh` and `make_many.sh` compile `leaf_emit` once (gcc, FLINT 3, GMP); `zstd` has to be there. For more than a few files call `make_many.sh`: it computes every tree once, and up to 1,313 files hang on one tree.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0, Python 3.14. The compiler setting `-march=x86-64-v3` belongs to it: the radii are computed in double precision. Two to fifteen milliseconds a leaf. To write a file its whole tree is computed, so most files take some seconds, a file of the largest trees (54,379 leaves in `C143NRCS`, 110,080 in `G35T45`) five to twenty minutes; `make_many.sh` computes each tree once. With it all files together take some six processor hours. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What was compared

Every leaf: the 2,790,988 leaves of the 29,092 trees that are computed were held against checksums of the packed numbers in the Lean sources, and all agree; the 197 leaves of the other eight trees were read out of these sources. Every file: the program wrote all 30,758 files again; each has the SHA-256 of the list, the 50 with a neutral head the one of `data/new_sums.tsv`.

## What does not repeat to the byte

50 texts have a neutral head: a few words of a comment were taken out that mean nothing outside, the code and the number of lines are the same. `data/new_sums.tsv` has for each of them its module, the SHA-256 of the text as the program writes it, and the SHA-256 of the text that was compiled first. The other 30,708 texts are those that were compiled, to the byte.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 30,758 files 20,620 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
