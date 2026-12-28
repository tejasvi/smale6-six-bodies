# Facts on pieces of tubes near infinity, and the edges between them

This folder writes 61,633 Lean files (13.8 GB of text): all of `C143PZH` (52,812) and all of `C143ONRA` (8,821). They belong to input 20. The folder itself has 48 MB, because nearly every long number in these files stands already in a file of another folder and is taken from there.

## What the files say

A *piece* is a certified tube around one solution of a system of polynomial equations in a chart near infinity: over a small interval of one mass and a disc of one complex variable it has six polynomial centres, six radii and an approximate inverse of the matrix of derivatives, all whole numbers at 2^-60, packed into one long natural number. Lists of pieces are certified in other packages (`C143ESC`, `F1ESC`, `F1ESCST`, `EsubL1`, `C143ESCH`, `C143HRLO1`, `C143ONRCH3H1` and some more).

`C143PZH` proves four facts for every piece of such a list (`C143ESC.SlabAsm.PZfacts`). Let X0 be the coordinate that is zero at infinity. For every solution in the piece, for all masses of the given ranges:

1. a certain determinant (`detMsDivM5Expr`) is not zero;
2. a certain polynomial in the distances (`satV2 S_F6`) is at least eps |X0| in absolute value, with one eps > 0 for the piece;
3. either the polynomial `dlt` of the masses is not zero and at most G |X0|^6, or |X0| stays above a positive number;
4. the last coordinate, times |X0|^6, stays bounded.

`C143ONRA.CBSeam` looks at the common edge of two neighbouring intervals of a mass: every solution of the one list on this edge lies in a piece of the other list, if necessary after a rotation by a sixth root of unity, which is the same solution in other coordinates (`seamTreeN7R`). The rest of `C143ONRA` holds general theorems and what single regions of the two masses need.

| names | files | what |
|---|---|---|
| `C143PZH...L` | 1,425 | the list of the pieces |
| `C143PZH...D` | 1,375 | for every piece the pattern of small cells with which it is tested |
| `C143PZH...P<n>` | 41,855 | the tests, some 25 pieces a file |
| `C143PZH...G` | 1,379 | all pieces of the list together |
| `C143PZH.KOK...` | 6,018 | every piece is a certified tube |
| `C143PZH`, the others | 760 | the facts in the form in which the files on top read them, and 44 files of general theorems |
| `C143ONRA.CBSeam...D<n>`, `.L`, `.P` | 8,154 | the common edges: tests, trees, joins |
| `C143ONRA`, the others | 667 | see above |

`names/` has the exact lists.

## How to call it

```
bash make.sh C143PZH.Prod.S029.D OUT                 # one file, .2 to 2 seconds
bash make.sh all OUT                                 # all files, some two processor minutes
bash make_many.sh NAMES OUT                          # all files whose names stand in the file NAMES, in one go
python3 program/write.py needs C143PZH.Prod.S030.L   # the texts of other folders that this file takes numbers from
```

It needs Python 3 (3.8 or later) without further packages.

9,459 of the files take long numbers from texts of other folders. These texts have to stand below OUT before, at their usual places; `INPUTS.tsv` names the folders (nearly all of these texts are written by `tubes-near-infinity-from-start-points` and its second and third part), `names/needs.tsv.zst` the files for each file. If one is missing, the program says which one and ends with code 3. The other 52,174 files need nothing from outside.

## What the program does

`program/fill.py` writes the short files from templates and tables (`data/short/`). `program/write.py` writes the files with long numbers. For such a file `data/lists/` holds the text without these numbers and says, in their order, where they stand: file, first number, how many. 1.3 million numbers are written this way out of 4,982 files of other folders; 5,821 of the numbers stand in no other file and are stored in `data/lists/` themselves. The program was made by comparing all long numbers of the whole package with each other; nothing is computed here, and nothing about this comparison enters a proof.

The program compares every text with `data/sums.tsv.xz` before it lays it down; a text with another sum is not written, its name is printed, and the call ends with code 3.

## Same bytes, and a neutral head

All 61,633 texts were written in two whole runs (Python 3.14, and Python 3.13 of Debian 13); 60,078 have the published SHA-256. In the other 1,555 the stored head (`/-! .. -/`) had named the program and the place of the file from which the text was made; these words are left out here, with the same number of lines. With the old words in place each of them has the published sum, too. `data/sums.tsv.xz` gives the published sum of every module and, for these 1,555, the sum of the text as it is written here. Lean keeps this comment, so the compiled files differ from ours in it and in nothing else.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1; the options that a file needs stand in the file. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.
