# Exclusions on small boxes in two charts

This folder writes all 25,519 Lean files of the package `SCE1`. They are used in input 3, below `RCSA1.E1OfDiagV1`.

| files | number | what they say |
|---|---|---|
| `SCE1.Gen.<kind>.S2..`, `.S3..` | 21,084 | theorems `kill`: the statement `RestBoxKillAll` for the points over one certified root in one small box, a cell of a long box of parameters in chart `S2` or `S3`, cut into slabs of a further parameter; the last coordinate of the points, r_K = m4/m0, is real and positive. It says: for all masses, no end of a curve of solutions has its limit point there, because a contradiction follows from the facts that the proof has shown for such an end (`Red9At`). Three special kinds of ends are left out; other files treat them. In 19,428 of the files theorems have a condition: the label of the solution, a number, lies in a given list. A theorem with the name `killNear` covers only the points where one ratio of distances differs from 1 by less than 1/2; the `kill` beside it may cover only the other points. The files hold the numbers of the box and tests on them that the kernel computes |
| `SCE1.Sign..` | 1,941 | the same statement for some cells of one long box, by a sign (theorems `dead_..`) |
| `SCE1.T1D..`, `T1H..`, `T1HX..`, `T1HV2..` and similar | 530 | another statement, for cells or halves of cells: no solution of the relations over the certified root of a record in the cell has a real ratio of the masses m5 and m1 (theorems `dead..`) |
| `SCE1.Rec..` | 1,941 | for one long box: all the cells put together (theorems `leafM_A` to `leafHM_B`, with one assumption on the region of equal cubes, `EdgeClosed EqCubesReg`) |
| others | 23 | the library of the package |

## How to call it

```
bash make.sh SCE1.Gen.ProdGap.S2.L04928R.B02L3 OUT     # one file
bash make.sh --all OUT 64                              # all files, with 64 processes
python3 program/make.py --list                         # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing outside the folder is read.

## What the program does

It prints saved texts. It is not the search that found the boxes. In a `Gen` file nine tenths of the packed bytes are one list, `midBL`: the results of the first part of a fixed calculation on every leaf of the box. This list follows from other numbers in the same file, so the tables in `data/` have a mark in its place, and `program/midlist.py` computes it again with whole numbers. So 24 GB of packed texts become 172 MB here. A file takes between half a second and ten seconds.

Faster, with a C compiler (gcc 14 or later):

```
cc -O2 -std=gnu2x -shared -fPIC -o fast_lists.so program/fast_lists.c
LISTS=$PWD/fast_lists.so bash make.sh SCE1.Gen.ProdGap.S2.L04928R.B02L3 OUT
```

`program/fast_lists.c` computes the same whole numbers as `program/taylor.py` and `program/leaf.py`; a file then takes less than a second as a rule. If a number could become too large for its 512 bits, the program goes the slow way by itself.

`data/index.tsv.zst` tells where the text of a file stands in `data/texts-<n>.zst`, `data/steps-1.json` and `steps-2.json` are the two versions of the fixed calculation.

## Same bytes

All 25,519 files were written once with this folder as it stands, `fast_lists.c` included, and all have the SHA-256 that they have to have. 3,079 of them, some of every kind, were written the slow way too: the same. When the tables were made, every list that was left out was computed again out of the numbers beside it, and it was the same as the saved one, digit for digit: 269,203 lists.

Tried on a plain Debian 13 too (gcc 14.2, Python 3.13.5).

neutral head: in the stored comment at the head of a file, and of each part of a `Gen` file, the name of a folder stood in front of the name of the program that wrote it. Here only the name of the program stands. This concerns 25,509 of the 25,519 files; the other 10 have the SHA-256 of the published list. Nothing else differs: every text was made from the text of the published list by taking this name away, and the SHA-256 of that text was checked. `data/sums.tsv.zst` has the SHA-256 of every text as this folder writes it. The compiled files of these texts have another SHA-256 than the published ones, because Lean keeps the comment; their constants are the same.

Nothing depends on the machine: the program uses whole numbers only.

## Compiling

Lean 4.35.0. The options that count stand in the texts; of the command line we know only that `-DElab.async=false` was the rule. Lean reads only the files that a text imports and starts no other program. The largest texts have 13 MB.
