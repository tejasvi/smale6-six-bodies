# Cells beside the seams

This folder writes 393,908 Lean files, the generated modules whose names begin with `HS1`. The 60 modules of this name that were written by hand (`HS1LeafV3`, `HS1ChainV1`, `HS12Q..` and others) are in the library, and the modules `HS1Ck..` are another family. They are used in input 35, below the modules `GBC127B1.HpPkg1FinalV2`, `HS1Seam..`, `HAL1.FaceALFinalV1` and `HpZ1ZEClosedV1`.

## What the files say

Each seam is one base point, a pair of real numbers `(x2, x3)` that the name stands for (`S12` is (1/4, 1073/4096)). At this point a system of equations in seven complex unknowns has to be solved completely. The closing theorem of a seam (`HS1Seam..`) says: **every solution at the base point lies in one of 368 small boxes**, which `HS1B7..` lists.

The 32 collinear solutions are known explicitly (`HS1Coll..`). Each of the others is described by two complex numbers `t` and `r` in one of four charts (`ff`, `tt`, `ft`, `tf`), with |t|^2 and |r|^2 at most 2. This region of `t` and `r` has four real directions; it is cut into cells, and for each cell the files prove that every solution with its `t` and `r` in the cell lies in one of the 368 boxes (`HS1.SemV`). For that a cell is cut into halves, again and again, until on each small box one of a few tests succeeds; the tests are calculations with rigorous enclosures in Lean's kernel (`by decide +kernel`).

| file (`c` = seam, variant, `N`, `R` or `X` and a number) | number | content |
|---|---|---|
| `HS1L<c>` with `N` or `R` | 46,918 | a cell; small ones are proved in this file, large ones are put together from their pieces |
| `HS1L<c>P<j>` | 161,438 | a piece of a large cell: up to 2,000 small boxes |
| `HS1L<c>D`, `HS1L<c>SD` | 22,537 | data that the pieces of a cell share |
| `HS1L<c>C` | 59,287 | the discs around known solutions that the cell uses: each solution in such a disc lies in one of the 368 boxes |
| `HS1L<c>` with `X` | 12,369 | a cell in slanted coordinates, put together from its regions |
| `HS1L<c>SR<i>`, `HS1L<c>SR<i>M<j>` | 89,708 | such a region, and its pieces |
| `HS1Kite..` | 900 | discs around a point of a chart that two solutions share |
| `HS1B7..`, `HS1Coll..`, `HS1Const..`, `HS1Seam..` | 751 | the 368 boxes, the collinear solutions, the constants and the closing theorem of each seam |

## How to call it

```
bash make.sh HS1LS12ffN0060P0 OUT     # one file, one or two seconds
bash make.sh --all OUT                # all files, 319 GB
python3 program/cells.py --list       # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder (`INPUTS.tsv`: none). It calculates with whole numbers only, so every processor gives the same bytes.

## Where the data come from

The cut trees were found by a search that halves a box until one of the tests succeeds. The search is not needed here and is not part of this folder: Lean checks every small box again, and a wrong tree would be refused. For this release the trees were read back out of the finished files, and everything that many files have in common was written down once. `data/` holds for each file its frame, its numbers and its tree (53 MB for all); all other boxes follow from the first one by halving. `program/cells.py` explains the form at its beginning.

## Same bytes

All 393,908 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts: 393,908 are the same.

The heads of the files name the programs and the makers that wrote them first, in short names without any other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean --threads=1 -DElab.async=false -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`: `D` and `SD` first, then the pieces, then the cell, then `C`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
