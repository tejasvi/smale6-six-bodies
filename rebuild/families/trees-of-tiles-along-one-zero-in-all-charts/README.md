# Trees of tiles along one zero, in all charts

This folder writes 356,926 Lean files of 162 families (`families.tsv` names them, with their numbers). They belong to input 35 (theorem `H2bP2FinalV1`).

## What the files say

The six-body equations are reduced to seven equations in seven complex unknowns with two real parameters (`x2` and `x3` in the Lean files, `x` and `y` here). A **sheet** is one zero of this system that is followed over a box of the parameters. Where a zero runs far out or comes near a pole other unknowns are used; each choice is a **chart** (`E1` to `E8` in `program/sheets.py`, with small variants).

The box is cut into halves, in `x` or in `y`, until over every piece there is a **tile**: a cubic polynomial in the place inside the piece, an approximate inverse of the matrix of derivatives, two radii and seven weights, all whole numbers in units of 2^-80. Lean's kernel tests a tile with whole numbers alone (`checkTileG`): there is exactly one zero inside the wide radius, it lies within the narrow one, and it either comes from no solution with positive masses (kind 0) or is its own mirror image (kind 3). In the families `ZJTR`, `SPSENT` and `ZJEN` some tiles have another test for the masses (`checkTileZ`, `checkTileEn`; kind `n` in the tables).

| file | number | content |
|---|---|---|
| `<tree>.S000`, `<tree>.S001`, .. | 244,180 | the tiles of a tree, 3,168,866 in all in these files, and for each the test, evaluated by the kernel |
| `<tree>.Tree` | 107,308 | the cuts: the tiles cover the box and fit along all sides. Theorem `tube_ok`: `ValidTubeIS4`, four facts about the joined tube over the box (it is closed; over each point it holds finitely many zeros; it holds everything of the box near each of its zeros; each of its zeros has real `W2`, `W3` or comes from no solution with positive masses) |
| `<tree>.Chart` | 75 | a chart in which `y` is replaced by a line that is bent in `x` |
| `C8S.T2.<box>` | 5,363 | three small trees over the same box one behind the other in one file, each with its tiles and its cuts under a line `/-! part .. -/`: 16,089 trees with 206,233 tiles |

## How to call it

```
bash make.sh P2G18T.w6350q11q01s12k223.S000 OUT     # one file, some seconds; PYTHON=... takes another Python
```

It needs Python 3 and nothing else; before Python 3.14 the program `zstd` has to be there as well. **No numpy, no compiler, no certain processor**: every rounded step is written out. Python 3.13 and later take about .05 seconds a tile, older ones (without `math.fma`) about twice as long for the same digits; all files together are about 50 hours of one processor. If a text is not the published one, `make.sh` says so and ends with code 3.

## The data

`data/<family>.tsv.zst` has one line a tree: name, form, tiles in a file, box, order of the cuts, **the zero at the centre of every tile** (seven complex numbers in double precision, as hexadecimal digits), corrections, kind of processor, and at the end the first 16 digits of the SHA-256 of each file. From the zero at the centre everything else follows: part 3 of `sheets.py` computes the polynomials and the inverse in double precision, part 4 the radii and weights in whole numbers, with the same test that Lean makes. `data/forms.json` holds the lines that all files of one form have in common. `data/several.tsv.zst` names, for each file that holds several trees, its trees (their lines stand in the table of the family) and the first 16 digits of its SHA-256.

The zeros and the cuts were found by a search that is not part of this folder. A wrong zero or a wrong cut would be refused by the test here and again by Lean.

## Same bytes

The tiles were first computed with numpy, whose last digits depend on the kind of processor: 95,037 trees were made with AVX-512, 28,350 without, 10 on both. The table says which, and `linear.py` has the steps of both kinds. It follows the order of the operations of OpenBLAS, LAPACK and numpy, written anew in Python; their licence texts (BSD) lie beside it. One function follows the GNU C Library, the size of a complex number; it stands in a file of its own, `hypot_glibc.py`, under the licence of that library (LGPL-2.1-or-later).

All 356,926 files were written again by the program exactly as it stands here (Python 3.14, nothing else) and compared with the published list of SHA-256 sums: all are the same, but for the heads named below. One tree in forty was written under Python 3.13 as well.

62,261 tiles need corrections of some of their numbers, half of them of five numbers or fewer. In 62,112 of them a component of the zero is smaller than 2^-27: the texts keep numbers in units of 2^-80, so its last bits are lost, and the tables were made from the texts. In the other 149 the text holds the zero with more digits than a double has.

**Neutral head**: the four tree files in `names/trees-with-a-changed-head.txt` and the 5,363 files with several trees have a comment above the first `namespace` that named the maker, a program and in the first four a day in brackets; the brackets and these words are left out here. The number of lines stays the same; `data/new_sums.tsv` has both sums.

## Compiling

`lean --threads=1 -DElab.async=false`, with the imported files on `LEAN_PATH`; first the parts `S000`, `S001`, .., then `Tree`; a file with several trees needs none of its own. The files import the common library, their own parts and, where there is one, `Chart`. While Lean compiles such a file it starts no other program.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 356,926 files 352,197 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
