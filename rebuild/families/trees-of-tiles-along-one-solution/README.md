# Trees of tiles along one solution

This folder writes 20,234 Lean files: all modules of the packages `K03T8261` (11,624), `K4T10267` (1,793), `K4T10028` (142), `K4T10045` (6), `K4T8398` (1), `S3PT8265` (797), `S3PT8266` (958), `S3PT8269` (1,537), `S3PT8270` (7), `P2WT10028` (2,049), `P2WT10043` (664) and `P2WT10045` (656). They belong to input 35 (theorem `H2bP2FinalV1`).

## What the files say

The six-body equations are reduced to seven equations `F7` in seven complex unknowns with two real parameters `x2`, `x3`. Over most rectangles of the parameters all solutions are enclosed by one family of sheets for the whole cell. For the few solutions that this family leaves out near walls (a squared distance grows without bound there) other unknowns are used, in seven **charts** (`E1`, `E1N`, `E2`, `E2N`, `E2Q`, `E3K`, `E5`; `E2Q` is `E2` with more tests for the masses), and each such solution gets a tree of its own.

A tree cuts a rectangle into tiles. On a tile a solution is given by Taylor polynomials with an error radius, and Lean checks a Krawczyk test with integers at scale 2^80, which encloses it for every parameter point of the tile. Neighbouring tiles have to fit. The result is the theorem `tube_ok`: over the whole rectangle the enclosed set is *valid* (`ValidTubeIS4`): it is closed; at each parameter point only finitely many solutions lie in it; around each of them the tube is open, so that no solution can leave it through its wall while the parameters move in the rectangle; and every solution in it satisfies the condition `KillPredRealWInScope`: its unknowns `W2`, `W3` are `x2`, `x3` or `-x2`, `-x3` (all bodies on a line); or `W2` and `W3` are both real; or of the two masses `M2`, `M3` that belong to it one is not real or is negative, or `2 x2 < M3 (x3 - x2)`; or no configuration of the range that is treated (`KiteSol.InScope`) belongs to it. So a solution in the tube that belongs to the problem has real `W2` and `W3`. Where the mirror image of the solution is needed too, `sig_ok` says the same for it.

| file | number | content |
|---|---|---|
| `<tree>.S<n>` | 12,380 | up to 24 tiles of a large tree (64 in the packages `S3PT...` and `P2WT...`, 12 in one tree) |
| `<tree>.Tree` | 3,542 | the tree above these tiles: cover, seams, `tube_ok`, `sig_ok` |
| packs, for instance `K03T8261.kE10002` | 4,312 | several small trees, each complete |

## How to call it

```
bash make.sh K03T8261.kE10002 OUT     # one file, a few seconds
```

It needs only Python 3, no further packages, and before Python 3.14 the program `zstd`. With Python 3.13 or later a file takes about a second, with older versions (they have no `math.fma`) about two. Nothing is read outside this folder. `make.sh` compares its text with the first 16 digits of the published SHA-256 sum and ends with code 3 if it is another one.

## The data

* `data/trees.jsonl.zst`, one line for each large tree or pack: chart (`c`), the form of the test (`f`), the kind of processor (`a` for all trees of the line, `p` for one tree), and for each tree its rectangle (`b`, in units of 2^-80), the order of its cuts (`n`; `X`, `Y`: cut in the middle in that direction, `.`: a tile), the number of its first tile (`o`) and, for a few tiles, corrections of single numbers (`x`).
* `data/roots.bin.zst`: for each of the 422,579 tiles the solution at its centre, seven complex numbers in double precision, 112 bytes, written as 128 bytes of seven bits each.
* `data/sums.tsv.zst`: the first 16 digits of the published SHA-256 sum of each text.

`program/sheets.py` computes everything else in a tile from these numbers: the Taylor polynomials, the approximate inverse of the matrix of derivatives, the radii and the scales, and tests the tile with an exact twin of the Lean test. `program/linear.py` holds the products and the inverse of small matrices, `program/make_tiles.py` the texts. The solutions and the cuts were found by a search that follows all 368 solutions through the cell and halves a rectangle until its tiles pass; that search is not part of this folder. A wrong solution or a wrong cut would be refused by the test here and again by Lean.

In 15,037 files (all parts and packs of `K03T8261`, `S3PT...` and `P2WT...`, and 55 files of `K4T10028` and `K4T10045`) a tile is checked by way of a faster twin of the test (`S3AFW.CT.ok`); the table says which.

## Same bytes

The numbers of a tile come from double-precision arithmetic. Our files were made with numpy and its library OpenBLAS, whose last digits depend on the processor: the trees of `K03T8261` and `S3PT...` were made as on processors with AVX-512, those of the packages `K4T...` as on processors without it, those of `P2WT...` partly so and partly so. `program/linear.py` goes both ways step by step, with every single operation written out, and the table says for each tree which way to take. It follows the order of the operations in OpenBLAS, LAPACK and numpy (BSD licence; the texts lie beside it). So the same texts come out on every computer, without numpy.

All 20,234 texts were printed again on a plain Debian 13 (Python 3.13) and compared with the published list of SHA-256 sums: 20,234 of 20,234 are the same.

4,815 tiles needed a correction of last digits, which stands in the table. In nearly all of them one component of the solution is smaller than 2^-27; the texts keep numbers in units of 2^-80, so its last bits are lost, and the table was made from the texts. For 60 of them we do not know the reason.

Nothing in the texts depends on the time or the order.

## Compiling

`lean --threads=1 -DElab.async=false -Dlinter.all=false`, with the imported files on `LEAN_PATH`; first the parts `S<n>`, then `Tree`. While Lean compiles such a file it reads only its imports and starts no other program. A file with 24 tiles took about three minutes of one processor.
