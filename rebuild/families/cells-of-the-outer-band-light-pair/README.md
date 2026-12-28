# Cells of the outer band with a light pair

One program writes the package `G1LZ` of input 33 (6,074 files, 4.9 GB of text out of 22 MB of data). It is used below the theorem of the module `D3ASM1.LastThmR23`.

## What the files say

The masses are `1, m1, m2, m3`, the lightest one being 1; the unknowns are ten complex numbers that satisfy ten equations (`Z10`). In these files the two light bodies come close to each other. For 50 zeros, and for one or more of the regions of masses in the list below, the files prove: there is a closed set `T` of masses and unknowns, a tube, such that over every mass of the region that lies in the box of the chart there is exactly one solution of the ten equations in `T` (theorem `piece` or `pieceX`), and this solution has the property `T1P` (theorem `kill` or `killX`). The files whose names end in `J` or `JH` join two charts; there the statement holds for every mass of the region.

`T1P` (`GBC127A1.TP.T1P`) says, for every placement of the four bodies that fits the ten numbers: if `y_k` is a square root of 1 / (centred position of body `k`), then for any signs `a_k`, `b_k` and any `u > 0` the sum of `m_k a_k y_k` plus `i u` times the sum of `m_k b_k y_k` is not 0.

| region | masses (always also `m1 <= m2` and `512 m2 <= m3`) |
|---|---|
| `LFAM.HBD1` | `4/3 <= m1 <= 128/13` |
| `G1LF.HLow p q` | `p/q <= m1 <= 4/3` (files with `H` behind the chart: `32/31`, `8/7` or `1`) |
| `G1LF.HFr` (`F` behind the chart) | `217/200 <= m1 <= 128/13` and six walls beside the curve `m1^(-1/2) + m2^(-1/2) = 24/25` |
| `G1LF.HZF` (`F` behind the chart, one zero) | `32/31 <= m1 <= 128/13` and eight walls in `m1` and `m3` |
| `G1LF.HFL` (`B` behind the chart) | `32/31 <= m1 <= 128/13`, `64 m1 <= m2`, `4096 m2^3 <= m1 m3^2` |

A name is `G1LZ.<zero><chart><region>` with an ending. The chart (`L1`, `L3I`, `L3a`, `L3b`, `L3c`, `L4`) says how the three masses enter through three small parameters.

| ending | files | content |
|---|---|---|
| `c<number>` | 4,619 | cells, one to 24 in a file (12 in 2,885 files, 24 in 1,544). A cell is a small box of the three parameters with a polynomial for each of the ten unknowns, an approximate inverse and radii, all as whole numbers. The kernel computes a row test over these numbers (`chk`); from it follows that over every mass of the region in the box there is exactly one solution within the radii (`ok`). In 2,739 of the files, for some or all of their cells, `kill` says that this solution has the property `T1P` |
| `X<number>`, `X` | 1,296 and 77 | the tree of the cells of one zero in one chart, in parts, and the whole: at every wall between two cells it is tested that both hold the same solution |
| nothing | 50 | the same in one file, or a small zero altogether |
| `J`, `JH` | 32 | the tubes of two charts joined at a common mass |

## How it is called

    bash make.sh G1LZ.Z1144L3aHc05 OUT
    bash make.sh all:G1LZ.Z1178L3I OUT
    bash make.sh --list

`make.sh` writes `OUT/G1LZ/Z1144L3aHc05.lean`; with `all:` in front of a beginning of names it writes all files that begin so. It needs `python3` with its standard library (3.11 or later; `PYTHON=..` names another one) and a C compiler, nothing else, and it reads nothing outside this folder (`INPUTS.tsv`: none). A file of cells takes about a second.

* `program/make.py`: finds the module and writes it: the short text of the file is stored, with a mark in place of the long numbers of its cells.
* `program/cells.py`: the long numbers of one cell, which are 97 hundredths of the text: Newton steps from the start point, the solutions at the 729 or 1331 nodes of the box, polynomials through them, an approximate inverse, everything rounded to whole numbers.
* `program/numbers.c`: the steps in double precision, in a fixed order. The order is the one of OpenBLAS and, for absolute values, of NumPy; the notices of both stand in the head of the file.
* `program/charts.py`: the equations in the six charts.
* `data/<zero><chart><region>.xz`: a line for every file: its short text, and for each cell the kind of digits and the start point (ten complex numbers). For a cell of the tiling the start point comes from the search that found the cells; a small cell on a wall between two others starts from the value of a neighbour's polynomials there.
* `data/matrices.xz`: the constant matrices of the fit. `data/short.xz`: the files without cells and the 32 joins, as they are.

The search that cut the regions into cells, and the search for the trees, are not part of this folder. A wrong number in the data cannot give a wrong theorem: Lean tests every cell again.

## The same bytes on every machine

The polynomials are fits in double precision. They were first made with a matrix library on three kinds of processors, and the last digits of such a library depend on the processor: in which pieces a long sum is added, which products are rounded alone. `numbers.c` does every step in the order that belongs to each kind, and `matrices.xz` holds the constant matrices for each kind, so nothing depends any more on the processor, on a library or on its version. The kind of each cell is written in the data (`a`: AMD with AVX-512, `b`: Intel with AVX-512, `c`: without AVX-512).

Before the first cell the program solves a few small systems and holds the results against a sum. If a compiler changes the order of the operations, it says so and stops with code 3.

**Tested.** Every one of the 6,074 files was made with this program on an AMD processor (Zen 4) under Python 3.13.5 and has the published SHA-256; it takes half a processor hour in all. One file in twenty, 306 from all tables, was made once more with a build that uses no fused instruction of the processor: the same bytes. The first twelve tables were made on an Intel processor (Sapphire Rapids) too, 107 files: the same bytes.

## Compiling

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A file reads nothing but its imported modules. The head of every text names its first maker and program in short; these names mean nothing beyond that.
