# Pieces that follow a solution over discs

This folder writes 35,137 Lean files, the modules `C3ARIBH1..` and `C3RD..`. They are used in input 20.

## What a file says

Six equations in six unknowns depend on two parameters: s runs through an interval, t through a disc of the complex plane. A piece belongs to a box in s and t. It holds six polynomials in s and t that follow one solution over the whole box, 36 polynomials for an approximate inverse of the matrix of derivatives, radii and exact bounds, some 1,100 whole numbers at 2^-60, all packed into ONE whole number, 7 KB long in the mean. A Newton test in whole numbers shows that near the polynomials there is exactly one solution at every point of the box.

| names | files | content |
|---|---|---|
| `C3ARIBH1.<family>.C<n>` | 14,591 | up to eight pieces of a family and their tests (`headR`, `rowOK`, `colOK`), `true` by the kernel; together `pieceAllRN` |
| `C3ARIBH1.ChIw3.DP.P_..` | 4,927 | the same for one piece in the chart I |
| `C3ARIBH1.HF..` | 10,073 | a further test for the pieces of such a file (`gapOK2`) and what follows from it (`HFOKO` and its sister) |
| the other `C3ARIBH1..` | 604 | the pieces of a family put together, lists of families for parts of the region |
| `C3RD.Fam.<family>.V<n>` | 4,105 | up to 24 of these pieces with their numbers written out, and the proof that both forms are the same |
| the other `C3RD..` | 837 | the views of a family put together |

The region of input 20 is covered by families in seven charts: `IinvK` (small t), `ChI`, `IO` (large t) and `IA`, `IAP`, `IBV`, `IE` (corners and edges).

## How to call it

```
bash make.sh C3ARIBH1.INTr1k3b.C135 OUT      # one text, some seconds
bash make.sh all OUT                         # every text; all OUT 0 8 .. all OUT 7 8 share the work
```

It needs Python 3.9 or later without further packages, `zstd`, bash and a C compiler (`cc`, or `CC=..`). No other folder is read. All texts together take some 4 hours of one processor.

## What the program does

The texts hold 5.7 GB, this folder 6 MB. `data/pieces.zst` keeps one line for every one of the 117,877 pieces: chart, box, degrees, a rough start for the solution (12 short numbers), 12 small whole numbers for the last digits of the centre, and the radius r. From these `program/pieces.py`

1. finds the solution over the centre of the box, to some 25 digits, rounds it and adds the 12 small numbers: this is the centre as the first computation had it, some units in the last place away;
2. solves the equations in 256 points around the box, inverts the matrix of derivatives there and transforms both with a Fourier transform (`discs.c`, `systems.c`): the polynomials, rounded to 2^-60;
3. computes the bounds exactly in whole numbers (`bounds.c`), and from them the contraction factor and the inner radius;
4. packs all of it into one number.

Three pieces (`CBV3..`), whose polynomials were made even by hand, stand in the table as they are. `data/frames` holds the texts with marks in place of the numbers (`program/texts.py` says which); `data/equations.json` has the equations of the seven charts.

`make.sh` never writes a text with another checksum: the first 16 digits of every SHA-256 stand in the frames.

## What the digits depend on

Step 2 was first done with Python and numpy. The C files carry out the same steps one by one, in the order that numpy and its library OpenBLAS take on processors with AVX-512 and, for seven families, on those without it; the table names the order for every piece. So any processor gives the same texts. A processor without fused operations uses the function `fma` of the C library.

## How far this was tested

All 35,137 texts were written by `make.sh all` of this folder and the written files have the SHA-256 of the list (24 files with a neutral head: the one in `data/new_sums.tsv`). The C part was the one that the folder itself had built in a plain Debian 13 system without network (gcc 14.2); the run was on AMD processors (Debian 13, Python 3.13). In the plain system 24 calls at the same moment, into a folder with a blank in its name, gave the right texts as well. Another hand wrote all of them once more by the same command, everything inside the plain system: the same 35,137 texts. 48 texts drawn by lot were also written as on a processor without fused operations (the C part built for it, the C library told so): the same texts.

## Neutral head

Most texts have a stored head (`/-! .. -/`) that names the program and the table they were printed from; Lean stores it in the compiled file, so it stays. In 24 files (`C3ARIBH1.UnionV4..` and `C3ARIBH1.UnionV5..`, names ending in `.Fs` or `.FsPre`) one word of this head is replaced by another of the same length; the number of lines is the same, and nothing else is changed. `data/new_sums.tsv` has these 24: module, SHA-256 of the published text, SHA-256 of the text as this folder writes it. Their compiled files differ from ours in this comment and in nothing else.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The option field of the map has a question mark because the command line of the run is not certain; the texts set `autoImplicit false` themselves.
