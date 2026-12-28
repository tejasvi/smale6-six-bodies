# Records of leaves, two small bodies close together, from their solutions

This folder writes 139,194 Lean files, 8.1 GB: all modules `HRA1C.*`. They stand below `D3ASM1.Stage.PGV1` and `D3ASM1.Stage.PMV1`.

## What the files say

A region of two parameters (one for the smallest mass, one for the second) is cut into 1,568 leaves. On a leaf the solutions of a polynomial system in seven or eight complex
unknowns are caught by records: for a box in the parameters a record holds a centre with slopes, an approximate inverse of the derivative with its own slopes, and radii, all
as whole numbers in units of 2^-80. A leaf has 108 to 1,120 records, for 108 classes of solutions; the modules of a leaf `<leaf>` are

| module | files | content |
|---|---|---|
| `<leaf>Data` | 1,568 | the records of the leaf (`d0`, `d1`, ..), their groups (same chart, same box), and one record for a disc in the first two unknowns |
| `<leaf>CkT<n>` | 32,058 | twelve records or fewer: each passes the contraction test (`kcheckT = true`) |
| `<leaf>CkP<n>` | 32,040 | the same records: each passes the sign test by which its solution is excluded (`posT .. = true`) |
| `<leaf>LPr<n>` | 47,935 | for some records: every other record of the leaf whose box meets theirs belongs to a separate disc, or to a chart that needs no comparison (`pairL`) |
| `<leaf>CkB` | 1,568 | the disc passes its test, and every record lies in it |
| `<leaf>Leaf` | 1,567 | these tests as statements on all records of the leaf |
| `<leaf>T<i>M<j>`, `<leaf>B<b>X<x>`, .. | 22,458 | one cell of the leaf: the 108 records that belong to it, put together to `piece : RGK1.D3G.PieceC (LeadCoreS 1)`, the form that the covering theorem reads |

Every test is computed in Lean's kernel (`by decide +kernel`). A wrong number would make Lean refuse the file, so nothing in this program has to be believed.

## How to call it

```
bash make.sh HRA1C.FZB23o128R1o16a3o32CkT0 OUT       # one file, about two seconds
bash make.sh all OUT FZB23o128R1o16a3o32             # all files of one leaf
LANES=8 bash make.sh all OUT                         # all files, 8.1 GB, some four minutes of one processor in all
bash make.sh list FILE OUT                           # the modules named in FILE
```

It needs Python 3 (nothing beside its standard library) and a C compiler that knows `__int128` (`gcc` or `clang`, or the one named in the variable `CC`). It reads nothing outside
this folder.

## How it works

Stored are, for each of the 377,603 records, its box, its chart, a rounded solution (three binary places are enough for most), and its radii (`data/leaves`, 46 MB; the format stands
at the beginning of `program/store.py`). The radii make up most of it. Then

1. Newton's method leads the rounded solution to the one that was used; what differs in the last places is stored in units of the last place;
2. `program/records.c` computes the slopes, the inverse and the slopes of the inverse from the equations of the chart (`data/charts.json`: twenty charts, each a list of plain steps);
3. `program/printers` writes the files of a leaf. Its nine programs are those that wrote the files, with their input part taken away: `far_*` for the far solutions, `cor_v1` for these in
   the corner, `leaf_*` for the near ones.

Five leaves of other printers (257 files) stand as text in `data/texts.json.xz`; their records are computed as well, except 14 of special charts.

In 13,880 records the solution has very small parts, whose lowest binary digits are cut off in the text. Some last digits do not follow from it then; the tables hold the
corrections, 427,818 numbers. The radii come out of the finished files; how they were chosen is not part of this folder, nor is the search for the leaves.

## Same bytes

All 139,194 texts were written with this folder and compared: every one has the SHA-256 of the list of the sources. For that run `records.c` was compiled by the gcc 14.2 of Debian 13.
Under a bare Debian 13 with its own Python 3.13.5 and compiler 128 files drawn from all kinds came out right, and the same 128 on an Intel processor. A digit changed on purpose in a
radius was found, in the data file of that leaf and in no other file.

The records were made with a matrix library whose last digits depend on the kind of processor. Both kinds that occur are written out step by step in `records.c`, and the table of
each leaf says which one it is; so the digits hang neither on the processor nor on a library.

The heads of the files name the first maker and program of each form. These short names have no other meaning; they stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. First `<leaf>Data`, then `CkT`, `CkP`, `LPr` and `CkB`, then `<leaf>Leaf`, then the cells. The files read no data file and start no program. The
options of the command line were not collected.
