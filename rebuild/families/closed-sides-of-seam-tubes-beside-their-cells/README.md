# Closed sides of seam tubes, written from the cells beside them (input 3)

This folder writes 25,830 Lean files (4.5 GB of text) of 31 packages. They belong to input 3. The folder itself has 83 MB: nearly all long numbers in these files are the numbers of certified cells that stand in a file beside them, or follow from them exactly.

## What the files say

A finished tube says that over a box of three real parameters the six equations of a chart have exactly one solution inside stated rectangles around six centres. An end of a curve of solutions can have its block, the leading part of four of the six bodies, at such a solution. *Side A* of the tube is the set of the blocks of its solutions with a positive first parameter, *side B* the set of their images under the change of sign of all differences.

A file `<P>.MS.<tube>` closes one side of one tube; its theorem `sideA` or `sideB` is `RLF1.LeafCloseDXrG T0 Z k`, where Z is the side and k the sign class of the tube. In words: for every end of a curve of solutions whose block lies in Z and has the class k, with outer masses such that 19 m0 <= m4, the condition `GBR9.Red9At` holds, which leads from the positive masses and other facts about the end to a contradiction. So no end with these facts has its block in Z. Ends of three kinds are left out and are treated in other files: `CBG1.AnyIso`, `Rc0cR1.MonoACond`, `GBCore.MonoAt`.

The files `<P>.MP.<tube>_..`, `.MQ.`, `.ME.` do the same for one part of the box of a tube, or hold the tests for such a part; the files `MS` of the same package put the parts together.

A file holds

* the centres of one or more certified cells once more, as lists of whole numbers (`T8`), and the same lists cut to degree 6 with wider radii (`T`); `truncOK` and `joinOK` test that they belong together and to the finished tube;
* where the cell covers only a part of the box, or is another tube than the finished one, the differences to the centres of the finished tube (`dls`), with the test `cutB`;
* a tree of cuts of the box (`treeA`, `treeB`) and one theorem for each of its leaves (`LA0`, `LA1`, ..): the kernel evaluates a test in whole numbers on this part of the box, and it answers yes. The proof term `treeA_ok` puts the leaves together.

The cells themselves are in the files `<P>.MC...` (a few `MD`, `ME`), which these files import. Other folders hold them, see below. Only 461 files `MP` of `C127SZ` and `C127SY` have certified cells of their own, whose numbers stand in the tables.

| files | number |
|---|---|
| `JSL2h3bSM.MS` | 16,818 |
| `JSL2h3bEW.MS` | 475 |
| `FCNP.MS`, `HFW.MS`, `BBKF.MS`, `ESSF.MS` | 1,336 |
| `E1L2SM.MS` | 465 |
| `SLNR.MS`, `SLNG.MS`, `SLNH.MS`, `SLNH.MQ` | 1,754 |
| `SLNM.MP`, `SLNY.MP`, `SLNL.MP`, `SLNX.ME`, `SLNZ.ME` | 2,910 |
| `VQLG.MS`, `VQSU.MS`, `VQLY.MS`, `VQLX.MS`, `VQSH.MS`, `VQLW.MS` | 375 |
| `Y2SLP.MS`, `Y2SLS.MS`, `Y2SYP.MS`, `Y2SGP.MS`, `Y2SLW.MS`, `Y2SLV.MS`, `Y2SMB.MS` | 142 |
| `C127SZ.MP`, `C127SY.MP`, `C127SP.MP` | 1,555 |

Of `BBKF` and `E1L2SM` some files `MS` hold certified cells of their own; they are in the folder `certified-cells-of-further-families`, and `names/` lists the ones that are here.

## How to call it

```
bash make.sh JSL2h3bSM.MS.c2R_b1_p289_n031_g003 OUT      # one file, about a second
bash make_many.sh NAMES OUT                             # all files whose names stand in the file NAMES, in one go
bash make.sh all OUT                                    # all files, shared by all processors
python3 program/write.py needs JSL2h3bSM.MS.c2R_b1_p289_n031_g003      # the texts of other folders that this file reads
```

It needs Python 3 (3.8 or later) without further packages.

24,503 of the files read texts with cells of other folders: every module `<P>.M?...` that such a file imports has to stand below OUT before, at its usual place. `INPUTS.tsv` names the folders, `names/needs.tsv.zst` the texts for each file. If one is missing, the program says which one and ends with code 3.

## What the program does

`data/texts/` holds the texts with signs in the place of what follows from somewhere else (the form stands at the head of `program/write.py`):

1. a whole number of nine digits or more that stands in the text of a cell: its place there;
2. a list cut to a lower degree: the lower bits of the packed list, since the terms stand in the order of their degree and every number takes 96 bits;
3. the theorems for the leaves of a tree and the proof term that joins them: written out from the tree;
4. the differences `dls`: the centres of the finished tube, written in the coordinates of the part, less those of the part's cell. The centres of the finished tube stand once in the table for all its parts (lines `T`); `move` in `write.py` is the function of the folder `sides-of-seam-tubes-from-parts`, word for word, and works in whole numbers.

Everything else (trees, radii, the words, and a few lists for which none of these ways holds) stands in the tables as it is. No number is rounded and nothing is searched; nothing about these ways enters a proof.

The program compares every text with `data/sums.tsv.xz` before it lays it down; a text with another sum is not written, its name is printed, and the call ends with code 3. A sum shows only that the text is the one of the list. That the statements are true is for Lean to decide, which computes every test again.

## Same bytes

All 25,830 texts were written in one whole run by `make_many.sh`, the names in random order, from an empty start (below OUT lay only the texts of other folders that `INPUTS.tsv` names): 48 processes, 84 seconds, 12 processor minutes, Python 3.13 on Debian 13. The sums were then taken from the written files: every one of them has the published SHA-256. No text was changed. Their heads name the programs that wrote them first.

Of the 50,091 texts of other folders that are read, 36,742 are cells that the folders `certified-cells-of-further-families` and `certified-cells-of-twenty-three-families` write; they were compared with the sums of these two folders, all the same. The others stand as texts in the folders that `INPUTS.tsv` names.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. Whether every file was compiled with one thread was not collected, so `MAP.tsv` has the option with a question mark. No file reads or starts anything while it compiles; the imports are all it needs.
