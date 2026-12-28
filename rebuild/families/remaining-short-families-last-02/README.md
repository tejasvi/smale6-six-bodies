# The last of the remaining short families: as texts, part 2

1,372 Lean files in 9 families, all names in `texts.list`; `names/` has the same names by family, one list for each line of `MAP.tsv`. In the first
column of the table a `#` stands for any number. Most of these files were printed by programs out of tables of numbers that a search had found;
as texts they are small, so they go out as they are. Files of the same families that another folder of this package writes or holds are not
listed here.

The texts lie in the packs of the folder `short-files-of-many-kinds`; the table `TEXTS.tsv.zst` beside those packs names the pack of every
text.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `H#W#SL` | 112 | 893 | over a strip of the two parameters one number bounds every zero of the seven equations, but for those in the stated set (HROut) |
| `L#E#A#` | 196 | 1020 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 9 l77rLeavesChkB (a list of leaves with their certificates), 6 okB (a tree is complete and its leaves have the right boxes), 4 l77eCellOuts4B; a statement: 2 L77nCellNoBadS (no point of the cell is a bad point); 4 of other sorts |
| `L#E#PW#` | 96 | 1042 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 7 l77rLeavesChkB (a list of leaves with their certificates), 2 okB (the fixed tests of one family); a statement: 12 L77nCellNoBadS (no point of the cell is a bad point) |
| `L#E#PZ#b` | 93 | 1075 | one cell of a cover: the kernel's tests of its leaves and families (l77rLeavesChkB, okB), and the summary: no point of the cell that the cover assigns to it is bad (L77nCellNoBadS) |
| `L#E#WZb` | 174 | 1149 | one cell of a cover: the kernel's tests of its leaves and families (l77rLeavesChkB, okB), and the summary: no point of the cell that the cover assigns to it is bad (L77nCellNoBadS) |
| `L#E#B#n` | 85 | 1176 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 12 l77rLeavesChkB (a list of leaves with their certificates), 4 okB (the fixed tests of one family); a statement: 3 L77nCellNoBadS (no point of the cell is a bad point); 2 of other sorts |
| `L#E#WZa` | 203 | 1478 | one cell of a cover: the kernel's tests of its leaves and families (l77rLeavesChkB, okB), and the summary: no point of the cell that the cover assigns to it is bad (L77nCellNoBadS) |
| `L#E#X#T` | 126 | 1587 | no point of one cell is a bad one of the case that the cell belongs to (L77nCellNoBadS), from a list of leaves that the kernel tests (l77rLeavesChkB) |
| `L#E#Z#b` | 287 | 3833 | a list of leaves with their certificates: the kernel computes the test of each, and all of them pass (l77rLeavesChkB) |

## Size

The texts of these families were not measured. Their compiled files pack to about 2.4 GB together; in two other families that were measured the
packed texts take four tenths of the packed compiled files.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which closing file needs a family, and by
way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment.
