# Remaining short families: as texts, part 1

14,284 Lean files in 8 families, all names in `texts.list`; `names/` has the same names by family, one list for each line of `MAP.tsv`. In the first
column of the table a `#` stands for any number. Most of these files were printed by programs out of tables of numbers that a search had found;
as texts they are small, so they go out as they are. Files of the same families that another folder of this package writes or holds are not
listed here.

The texts lie in the packs of the folder `short-files-of-many-kinds`; the table `TEXTS.tsv.zst` beside those packs names the pack of every
text.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `P2G04T` | 374 | 101 | tiles of tubes in a chart of the seven equations: the kernel tests each tile (checkTileG) and that certain expressions do not vanish on it (checkNZTile); together a valid tube (ValidTubeIS4, see WORDS.md) |
| `P2G21T` | 1,079 | 101 | tiles of tubes in a chart of the seven equations: the kernel tests each tile (checkTileG) and that certain expressions do not vanish on it (checkNZTile); together a valid tube (ValidTubeIS4, see WORDS.md) |
| `P2G07T` | 20 | 101 | tiles of tubes in a chart of the seven equations: the kernel tests each tile (checkTileG) and that certain expressions do not vanish on it (checkNZTile); together a valid tube (ValidTubeIS4, see WORDS.md) |
| `P2G17T` | 2,589 | 101 | tiles of tubes in a chart of the seven equations: the kernel tests each tile (checkTileG) and that certain expressions do not vanish on it (checkNZTile); together a valid tube (ValidTubeIS4, see WORDS.md) |
| `P1N` | 8,659 | 182 | tubes along one curve of the parameters: the numbers of each box with the kernel's test on them (ok), and that neighbouring families of tubes and windows fit together (F_..) |
| `SLVD` | 901 | 222 | files of several sorts, counted over 21 drawn by lot (a file may count twice): data for the files above: 17 ERec (one record), 4 TR (a tree), 3 RR (a list of records) |
| `P2G12BT` | 1 | 286 | tiles of tubes in a chart of the seven equations: the kernel tests each tile (checkTileG); together a valid tube (ValidTubeIS4, see WORDS.md) |
| `SLUS` | 661 | 303 | records of one cell of the core: each a small box of the parameters with rectangles for eight unknowns, whole numbers (ERec) |

## Size

The texts of these families were not measured. Their compiled files pack to about 2.4 GB together; in two other families that were measured the
packed texts take four tenths of the packed compiled files.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which closing file needs a family, and by
way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment.
