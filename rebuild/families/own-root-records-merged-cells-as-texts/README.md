# Own-root records: merged cells, as texts

17,776 modules, 17,772 of the family `N3BOwnMS` and four of the family `N3BOwnMK`, whose Lean texts go out as they are, in place of a program. They belong to inputs 24 to 27 and are used by the theorem `NPSOWN1.NPSClosedV1` on one region of the parameters (4 to 13 boxes of each family by `NPCOWN1.FILL.StageNPCV13`).

`texts.list` has all names, one a line, sorted. `MAP.tsv` has one line for each family.

## The names

`N3BOwnMS.N3B_s17o128_r1_002.s17o128_r1_b43264.q26`

| part | meaning |
|---|---|
| `N3BOwnMS` | family |
| `N3B_s17o128_r1_002` | a folder of boxes: slab 17 of 128, root 1 of 3, folder 2 (a few names have `N3_` and slabs of 512) |
| `s17o128_r1_b43264` | the box: number 43264 in that slab, for that root |
| `.q26` | present only where the module of a box was too long for one file: part 26, a group of independent blocks of it, with the same theorem names. The module without `.q` imports all its parts |

## What the files say

A **record** is a certificate over one cell of a box. It holds a certified root and a list of tubes. Each tube encloses one class of zeros of the equations over the whole cell. Records of three kinds are used here: those of the whole box (`N3BRecs`), those of smaller cells with the root of the box (`N3BOwnMB`), and **own-root records** (`N3BOwnR`), which have a root tube of their own, fitted to the smaller cell. These families stand in other folders.

| family | files | content |
|---|---|---|
| `N3BOwnMK` | 4 | exclusion tests for the records `N3BOwnMB`, for four boxes of an earlier list; the other 9,787 files of this family come out of the program in `exclusion-tests-of-records-of-parts`. `kill_all`: the kernel evaluates one test over all classes of a cell. `kill_get`: the answer for each class |
| `N3BOwnMS` | 17,772 | the merged cells. For every cell: all tubes that hold there (`blk0`, `blk1`, ..), each with its certificate (`hT`) and its exclusion (`hTK`), any two of them apart (`hsep`, `hsepK`), at least 120 in number (`hK`), where a certified pair of close zeros counts twice. Out of this comes `pieceM`, the closed piece of the cell |

## Why texts and not a program

A generator wrote these files out of the lists of the records that stand in each cell. It was changed about ten times while the family grew, and many cells were closed later one by one, with further kinds of records (pairs of close solutions in four forms, records of zones, escape records). All these forms together are more than the numbers in them, so the texts go out themselves. The records that they put together come from programs: `own-root-records-of-the-neck-cells`, `exclusion-tests-of-records-of-parts`, `records-in-two-other-charts`, `links-of-own-root-records` and `records-of-parts-of-the-neck-boxes`.

## Size

30.3 GB of text: 1.7 MB a file on average, up to 22 MB. In one pack (`zstd -19 --long=27`) all of them take 0.17 GB, because the files are much alike.

## Compiling

Our files were compiled with one thread and `-DElab.async=false`. On files of harder boxes one file took 4 minutes in the middle (`N3BOwnMS`), at most 97 minutes, and up to 13 GiB of memory. Lean reads no other files while it compiles them.

## The stored heads

The comment at the top of a file names the short name of a maker and the program that wrote it. These lines stay as they are, so every text has the published SHA-256, but for two: in two modules of `N3BOwnMS` that only import their parts, one comment line was shortened. `data/new_sums.tsv` names them, each with the SHA-256 of the text that was compiled and the one of the text in the pack.
