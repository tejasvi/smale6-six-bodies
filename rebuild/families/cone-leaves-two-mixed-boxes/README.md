# Leaves of a cover by cones, for two mixed boxes

153,333 Lean files, all modules `GbP3DC36M_...` and `GbP3DC37M_...` but one: `GbP3DC36M_K15x27x16x36sb2_D4190_v1` stands in the library. They are used in input 22. They go out as texts: `texts.list` holds the names, one a line, sorted. Their sums stand in the published list.

## What the files say

Two boxes in the plane, for two of the bodies, are fixed, and the first one is cut into slabs. Over a slab a point is looked for inside a cone (three of four cones, numbers 0, 1 and 3). A tree cuts cone and boxes into small pieces, and on each piece a fixed test answers yes. The test is a calculation with Taylor models of second order in integers; Lean's kernel does it (`by decide +kernel`). The definitions stand in `DBR1H1.ConeM5DefsV1`.

A name consists of the pair of boxes (`K15x27x16x36` or `K15x27x16x37`), the slab (`sb<n>`, 129 in all: 123 of the first pair, 6 of the second), the kind and a number:

| kind | files | content |
|---|---|---|
| `D<nnnn>` | 11,273 | numbers only: the small boxes (`boxL_<n>`), the cases that remain on each (`survL_<n>`), a matrix for every one of them (`witL_<n>_<i>`), and small trees |
| `S<nnnn>` | 141,879 | mostly up to 16 checks each, `chkWit_<n>_<i>`: the test `checkLeafB8QEOneTM2M5` answers yes for one box and one matrix; in some files `chkHead_<n>` (the list of cases of a box is complete) or `chkC_<n>` (small trees) |
| `Asm`, `AsmP<n>`, `Fix<n>` | 181 | the pieces put together along the tree; for the whole slab the theorems `chkCone_0`, `chkCone_1`, `chkCone_3` |

Nothing here has to be believed: with another number in a data file the kernel would refuse the check.

## Where they come from

A search divided each cone until the test passed, and a program wrote the tree as Lean text. The search ran for days on many processors; its result is contained in the data files. So the texts themselves are the shortest honest form of this part.

## Compiling

In the order `D`, `S`, `Asm`, with the compiled files that a text imports on `LEAN_PATH`: `lean -DElab.async=false -o X.olean X.lean`. A file with 16 checks took about five minutes and four gigabytes of memory.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 153,333 files 11,455 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
