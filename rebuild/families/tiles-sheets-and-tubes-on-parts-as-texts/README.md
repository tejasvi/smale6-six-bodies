# Tiles, sheets and records of tubes, eleven packages, as texts

These are texts, not a program. `MAP.tsv` names the kinds, `names/` holds one exact list for each kind, and `texts.list.zst` holds all names. Each text has its SHA-256 in the list of the Lean sources. The packs of the texts lie beside this folder under its name.

## What the files say

* **Chart tiles** (package `C8S`): numbers of one tile test after the other. The kernel computes the test and it answers yes, so on each tile the facts of one solution tube hold. A tree file joins the tiles of one box.
* **Sheets and class trees** (package `SLP`): locate certificates, class trees and sheets of plain items, tested by the kernel.
* **Records of sharper tubes** (package `C7S`): records and lemmas for the sharper tubes. The tubes themselves are in the folder `sharper-tubes-on-whole-boxes`, and the tubes on parts of a box (package `C7P`) in `tubes-records-and-leaves-on-parts`.
* **Small packages:** eight packages with 555 files in all, described by their names only.

## Size

Packed and sorted by name, a chart tile file takes about 41 KB and a file of `SLP` about 4 KB, measured on 3,000 and 592 neighbouring files. The whole folder should stay below 0.5 GB.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

In 98 files the comment that Lean stores at the head (`/-! .. -/`) named an inner place, an hour or a request. These words are left out; the number of lines is the same, and no word of the code was touched. Their compiled files differ from ours in this comment and in nothing else. `data/new_sums.tsv` has the 98: module, SHA-256 of the published text, SHA-256 of the text as it was compiled, which is the one in the list of the Lean sources. All other texts are the ones that were compiled, byte for byte.

## How they were written

By programs out of stored records: search programs found the numbers, and small programs printed them. The programs are not part of this folder.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 13,322 files 6,129 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of this line other folders give a part of the files now, and what stays here, 1,972 files, says something else, in whole or in part (25 to 45 files of each were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `C8S` | 1,972 | where two cells meet: at a common point every zero in the pieces of the one lies in the pieces of the other (`EEdgeEE`, about half of the files); that a set is one of the pieces of its cell; which pieces are linked, with the test |
