# Tiles and their union

These are texts, not a program. `MAP.tsv` names the kinds, `names/` holds one exact list for each kind, and `texts.list.zst` holds all 17,817 names. Each text has its SHA-256 in the list of the Lean sources.

## What the files say

A region of parameters is cut into tiles, and each tile is shown to hold no point with the properties that a true configuration of this region has (`TY2Facts`, `TY2FactsZ`). The files do not say that the equations have no solution there; they say that no point with these properties has its numbers in the tile.

* **Trees** (`TileC..`): the stored tree of one tile with its constants, masks and root box.
* **Facts** (`TileF..`): the numerical facts of one tree, and that no such point lies in its region.
* **Items** (`TileI..`): one cell of a tile. A point of it is led to the nearest sheet, and the tree of that sheet excludes it.
* **Unions** (`UBand..`, `UFar..`): all tiles of a band or of a far region together. No such point is left there.
* **Shared files:** general lemmas on these trees and charts.

## Size

Below half a gigabyte when packed: the packs that hold 13,191 of the texts, together with other texts, take 0.3 GB. Plain, a file has up to some 4 MB.

## What Lean reads while it compiles such a file

One text of each kind was looked at only in its first lines, not for this question.

## How they were written

By several programs out of stored trees of a search. The programs are not part of this folder.
