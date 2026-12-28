# Tiles of the faces, bands and interiors of six cells near the isosceles curve

These files belong to six cells of the parameters. The parameters are the two masses `ρ2` and `ρ3` and a number `s`, with `t = s^3`. The names carry the cell (`L57_57_31`, `L58_58_31`, `L58_59_31`, `L59_59_31`, `L59_60_31`, `L61_62_31`) and the branch of the class quartic `M1LA.Quart` (`_1` or `_2`). Every cell is cut into tiles: tiles of the face, tiles of the band around the curve of isosceles solutions, and tiles of the interior.

These are texts, not a program: 92,384 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, sorted by name; `MAP.tsv` has one line for each of the twelve kinds.

## What is proved on a tile

1. At every point of the tile the quartic has a root in the rectangle of the branch.
2. A tree of boxes covers the tile. At every such root, each label of the tree (labels are numbers from 0 to 119) has a stored certificate whose box holds the root.
3. The certificates of one label are joined to one slot. The slot covers the whole tile and stays within its stored record (theorem `allreal`, statement `M1LA.RealizesN`). On the 140 tiles of the face that meet the curve, the slot covers those points of the tile whose root is the only one in the rectangle and belongs to a block (`M1LA.RealizesNM`).
4. Pairs of slots whose stored records do not keep them apart stand in the list `ex`. For these pairs it is proved that wherever both slots are good (`Slot.good`) their lifted points differ, and that neither point is the partner of the other with the opposite sign (theorem `ptsep`, statement `M1LA.PtSepS`).
5. Every slot of a tile of the face or the band is closed (theorem `kills`): a point that satisfies the side conditions `M1LA.QCoreN`, and whose block or conjugate block belongs to the slot, lies in a closed set (`RG.RestBoxKillAll`). 534 of these 1,386 theorems have the hypothesis `H12K`, a statement about the edge that is proved elsewhere. The slots of the interior tiles are closed in the package `ISOH`.
6. The tiles are put together. The leaf statement `M1LA.LeafPropC` speaks about the points with `ρ2 ≤ ρ3`. On the tiles of the face and the band it follows from their slots (theorem `tiles`). When it also holds on the tiles of the interior, it holds on the whole cell for this branch (theorem `branch2`; on the first branch, theorem `branch1`, all tiles are tiles of the interior).

## Kinds of files, in the order in which they use one another

| Kind | Files | What it holds |
|---|---|---|
| `ISOBU.TT4` | 75,131 | step 2 on the 693 tiles of the band; long trees are cut into pieces |
| `ISOBU.QX` | 1,067 | step 1 on the tiles of the band |
| `ISOBU.BQ`, `ISOBU.BF` | 693 each | steps 3 and 4 on the tiles of the band, first for 108 labels, then for all 120 |
| `ISOBU.FT5` | 2,684 | steps 1 and 2 on the 693 tiles of the face |
| `ISOBU.FU` | 693 | steps 3 and 4 on the tiles of the face, 120 slots each |
| `ISOBU.FT6R` | 5,694 | steps 1 and 2 on tiles of the interior, each time for the labels of one group of charts |
| `ISOBU.FUR` | 4,285 | steps 3 and 4 on tiles of the interior, 1 to 12 slots each |
| `ISOBU.EK` | 38 | single slots of face and band, closed where the real part of the last coordinate is at least `(31/32)^2`, with the hypothesis `H12K` |
| `ISOBU.FK`, `ISOBU.BK` | 693 each | step 5 on the tiles of the face and of the band |
| `ISOBU.JC` | 20 | step 6: one file for the faces and one for the bands of each cell, and eight files for the branches of the cells |

The library modules of this package (`ISOBU.GenUV1` to `V5`, `ISOBU.MemListV1`, `ISOBU.FaceTileV1` and the others that a person wrote) stand in the library and not in this list.

## Size

11.9 GB plain. Sorted by name and packed with `zstd -19 --long=27` they are 0.43 GB.

## Where the numbers come from

The certificates were found by a search in floating point and rounded to whole numbers; the trees and the slots were computed from them with whole numbers, and small programs wrote the texts. The programs are not in this folder.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Options

The kinds `FT6R`, `FUR`, `FK`, `BK` and `EK` were compiled with `-DElab.async=false` on the command line. The others were compiled without options; many of them have the line `set_option Elab.async false` in the text itself.

## Heads

The stored heads name the program that wrote the file and its maker. They are left as they are.
