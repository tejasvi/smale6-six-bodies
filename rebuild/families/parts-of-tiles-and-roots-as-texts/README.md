# Parts of the assembled files: tiles, split roots and tests, as Lean texts

16,410 files of the proof were put together from compiled files, their parts (folder assembled-files). This folder covers 66,705 of these parts. The parts of the large roots that are cut into pieces, `WT1L.FQ.RtD`, `RtP<number>`, `KtD` and `KtP<number>`, are written by the program of the folder trees-and-certificates-over-face-cells. None of these names is in the list of the 152,435,735 files of the proof, because the kernel read them inside of the assembled files; whoever wants to make an assembled file again needs them. (263 more parts, `WT1L.FQ.RG`, are written by the program of the folder roots-over-parts-of-regions.)

| names | files | what a file says |
|---|---|---|
| `WT1L.F.PT.*` | 127 | a part of a cell of the masses with a list of single roots and of pairs: at all masses of the part there is, for each single root, a solution of its class and branch whose block lies in the set of the root and has the separation data of the list (hR), with checks of the boxes (hSB); and theorem `tile_kill`: once the set of each root has its kill facts (KillFacts, see `WT1L.F.PK`), the whole part has them |
| `WT1L.F.PK.*` | 127 | the same part: every block in the set of a root, or in the set of its negatives, is dead (RCLOC.BlockDead) or lies in one of the sets of a list (KillFacts) |
| `WT1L.F.(PJ\|PW\|PKS).*` | 3 | what belongs to a whole cell that is cut into parts: PJ joins the parts along the cutting tree, PW holds the roots that are used on the whole cell, PKS their kill facts |
| `WT1L.F.TP.*` | 7,322 | the tests of the groups of one tile (gchk1) on one subtree of its boxes, a kernel check |
| `WT1L.F.(TD\|TR).*` | 66 | data of one tile: separation data of its single roots, box and patterns of its groups (TD), and the same rows as whole numbers (TR) |
| `WT1L.F.(T\|TK).*` | 1,447 | one tile of a cell (cell, class, branch): its roots exist over the cell with their separation (T); what stays open at each of its roots lies in the sets of a list (TK) |
| `WT1L.F.TC.*` | 936 | the sets that some parts of a tile leave open lie in KW .one or KW .two, one row for each set (c0, c1, ..) |
| `WT1L.F.(B\|BR\|CC\|RC).*` | 593 | a whole cell and class: one root in every branch (B, BR: BranchRoots3P), the tiles cover the cell and what they leave open (CC), and these open sets are closed in both windows (RC) |
| `WT1L.F.(X\|XG\|XGP).*` | 21,391 | a root found in the first family of charts, counted in the new family: a kernel check places abs(a2)^2 against a threshold (xb), so that the root has the class and branch that the tile needs (root); XGP holds single kernel steps of such a check |
| `WDL1.F.KzG.*` | 25,093 | a check of the size beside the tests of some roots of one pair: which leaves stay open after both |
| `WDL1.PT.*` | 9,600 | tests of one root at the points of its leaves (LeafPtC), with certificates of their own (okP) |

* `texts.list.zst`: the names, one a line. The texts lie in packs beside this folder (`TEXTS.tsv.zst` there: module, SHA-256, pack).
* The texts are as they were compiled. They were written by programs from tables of many runs; the texts hold all numbers, so neither the programs nor the tables are needed. Sorted by name they fold up well: the packs, 20.2 GB plain and 1,348 MB packed, also hold the 27,264 parts of large roots that the program writes.
* The comment at the head of a text names the program that wrote it; it is stored in the compiled file and stays as it is.

Words: a *cell* is a box of the masses (rho2, rho3, tau), a *root* one solution of the equations followed over a cell, a *block* its distances and mass ratios, *dead* a block for which its relations, a real mass ratio bm5 / bm1 and r5 > 0 contradict each other (`RCLOC.BlockDead`), a *tile* the roots of one cell, class and branch together, a *chart* one way to write the equations near a border.

The texts were compiled with Lean 4.35.0.
