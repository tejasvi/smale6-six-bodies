# Tiles, split roots and charts, as Lean texts

32,846 Lean files of the packages `WT1L` and `WDL1` that have no program here: the tiles that put single roots together over a cell of the masses, and the charts. The other files of these packages stand in the folders of their families (`WT1L.FQ.RG`: roots-over-parts-of-regions). The parts of the large roots that are cut into pieces, `WT1L.FQ.RtD`, `RtP<number>`, `KtD` and `KtP<number>`, are written by the program of the folder trees-and-certificates-over-face-cells.

| names | files | what a file says |
|---|---|---|
| `WT1L.F.PT.*` | 13,403 | a part of a cell of the masses with a list of single roots and of pairs: at all masses of the part there is, for each single root, a solution of its class and branch whose block lies in the set of the root and has the separation data of the list (hR), with checks of the boxes (hSB); and theorem `tile_kill`: once the set of each root has its kill facts (KillFacts, see `WT1L.F.PK`), the whole part has them |
| `WT1L.F.PK.*` | 13,403 | the same part: every block in the set of a root, or in the set of its negatives, is dead (RCLOC.BlockDead) or lies in one of the sets of a list (KillFacts) |
| `WT1L.F.(PJ\|PW\|PKS).*` | 36 | what belongs to a whole cell that is cut into parts: PJ joins the parts along the cutting tree, PW holds the roots that are used on the whole cell, PKS their kill facts |
| `WT1L.F.TP.*` | 1,538 | the tests of the groups of one tile (gchk1) on one subtree of its boxes, a kernel check |
| `WT1L.F.(TD\|TR).*` | 14 | data of one tile: separation data of its single roots, box and patterns of its groups (TD), and the same rows as whole numbers (TR) |
| `WT1L.F.(T\|TK).*` | 48 | one tile of a cell (cell, class, branch): its roots exist over the cell with their separation (T); what stays open at each of its roots lies in the sets of a list (TK) |
| `WT1L.F.TC.*` | 1,717 | the sets that some parts of a tile leave open lie in KW .one or KW .two, one row for each set (c0, c1, ..) |
| `WT1L.F.(B\|BR\|CC\|RC).*` | 25 | a whole cell and class: one root in every branch (B, BR: BranchRoots3P), the tiles cover the cell and what they leave open (CC), and these open sets are closed in both windows (RC) |
| `WT1L.F.(X\|XG\|XGP).*` | 841 | a root found in the first family of charts, counted in the new family: a kernel check places abs(a2)^2 against a threshold (xb), so that the root has the class and branch that the tile needs (root); XGP holds single kernel steps of such a check |
| `WT1L.FQ.KtP.*` | 32 | one piece of the tests of a large root, names without a number behind `KtP`: for each leaf of the piece a kernel check of the sign of a test expression over the whole leaf (posTc), or the leaf stands in the list of what stays open |
| `WT1L.FQ.CB.*` | 26 | the box of one cell of the masses in the coordinates of the trees |
| `WT1L.C[PX].*` | 999 | one chart of the equations with the condition of its branch by a threshold on abs(a2)^2 (CP: WT1L.MixChartP), or the threshold itself as an expression with its instances (CX: WT1L.ChartX) |
| `WDL1.PC.(Ch\|ChI\|ChR\|ChS).*` | 419 | one chart of the equations: the six equations and what is checked with them (Ch), the proof that a zero gives a solution of the rows (ChR), its instance with the branches (ChI), and the distances that separate roots as quotients (ChS) |
| `WDL1.Gen.*` | 1 | the cover of the masses in the window WcDiagP 12 60 12 by the 456 cells: a tree of 983 nodes whose leaves are cells (Cover5U) |
| `WDL1.F.(KtL\|KzL\|KzB).*` | 344 | checks of all leaves of one certificate file at once: a sign for the kill (KtL), the size lemma of a band chart (KzL), and one root of a band chart with its closed set of sizes (KzB) |

* `texts.list.zst`: the names, one a line. The texts lie in packs beside this folder (`TEXTS.tsv.zst` there: module, SHA-256, pack).
* The texts are as they were compiled. They were written by programs from tables of many runs; the texts hold all numbers, so neither the programs nor the tables are needed. Sorted by name they fold up well: the packs, 20.4 GB plain and 863 MB packed, also hold the 32,738 parts of large roots that the program writes.
* The comment at the head of a text names the program that wrote it; it is stored in the compiled file and stays as it is.

Words: a *cell* is a box of the masses (rho2, rho3, tau), a *root* one solution of the equations followed over a cell, a *block* its distances and mass ratios, *dead* a block for which its relations, a real mass ratio bm5 / bm1 and r5 > 0 contradict each other (`RCLOC.BlockDead`), a *tile* the roots of one cell, class and branch together, a *chart* one way to write the equations near a border.

The texts were compiled with Lean 4.35.0.
