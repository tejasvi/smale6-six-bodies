# The classes of diagrams in the files, and the diagrams of Chang and Chen

The files count the two-colored diagrams on six bodies by *classes* 0 to 190. The literature uses the numbers 1 to 117
of K.-M. Chang and K.-C. Chen, arXiv:2303.02853, Figures 3 to 6. The tables in this folder translate one into the
other.

| file | content |
|---|---|
| `CLASSES.tsv` | one line for each of the 191 classes: strokes and circles, the published number or "none", a renaming of the bodies and colors that carries the class into the published drawing, the number of such renamings, the number of labelled diagrams, the number of cells, and for a class without a number the published rule that excludes it |
| `PUBLISHED_DIAGRAMS.tsv` | the 117 diagrams of Chang and Chen, strokes and circles, in their names 1 to 6 of the bodies |
| `CELLS.tsv` | the 23 cells of the diagrams 29, 47, 66 and 88 that the texts here name by number: name in the files, the two trees in the bodies of the files and of the paper, and where the cell is treated |
| `DIAGRAM_THEOREM.txt` | the theorem of the formal proof on these classes: exactly 82,712 labelled diagrams satisfy the rules, and up to the names of the bodies and the exchange of the colors they are the 191 classes; its statement with every definition, as Lean prints it |
| `check.py` | compares the first two tables with the list of classes as Lean printed it (Python, standard library, about a second) |

## Classes

A class is a two-colored diagram up to the names of the bodies and the exchange of the two colors z and w. Class k is
entry k of the list `L6CheckK.F1.classes6L`; its printed definition is in `../inputs/INPUT_21_c127c1.txt`. An entry
has the form `({ e, zc, wc }, n)`. The number `e` has two bits for each pair of bodies a < b, at the place 2 (b (b -
1) / 2 + a): 0 no stroke, 1 a z-stroke, 2 a w-stroke, 3 both. Bit k of `zc` (of `wc`) says that body k is z-circled
(w-circled). The number `n` counts the labelled diagrams of the class; together they are 82,712.

117 of the 191 classes are the 117 diagrams of Chang and Chen, one to one. The other 74 are not on their list: each
breaks at least one of their matrix rules (Theorems 3.3 to 3.8 there) or a rule on triangles of Albouy and Kaloshin
(Rule 2e in their paper on five bodies). The enumeration in the proof uses fewer rules and so keeps these classes. Two
of them, 16 and 126, have cells; the other 72 have none.

## Bodies

The files count the bodies 0 to 5. The paper names them so that the cluster of four bodies is always {1, 2, 3, 4}, and
a body that belongs to both clusters is body 4. For the diagrams 88, 94 and 98 these are the published names; for 29
and 66 they are not.

| diagram | class | bodies 0 1 2 3 4 5 of the files are in Chang and Chen | and in the paper | colors of the files against the published drawing |
|---|---|---|---|---|
| 94 | 147 | 5 1 2 3 6 4 | 5 1 2 3 6 4 | exchanged |
| 88 | 127 | 5 1 2 3 4 6 | 5 1 2 3 4 6 | exchanged |
| 98 | 133 | 4 1 2 3 5 6 | 4 1 2 3 5 6 | exchanged |
| 29 | 146 | 4 1 2 3 5 6 | 5 1 2 3 6 4 | exchanged |
| 66 | 143 | 1 3 4 5 2 6 | 5 1 2 3 6 4 | the same |

An exchange of the two colors changes nothing in the theory.

## Cells

A cell is a class together with two rooted trees and a list. The first tree says which of the seven numbers 0, z_0,
..., z_5 lie closer to one another than to the rest at leading order: each node is given as the set of the points
below it, with O for 0, so `045O` stands for z_0, z_4, z_5 and 0. The second tree says the same for w. The list says
for every equation which of its terms have the lowest order. The orders of all z_kl, w_kl and r_kl at an end lie in
exactly one cell. The table of the proof has 91,273 cells, in 69 of the 191 classes; [`cells`](../cells) lists them
all. A cell is named by its number in its class, the column `cell` there; the theorem names `ec_146_41` and the like
use the same number. Names like `c146_N50_1` mean the same cell: class 146, unit N50 of the table, place 1 in the
unit.

## Check

```
python3 dictionary/check.py
```

The program compares every class with every published diagram under all 720 renamings of the bodies and the exchange
of the colors. It ends with `ALL RIGHT`.
