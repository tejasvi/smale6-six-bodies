# Gluing of cells along a surface

These are texts, not a program: 1,092 Lean files of the package `Gam2Sq1`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind holds. They stand above the files of the folder `cells-along-a-flattened-surface` and are used in input 33.

* `Gam2Sq1.SVC.<family>B<number>` and `Gam2Sq1.SVL.<family>L<number>` with the families `SV7K SV7L SV7R SV8K SV8L SV8M SV8R SV9K SV9L SV9R SV9V SVDK` (184 and 184 files): cells of the same kind as in the other folder. Families with `K`, `L` or `M` hold very small boxes laid over places where two larger boxes touch, so that both are seen to hold the same solution there. Families with `R` or `V` hold boxes whose first certificate had failed by the rounding of double precision; they were computed once more from solutions improved with 80 bit residuals.
* `Gam2Sq1.SVP.B..` (615 files): up to about a thousand boxes that fill one larger box are joined along the cuts that the search had made, one common point of two tubes for each cut. The theorem `P` (`BA2R.ZPt.Far.PieceKK`) says: the set `Z` of zeros of the system `Z10` over the masses of the larger box is closed and moves continuously, over every mass it holds exactly one solution `u` and its image `kap u` under a symmetry of the equations, and at each of them the inequality is true by which later theorems exclude it.
* `Gam2Sq1.SVP.C..` (95 files) joins such pieces to columns, `Gam2Sq1.SVP.U..` (10 files) the columns to one piece over the whole box.
* `Gam2Sq1.SVF.Wedge7`, `Wedge8`, `Wedge9`, `WedgeD`: the same piece in the masses themselves. `mem` names the masses: `m1 <= m2 <= m3`, `15 m3 <= 16 m2`, `m2^2 m3 >= 35 m1^3`, `m2 <= (251/125)^2 m1` and the range of `m1` and `m3`; `inv` says the same of the piece over them (closed, continuous, one solution and its image over every mass), `kil` is `BOXKIT1.Kill6`, the six statements that exclude the piece, its two rotations and the mirror images of all three; `k` runs over the twelve copies of the piece.

In the names the digit 7, 8, 9 stands for one of three solutions, `D` for the third of them at smaller masses.

## Why texts and no program

The joining files are written by a program that repeats to the byte, but it needs the cut trees and the lists of small boxes, and these were not kept. The texts are few.

## Compiling

`--threads=1 -DElab.async=false --tstack=1048576`. The files import those of the other folder, so these come first. A joining file of a thousand boxes takes about a quarter of an hour, most of them one to two minutes. Lean reads and starts nothing else while it compiles them.
