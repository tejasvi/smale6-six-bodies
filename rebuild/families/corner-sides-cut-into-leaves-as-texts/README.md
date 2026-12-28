# Sides of boxes near a corner, cut into leaves

These are texts, not a program: 11,956 Lean files of the packages `NSTRC` (9,978) and `ANTP` (1,978), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `SGL12.EdgeLeftV43`.

## What they are about

One side of a box in the edge region of the masses, near a corner where the cube root of the chart is complex, and a tube around one solution over that side. The side is cut into pieces by a tree. Each piece either holds no real point, or it is settled by a finite check in whole numbers whose numbers are written out in the file. 319 sides: 303 in `NSTRC`, 16 in `ANTP`.

## What is stated of a leaf and of a side

The statement is `RLF1.LeafCloseDXrG 0 s k`. It speaks of the ends of curves of solutions (`UnscaledCell147CurveEnd`), for all positive masses m0, .., m5 with 19 m0 <= m4: no such end in the sign class k has its block in the set s.

* The block of an end is made of the data of the bodies 1, 2, 3 and 5. The set s holds the blocks that the solutions in the tube give over the leaf; for a side, over the whole side.
* k is one of the three mixed sign classes, here 1 or 2 (of 0, 1, 2).
* The first argument of `LeafCloseDXrG` is a number T in the condition T (m1 + m2 + m3 + m5) <= m0 + m4. It is 0 in all these files, so this condition asks nothing.
* Not covered are the ends that the definition leaves out; other files treat them: those with an isosceles symmetry (`CBG1.AnyIso`), those in the sign class Mono (`Rc0cR1.MonoACond`, `GBCore.MonoAt`), and those that lack one of the properties which stand as hypotheses in `GBR9.Red9At`.

## The files of one side

The name of a side is the name of its box with the letter A or B, for instance `SR2BC001016B`.

* `Base`: the data of the tube, the domain of the side, the step from the check of one piece to its statement;
* `ColsW`: the columns of the table of the tube;
* `P00`, `P01`, ..: some leaves each (8,463 and 1,898 files). For each leaf there are its numbers, written out, its checks, and the theorem `pc<n>`: the statement above for this leaf, under two hypotheses, `HLoc` (every solution in the tube lies within smaller radii) and `HRow` (one equation of the chart). There are 30,898 such theorems. 238 of the files of `NSTRC` hold instead the checks `ha<n>` of the pieces without a real point;
* `LitA`: the numbers of the pieces without a real point: 1,757 pieces in 138 sides of `NSTRC`; in the other sides, and in all of `ANTP`, the list is empty;
* `Side`: theorem `sideA` or `sideB`, the statement above for the whole side, put together from the leaves and the pieces without a real point, under the same two hypotheses;
* `CL.<side>`: theorem `leaf`, the same statement with both hypotheses filled in. In this form the theorem on the edge region takes a side.

The numbers of a leaf come from a search over the tree of the side; the texts were then printed by a program from templates. `ANTP` holds sixteen sides in which some pieces need a second form of the check; the files are built in the same way.

## Size

Packed 94 MB together, some 8 KB a file (all files, one behind the other in the order of their names); 45 KB a file before packing.

## While Lean compiles them

Nothing is read or started besides the imported modules. All were compiled with `--threads=1 -DElab.async=false`. They take about 161 processor hours for `NSTRC` (a minute a file on average) and 120 for `ANTP` (nearly four minutes a file).
