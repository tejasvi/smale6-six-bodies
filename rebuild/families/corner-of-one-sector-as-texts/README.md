# The corner of one sector of the edge of a face: as texts

505 Lean texts, about 44 MB plain, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states.

**What they are for.** On the edge of a face two of the three parameters of a tube go to zero together, and there the ordinary certificates end: the six equations keep their solution, but its coordinates grow or shrink with powers of the parameters. The files prove, for twenty sides of tubes of one sector, that the piece of the tube at this corner is closed: no end of a curve of solutions with positive masses has its block there, for all end masses m0, m4 with 19 m0 <= m4, but for the ends of the kind MonoAt, which other files treat. The predicate is `RLF1.LeafCloseDXrG 0 ..`, as in the folder `face-sides-half-plane`, whose README says what it leaves out. Every one of these theorems has two premises, both defined in the package `TJQ6`, which uses the theorems: `HLoc`, the solutions of the tube lie inside its inner radii, and `HRow`, the first equation of the chart gives the first equation in the original unknowns.

**How.** New coordinates are put in, three changes of variables (powers of the two small parameters) that together cover the corner. In each of them the piece is a box again; it is halved until every small box is closed by one test in whole numbers that Lean's kernel evaluates. So the files of one side are: what "closed" means and the steps that lead to it (`KD`), the piece and the three changes of variables (`KX`), the tests of the small boxes (`KP`, several boxes a file), the three trees (`KT`), and the statement about the corner (`KZ`).

The files are given as texts: together they are small. They stand on the hand-written modules `Q6J.WinV1`, `RayV1`, `LabV1`, `LeafTV1`, `PieceKJV1` and `GlueV1`, which belong to the library.

Field 5 of the map: most of these files were compiled with `--threads=2` and no other option; for some of them this is not known.
