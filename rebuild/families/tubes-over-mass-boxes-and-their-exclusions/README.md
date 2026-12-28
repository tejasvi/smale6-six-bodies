# Tubes over boxes of masses, and what they exclude

These are texts, not a program: 30,344 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list.zst` names them, `MAP.tsv` says what each kind of file states. They stand in input 33, below the theorem of the module `D3ASM1.LastThmR23`.

## What the files say

The equations are those of a central configuration of four bodies. The unknowns are ten complex numbers, the parameters three masses (the fourth is 1). A solution is followed over a region of masses.

* A **tube** is a neighbourhood of one solution over one box of masses. The certificate files that prove the tubes (10,277 files) are written by a program and stand in the folder `certificates-of-tubes-over-mass-boxes`; over every mass of the box there is exactly one solution in the tube.
* **Exclusion files** say for such tubes that no exceptional configuration has its point in the tube or in one of its five images under the symmetries of the equations (rotation by a third root of unity, mirror). The name of the statement is `Kill6`. The kernel computes one of three tests with whole numbers, on the whole tube or on pieces of it.
* **Tree files** join the tubes. The root box of a solution is halved until every part has a certified tube. For one solution there are a region of masses (`..Reg`), a chart (`..Ch`), the start of the tree (`..Fr`), its subtrees (`..P`) and the closing file (`..T`): over every mass of the region there is exactly one solution in the joined tube, and the tube is excluded.

The first part of a name is the region of masses, the second one solution: `P1C3G.S000.C0000` is the first certificate file of the solution `S000` (in the other folder), `P1C3G.S000.K0000` its exclusions, `P1C3G.S000.RT0000` the closing file.

| package | files here | exclusion files | tree files |
|---|---|---|---|
| `P1C3G` | 21,244 | 5,203 | 16,041 |
| `S0P648L` | 4,813 | 1,878 | 2,935 |
| `E1H7S2F` | 3,620 | 407 | 3,213 |
| `RK9BTR` | 384 | 384 | |
| `GLUEFIN1BD`, `GLUEFIN1ZK` | 165 | 165 | |
| `SXE142113cc00` and 117 others | 118 | 118 | |

## Size

Estimated from samples: about .2 GB for all of them, packed with zstd; the 118 files `SXE..`, long lists of numbers, take a good part of it.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## How they were written

By a chain of programs: one follows a solution over a box, halves the box where the test fails, and records the numbers of each tube; one searches the exclusion of each tube; one joins the tubes along the tree. The numbers stand in the files themselves.
