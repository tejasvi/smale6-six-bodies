# The last hard lifts of the core, as texts

41,619 modules of input 3: all names that begin with `PHNW` and a number (366 packages). Their Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. None of them stands in the common library.

## What such a file says

A certificate describes one root over one box of parameters; a root has two lifts, A and B. For the lifts that no simpler test could exclude, these
files cut the box into places, and each place into the leaves of a tree. The last theorem of a whole lift is `kill : RG.RestBoxKillAll ..`:
the lift is excluded over the whole box. A small lift is one file. A large one is cut:

| name | what it holds |
|---|---|
| `E0001` | a whole lift in one file |
| `E0001a`, `E0001b`, .. | some of its places |
| `E0001ad0`, `E0001ae00` | definitions and environments of such a part |
| `E0001aq01`, .. | some of its kernel checks |
| `E0001j` | the join: puts the parts together and states `kill` |

The proofs are computations in Lean's kernel (`decide +kernel`) on the numbers in the file. `hcW_..` in a file is the check of the certificate
itself, with wider radii, where the radius of the record lies at the rounding level.
The files are used by the covers of the core cells (`HVRKM.CoreKill`), and through them by `CoreTopFinalV41`.

## What "excluded" means

The statement is `RG.RestBoxKillAll B` for a set B of points: for all positive masses there is no end of a curve of solutions (type
`UnscaledCell147CurveEnd`) whose point lies in B, apart from ends in three classes that are treated elsewhere (`CBG1.AnyIso`, `Rc0cR1.MonoACond`,
`RG.EqCubesAt`) and ends that miss one of the further conditions in `GBR9.Red9At`. Here B is the set of points that belong to one lift of the root over
its whole box. The fifth coordinate of a point is the ratio m4/m0 of two masses.

## Why texts and not a program

They were printed from the results of a search over trees of boxes, run by run, by several versions of one printing program, and cut afterwards
into parts of equal weight. The texts hold every number that Lean checks, and they fold up well: 2.09 GB plain, .22 GB packed.

## Neutral head (stored head changed)

The head comment of every file (`/-! .. -/`, one line, part of the compiled file) named the printing program with the folder in which it lay. In the
texts that go out the folder is taken away and the name of the program stays: the folder in front of the name of the program is
dropped, nothing else is changed, and the number of lines is the same. So the text and the compiled file have other sums than the list says.
`neutral_sums.tsv.zst`: module, SHA-256 of the text that goes out, for all 41,619.
Checked before the change: every one of the 41,619 texts had the sum of the list.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -Dlinter.all=false -o OUT.olean FILE.lean`. From seconds to one hour a file, 3 to 12 GB of memory.
A file reads nothing but the modules that it imports: the library, the modules with the numbers of the certificates, and the other parts of its own lift.
