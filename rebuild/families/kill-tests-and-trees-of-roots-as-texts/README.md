# Kill tests and trees of roots in face charts, small links near folds, and four small packages, as texts

183,043 modules whose Lean texts go out as they are, in place of a program: 181,402 of the package `C143L1` (input 3), 553 of `C143L2` (input 20),
736 of `R0CT` and 70 of `C1L5` (input 3), 150 of `LBHCFW` and 132 of `LBHCG8` (input 33).
`texts.list.zst` has all names, one a line, sorted; `MAP.tsv` has the kinds with their numbers and one sentence for each; `names/` holds the one list
that no pattern describes. The definitions and general theorems of these packages stand in the library. The largest kind of `C143L1`, the leaf files
`C143L1.E4.L..` with the certificates themselves, has a folder of its own, `leaves-of-face-charts-from-box-and-root`, and so have the large
files of `C143L2`, `links-between-boxes-of-masses-from-rough-starts`.

## What such a file says

* `C143L1`: a chart describes configurations near a double collision by six equations in six unknowns over boxes of three parameters. A root of the chart
  is one branch of its solutions; a tree of cuts divides the box of parameters into leaves with one certified zero each. `E4.LK` files say that the kill quantity of the chart has a positive
  real part on such leaves, and then a quotient of two masses is not real there. `E4.Rt` files put the leaves of a root together: over every point of the cell the root exists,
  in its rectangle. `E4.RK`, `E4.PK` and `E4.PR` draw the kill for whole roots from the leaves, also for the mirror image by the partner relation. `W.T` files put 120 separated roots together to one tile of the cover.
* `C143L2`: `BoxCertified` says that a list of tubes holds every nondegenerate zero at each point of a box of masses, and that, for every `m5 > 0`, the determinant `kDetM3` is not zero at the solutions over the box whose two numbers p2 and p3 have different cubes and are not both real. These files are links from box to box near a
  fold, where the solutions are covered by unions of tubes: the decoded pieces as data, certificates of a mass point with larger radii, and the step from one box to the next.
* `R0CT`, `C1L5`: parts of tubes round a collapse. `LBHCFW`, `LBHCG8`: strips and parts of tubes with the chains of boxes that tie them to their neighbours.

The proofs are computations in Lean's kernel (`decide +kernel`) on the numbers that stand in the files.

## Why texts and not a program

Packed side by side the files are short, 6 KB each on the average, shorter than the records of the searches from which they were printed.

## Size and packs

Sorted by name, with a long window: three packs, `part_00.tar.zst` to `part_02.tar.zst`, together 1.02 GB; plain the texts have 8.6 GB. `TEXTS.tsv.zst` beside the packs has module, SHA-256 of the text as it stands in the pack, and the pack.

## Versions and options

Lean 4.35.0 with the Mathlib of this release. The options of the command line stand in `MAP.tsv`; where the note of the run does not name them for every file there is a question mark (the
large texts set `Elab.async` themselves). Lean reads nothing but the imported files while it compiles such a file, and starts no program.

## Heads

The stored heads (`/-! .. -/`) name the program that printed the file; they stay as they are, so every text has the sum of the list of sources.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 183,043 files 182,307 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
