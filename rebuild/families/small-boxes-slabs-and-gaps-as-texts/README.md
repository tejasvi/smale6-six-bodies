# Small boxes of the face curve, slabs, gaps and corner cells: as texts

108,743 modules whose Lean texts go out as they are, in place of a program. `texts.list` has all names; `MAP.tsv` says for each
kind by whom it is used and what such a file proves.

They were written by programs that read the results of searches (boxes, rectangles of roots, trees of boxes, covers). Those results
stand in the texts themselves, number by number, and the texts of a kind are small and fold up well, so the texts take less room than
the programs with their tables would. 94 further modules of the same names stand in the common library and are not listed here.

## The word excluded

A point is excluded when it lies in a set for which `RG.RestBoxKillAll` holds: every end of a curve of solutions whose gauge point lies
in the set is closed, apart from three kinds of ends that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). Closed
means `GBR9.Red9At`, an implication that ends in `False`: with positive masses and the further properties that its premises list, there
is no such end.

## Size

Measured in the packs that exist (texts of the same kinds, mixed with some others, zstd):

| kind | files measured | packed |
|---|---|---|
| `FCJ` | 83,632 | .30 GB |
| `RCH4B` | 14,721 of 22,354 | .21 GB |
| `P4GP` | 2,681 of 2,681 | .013 GB |
| `CSL0T`, `CSL0E` and their sisters | 4,862 | .14 GB |

`GAPJ` was measured only among other small files (6,008 texts, .08 GB together), `P77XB2C` (653 files) not at all. All together
below 1 GB.

## Compiling

Lean 4.35.0. The options stand in `MAP.tsv`; a question mark means that they were not compared file by file. While Lean compiles
these files it reads no data file and starts no program.
