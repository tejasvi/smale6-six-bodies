# Light cells of the core: their solutions counted and joined, as texts

32,508 modules of input 3 (names that begin with `LCJ.`) whose Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. The few modules of the same package that were written by hand stand in the library
and are not in this list.

## What such a file says

A cell is a small box for two masses and one distance. The files follow 120 solutions of the equations over it. For each cell
they hold the constants of the cell and a cut tree with its leaves (`T4`, `V4`, `B4`, `W4`), the records of the 120 solutions
(`D4`), the test of the leaves (`S4`: records of total weight 120, of which at most four can drop out, every box holds the leaf, every two are
apart), the test that every record fits its certificate (`O4`, `L4`, `K4`), and the end (`P4`): at every place of the cell `a3 = - a2`, or there are
solutions of enough total weight, every two different.
The tests are computed in Lean's kernel (`decide +kernel`) on the numbers that stand in the files.
They are used by the closings of the light cells and through them by `CoreTopFinalV41`.

## Why texts and not a program

About twenty editions of one writer printed them within two days (repairs of single cells, other cuts, blocks of leaves). What the
writer read, tables of certificates and cut trees, lies scattered over several runs. The texts hold every number that Lean checks, and
they are small when they are packed side by side.

## Size

Packed side by side (sorted by name, zstd with a long window) the 32,508 texts take 699 MB, 21.5 KB a file; plain they are 6.4 GB, 195 KB a file. The largest part are the records of the solutions (`D4`).

## Versions and options

Lean 4.35.0 with the Mathlib of this release. Options of the command line: `-j 1 -DElab.async=false`. Lean reads nothing but the
imported files while it compiles such a file, and starts no program.

## Heads

The stored heads (`/-! .. -/`) name the writer, its maker and the day, nothing else; they stay as they are, so every text has the sum
of the list of sources.
