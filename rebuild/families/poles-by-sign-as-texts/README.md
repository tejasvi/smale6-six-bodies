# Roots beside a pole, searched by sign: tree tests, as texts

18,574 modules of input 3, in three groups of names: `DSgnT<n>SF<n>W`, `DSgnS<n>E<n>W`, `DSgnT<n>RF<n>W`. Their Lean texts go out as they are, in place of a
program. `texts.list` has all names, one a line, sorted. None of them stands in the common library.

## What such a file says

A certificate describes one root of the equations over one box of parameters. Beside a pole of the chart a root is excluded by a tree: the box is halved
until a simple test holds on every piece. For a root with the name R there are

| name | what it holds |
|---|---|
| `R_L` | a definition: the packed polynomials of the root and their errors, a long list of integers |
| `R_0`, `R_1`, .. | kernel checks of parts of the tree (`decide +kernel`) |
| `R` | the check of the whole tree, put together from its parts |

The certificate files of the same family (names with `WX` and `D` in place of `W`) read `R` and state that the lifts of the root are excluded over the whole box.

## What "excluded" means

The statement is `RG.RestBoxKillAll B` for a set B of points: for all positive masses there is no end of a curve of solutions (type
`UnscaledCell147CurveEnd`) whose point lies in B, apart from ends in three classes that are treated elsewhere (`CBG1.AnyIso`, `Rc0cR1.MonoACond`,
`RG.EqCubesAt`) and ends that miss one of the further conditions in `GBR9.Red9At`. Here B is the set of points that belong to one lift of the root over
its whole box. The fifth coordinate of a point is the ratio m4/m0 of two masses.

## Why texts and not a program

They were printed from the results of a search over trees, wave by wave. The texts hold every number that Lean checks. All of them together take 1.45 GB plain and
.43 GB packed.
The long lists in the files `R_L` are not a matter of search: the program of the folder `certificates-with-packed-numbers` computes such lists from the
record of the certificate, digit for digit.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. Seconds to some minutes a file, 3 to 12 GB of memory.
A file reads nothing but the modules that it imports: the library and the other files of its own root.

## Stored heads

The head comment of a file (`/-! .. -/`) names the program that wrote it and the short name of its maker; it is part of the compiled file and stays as it is.
