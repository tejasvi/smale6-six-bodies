# Roots beside a pole: the light certificates and their trees, as texts

99,862 modules of input 3. Their Lean texts go out as they are, in place of a program. `texts.list` has all names, one a line, sorted; `names/` has them
by kind. None of them stands in the common library. The large certificates of the same waves and most lists of long numbers come from the program in the
folder `certificates-with-packed-numbers`.

## What such a file says

A certificate describes one root of the equations over one box of three parameters. A root has two lifts, A and B. Beside a pole of the chart a lift is
excluded by a tree: the box is halved until one simple test holds on every piece. Lean's kernel computes the tests on numbers that stand in the file
(`decide +kernel`).

| list in `names/` | files | packages | what they hold |
|---|---|---|---|
| `trees` | 62,611 | `PCHY`, `PCJY`, `PCDY`, `PCLR`, `PCVR`, `PCAR`, `PCIR`, `PCFY`, `PCUR`, `PCUY`, `PCWR`, `PCTR`, `PCTY`, `PCXR`, `PCLS`, `PCSR`, `PCHR`, `PCQR`, `PCJE` | the tree of one root R: `R_0`, `R_1`, .. are kernel checks of parts of it, `R` puts them together to the check of the whole tree |
| `lists` | 1,874 | `PCHY`, `PCJY`, `PCLS` | `R_L`: the packed polynomials of the root R with their errors, a list of integers |
| `smooth` | 14,353 | `PCPZ`, `PCPY`, `PCPX`, `PCPW`, `PCPS`, `PCPO` | the certificates of one box, closed whole by a form of the equations that is smooth at the pole: both lifts |
| `pieces` | 16,900 | `PCOYM`, `PCOYB`, `PCOYF`, `PCOYK`, `PCOYX`, `PCOYU`, `PCOYH`, `PCOYW` | one certificate whose box is cut into pieces by the signs of its parameters: the check of a wider certificate, the pieces, and the file that puts them together |
| `signs` | 1,946 | `C127EBK` | the certificates of one box whose lifts are excluded by the sign of a mass |
| `closings` | 2,178 | `PCLC`, `PCAC`, `PCUD`, `PCVF`, `PCIC..`, `PCJC..`, `PCHC..`, `PCDE..`, `PCFC..`, `PCYC..`, `PCWE..`, `PCVE..`, `PCTC..`, `PCXC..`, `PCOC..` and ten short ones | the closing files: for every certificate of one box the statement that its lifts are excluded over the whole box, read from the trees of the packages above |

## What "excluded" means

The statement is `RG.RestBoxKillAll B` for a set B of points: for all positive masses there is no end of a curve of solutions (type
`UnscaledCell147CurveEnd`) whose point lies in B, apart from ends in three classes that are treated elsewhere (`CBG1.AnyIso`, `Rc0cR1.MonoACond`,
`RG.EqCubesAt`) and ends that miss one of the further conditions in `GBR9.Red9At`. Here B is the set of points that belong to one lift of the root over
its whole box. The fifth coordinate of a point is the ratio m4/m0 of two masses; most files treat it from 1/19 on.

The closing files are used by the covers of the core cells (`HVRKM.CoreKill`), and through them by `CoreTopFinalV41`.

## Why texts and not a program

They were printed from the results of searches over trees, wave by wave, by a dozen versions of three printing programs. The texts hold every number
that Lean checks, and they fold up well: 4.3 GB plain are .47 GB packed. The 1,874 lists are .9 GB plain and .4 GB packed; they follow from the records
of their certificates like the other lists, but these records are not at hand.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. Seconds to twenty minutes a file, 2 to 14 GB of memory.
A file reads nothing but the modules that it imports: the library, the certificate modules, and the other files of its own root.

## Stored heads

The head comment of a file (`/-! .. -/`) names the program that wrote it and the short name of its maker. It is part of the compiled file and stays as it is.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 99,862 files 82,962 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
