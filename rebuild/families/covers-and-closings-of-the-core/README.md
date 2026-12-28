# Covers and closings of the core

This folder writes 2,754,520 Lean files: the 1,377,268 covers `M1LACore.<unit>` and the 1,377,252 closings `HVRKM.CoreKill.CoreP<unit>V<number>`. They are used in input 3, below the theorem of the module `CoreTopFinalV41`. The files `HVRKM.CoreKill.Block..` and `HVRKM.CoreKill.Cell..`, which join the closings to whole cells, stand as texts in the folder core-closings-of-the-two-cluster-cells.

## What the files say

The parameters are two numbers `rho2 <= rho3` (the masses enter through them) and a size `s > 0`. Six polynomial equations in six complex unknowns belong to every place. The first contains only the unknown `a2` and has degree four in it; for a given root `a2` the others determine the remaining five unknowns. A **unit** is a handful of small boxes in `rho2`, `rho3`, `s`, for one of the four roots.

**A cover** names certified tubes from the modules `MixTMCensus..`; each of them encloses one solution over a box of the parameters. For every small box (a **leaf**) it shows that 120 of them lie apart from one another (a tube around two close solutions counts twice). The theorem `leafF` says: at every place of the leaf the given rectangle holds a root `a2`, and if it is the only one there, the solutions that belong to it all lie in the listed tubes. (A few covers treat all four roots together; their theorem is called `cellsF`.)

| part of a cover | content |
|---|---|
| `slots`, `recs`, `recsOK`, `real` | the tubes, as sets, as numbers, the test of the numbers, and the proof that the numbers belong to the sets |
| `covsOK` | some tubes cover a leaf only together: a tree of cuts shows that they do |
| `alts`, `alt` | for some tubes a finer enclosure is needed: a linear or quadratic one, or one in another chart |
| `pslots`, `precs`, `palts`, `preal`, `pal` | the same for tubes that hold two close solutions |
| `leaves` | for every leaf the box, the rectangle of `a2`, and a tree that separates the 120 tubes: at each node one number parts them into two groups |
| `lvs` | a smaller tube and rectangle for `a2` on each leaf |

Lean's kernel computes the tests (`by decide +kernel`): `ok` and `lvok`, or `uok`.

**A closing** goes through the tubes of its cover, one line each (`k_..`, and `p_..` for two close solutions), and names the theorem that rules out what lies in it: no solution there, nor its partner with the other signs, is a configuration that the final theorem has to exclude. Its theorem `B<n>_leaves` puts these lines together over all leaves of the cover.

## Why tables and not a search

The covers were found by a search over all tubes near a box, and that search changed while the core was being closed. Its result is a list of names, trees and a few whole numbers. Nearly all of a file repeats these names in another form: a cover has 565 KB on the average, what is new in it is some 1.7 KB; a closing has 151 KB and needs 85 bytes more. The tables hold only this.

* `data/index.tsv`: number of the table, number of its covers, first and last unit, number of its closings.
* `data/covers/<number>.tab.gz` (hexadecimal digits, packed with gzip): up to 1,500 covers. For each file the certificates in their order (numbers in the dictionary of the table), the groups that cover together, the facts that are used, the leaves with their trees, and the rows. The rectangle of a row is not stored: it is the tube of the row over its box, rounded outwards.
* `data/closings/<number>.tab.gz`: the closings of the same units. The certificates come from the table of the covers; for each of them the lines that occur are kept once.
* `program/table.py` reads the tables and says how they are built, `program/text.py` writes a cover, `program/closing.py` a closing, `program/make.py` finds the table of a file.

Only whole numbers and names are used, so the bytes are the same on every machine. A wrong table cannot give a wrong theorem: Lean checks everything again. 2,761 covers of another form are kept whole in the tables, and with them their closings; 207 more closings too.

## How it is called

    bash make.sh M1LACore.Bm9m13s111RP1059pL7y74j30b0g259 OUT

writes `OUT/M1LACore/Bm9m13s111RP1059pL7y74j30b0g259.lean`; with `all:` in front of a beginning of names it writes all files that begin so. It needs `python3` (3.8 or later; `PYTHON=..` names another one) with its standard library, nothing else, and reads nothing outside this folder. A file takes from a fraction of a second to some ten seconds, because the files before it in its table are read first.

## Same bytes

Every one of the 2,754,520 files was written once by this folder, with nothing but Python 3.13 and its standard library, and its SHA-256 compared with the list of Lean sources: 2,754,520 the same, none other, none missing.

The first comment of a file names the program that wrote it first, and its maker, by short names without another meaning. They stay because Lean keeps this comment inside the compiled file.

## Compiling

`lean -DElab.async=false`, Lean 4.35.0. A file needs the compiled files of its import lines and nothing else. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
