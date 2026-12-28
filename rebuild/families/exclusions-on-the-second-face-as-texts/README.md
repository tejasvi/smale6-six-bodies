# Exclusions on the second face, as texts

37,839 Lean files in 9 families, all names in `texts.list`. They were printed by programs that search their certificates. Those programs are not in this folder; the files go out as they are.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `HFR2` | 11,058 | 208 | bounds of one certified solution over small boxes, and the exclusions that follow from them in the heavy range, for points of the sign class Mono (some sixteen solutions in a file) |
| `F2H1` | 9,063 | 194 | exclusion of one certified solution over a box near the face of the heavy range, mostly for points of the sign class Mono, from a tree of finished pieces |
| `HFEA` | 6,459 | 434 | certified solutions over small boxes as shared constants, with their checks, and the exclusions that use them |
| `F2RS` | 2,651 | 226 | exclusion by a condition on the real part, near the face of the heavy range and for points of the sign class Mono, for solutions whose equations were scaled row by row |
| `F50H1` | 2,336 | 194 | cells beside a fold: a certified pair of neighbouring solutions over a box |
| `F2REB` | 2,302 | 869 | exclusions on one face of the parameter region for solutions in turned coordinates |
| `F2H2` | 2,162 | 194 | exclusions on narrow strips near the face of the heavy range, by the uniqueness of the solution in its cell |
| `F2H3` | 1,422 | 194 | exclusions of the cells that were left, near the face of the heavy range and for points of the sign class Mono, with a sharper first test |
| `F2REH2` | 386 | 2332 | exclusions on one face for solutions in turned coordinates, second part |

## Size

540 neighbouring files, sixty of each family, were taken out and measured: 0.68 GB plain, 0.11 GB packed. All 37,839 texts are 33 GB plain and 5.6 GB packed, in six packs; the compiled files of all nine families pack to 11.5 GB.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which theorem of the finished proof uses the files, and by way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment; it names at most the program that printed the text and the table that it read.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 37,839 files 13,394 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
