# Single files of many packages: as texts

3,501 Lean files of 12 packages that no program of this release writes and that stand in no other folder. They go out as they are. `texts.list` names them all; `MAP.tsv` gives one line for every package with 40 files or more, and one for all smaller ones; the names of each line stand in `names/`.

## The packages

| package | files | what they are |
|---|---|---|
| `GbPkD4` | 830 | for some boxes in four real coordinates (two real parameters of the chart, the real and the imaginary part of a complex number): a tree of halvings passes the test, so the equations of the chart have no solution over the box in the stated region; each box is cut into pieces, each piece is one number that codes a tree of halvings with a certificate at every leaf; the same form as in the folder slice-box-covers, with a test that knows more reasons (charts CplxPos, RNegHi, RNegInf and RPosHi; with Q6 in the name: the region |Q| at most 5/16, otherwise |Q| above 5/16) |
| `GbPkRP13b` | 642 | for some boxes in four real coordinates (two real parameters of the chart, the real and the imaginary part of a complex number): a tree of halvings passes the test, so the equations of the chart have no solution over the box in the stated region; each box is cut into pieces, each piece is one number that codes a tree of halvings with a certificate at every leaf; the same form as in the folder slice-box-covers, with a test that knows more reasons (chart RNegMid, second part) |
| `GbPkRP13a` | 634 | for some boxes in four real coordinates (two real parameters of the chart, the real and the imaginary part of a complex number): a tree of halvings passes the test, so the equations of the chart have no solution over the box in the stated region; each box is cut into pieces, each piece is one number that codes a tree of halvings with a certificate at every leaf; the same form as in the folder slice-box-covers, with a test that knows more reasons (chart RNegMid, first part) |
| `GbPkRP13c` | 568 | for some boxes in four real coordinates (two real parameters of the chart, the real and the imaginary part of a complex number): a tree of halvings passes the test, so the equations of the chart have no solution over the box in the stated region; each box is cut into pieces, each piece is one number that codes a tree of halvings with a certificate at every leaf; the same form as in the folder slice-box-covers, with a test that knows more reasons (chart RNegMid, third part) |
| `C909C1` | 333 | joins between covers: a zero at the end of one piece of a cover lies in the next piece, or leaves by a named way, for one row of a list of charts after the other; some of the files are single boxes around a point (packed numbers), on which the joins stand |
| `R147P` | 247 | paths of zeros along one mass: 74 paths in eight charts, three boxes each; over each box the kernel checks an enclosure of high order of the zero (packed numbers) and that on each of eight parts of the box the eleventh unknown, which stands for a mass, is no real number >= 0; the 25 files Prog hold the equations of a chart as a straight-line program |
| `C25C24` | 95 | the tube of solutions of one class (names AP.., BP..) put together: its two pieces, the strict interior of its boxes, and the join at its upper end to the next cover |
| `C143C10` | 78 | trees of certificates in a corner put together: tables of numbers, evaluated tests that every piece of a rectangle is covered or that two regions do not meet, and the lemmas that join them |
| `E3SQKP` | 51 | a thin cell beside a surface: over its box of three parameters the equations of the chart have exactly one solution in the stated discs (test in whole numbers on polynomials of degree three in the parameters) |
| `GBQ1ETHQ` | 12 | leaves at the far end of an edge, in the chart in which 1/r3 is a coordinate (0 included): for every box the kernel evaluates on packed numbers the test that encloses a solution or excludes one on the border of the disc |
| `GBQ1E1C` | 10 | leaves of a corner cell: for some boxes of the parameters the kernel evaluates on packed numbers the test that encloses one solution |
| `GBQ1ECQ` | 1 | leaves at the end of an edge along a given line of the parameters: for every box the kernel evaluates on packed numbers the test that encloses a solution or excludes one on the border of the disc |



## Where the numbers come from

Programs printed these files from the results of searches in floating point. Nothing about a search enters the proof: a file holds its numbers, as whole numbers or fractions, and Lean's kernel evaluates the tests on them. Other numbers that pass the same tests would do as well.

## Size

0.57 GB in 1 pack: sorted by name, `zstd -16 --long=27`, about 162.7 KB a file. Every text was held against the published list of SHA-256 sums before it was packed, and every finished pack was read once more.

## Heads

The first comment of a file names the program that printed it and its maker by short names. In 102 of the 3,501 files such a comment held a path or another word that says nothing to a reader; the word was taken out, the number of lines is the same and nothing else was changed. `MAP.tsv` says "stored head changed" there, `data/new_sums.tsv.zst` gives for each of these texts the published SHA-256 and that of the text as it goes out. Lean keeps this comment inside the compiled file, so their compiled files have our content but not the published sum. In 2,674 other files a plain comment was changed in the same way; Lean does not keep it, so their compiled files are the published ones.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file and start nothing while they compile.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 3,501 files 3,427 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
