# corner-chart-certificates-as-texts

8,727 modules whose Lean texts go out as they are, in place of a program. `texts.list` has all names, `names/` the same names by kind, one list for each line of `MAP.tsv`; the last field there says what such a file proves.

They hold finished certificates: every number that Lean checks stands in the texts. The programs that searched them read results which are no longer together, so the texts are the shorter and safer way.

**Size.** All together about .55 GB packed (measured: 8,615 texts in one pack, 506 MB; the 172 files of the pole corner are 6.7 MB plain). The largest kind are the 6,140 leaf files of the chart at the corner point, about 210 KB each, with 64 leaves; 2,040 short files join them.

**Compiling.** One thread for each file; Lean reads and starts nothing else while it does so. 542 further modules of the same packages stand in the common library, and the modules of `C143CORNR` that belong to input 33 in other folders; both are not listed here.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 8,727 files 534 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
