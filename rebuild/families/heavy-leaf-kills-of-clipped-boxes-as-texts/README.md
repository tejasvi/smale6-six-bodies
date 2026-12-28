# Heavy leaf kills of clipped boxes: as texts

These are texts, not a program: 13,656 Lean files of input 3, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what such a file states.

## What a file says

The names are `C14BRPHC.<kind>.L<record>R<part>`. There are 2,793 records in four kinds: `C14NBU` (5,536 files), `C14NR` (3,270), `C14NRU` (3,072) and `C14NF` (1,778). A file holds some rows of one record. A row is one small clipped box (the first comment of the file says: clipped hull box) with its scales and a table of integers. The kernel evaluates the integer test of the row. The theorem of the row, `leaf_<n>`, says `HvLeafKill` for the set of the row, for all values of two parameters in a stated range: every point of the heavy edge box that has the signs of the class "Mono" (`GaugeMonoR`) and whose block lies in the set lies in some killed set, that is, a set with `RestBoxKillAll`.

The file `C14BRPA.<kind>.L<record>` joins the parts of a record to one theorem, `leafKill`. These files stand below `HREST.ClosedAllV1`.

## Where the numbers come from

One program printed the files out of the lines of a table of records. The numbers are integers; nothing about how the boxes were found enters the proof. The texts are small, so they go out as they are.

## Size

3.4 GB plain and .09 GB packed in all (sorted by name, long window), so 250 KB plain and 6.6 KB packed a file on the average; the largest file has 4.4 MB. All 13,656 texts were held against the list and read back out of the pack.

## Heads

The first comment of a file names the program and its maker. It is part of the compiled file and stays as it is.

## Compiling

Lean 4.35.0. The options were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file.
