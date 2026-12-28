# Short files of twenty-three kinds

These are texts, not a program: 399,651 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them (one module name a line, sorted), `MAP.tsv` has one line for each kind: the pattern of its names, how many there are, the theorem above them, and one sentence what such a file says.

## What they say, in two groups

* 161,825 files of 7 kinds: the kernel computes a test on the numbers of the file, and the answer is yes.
* 237,826 files of 16 kinds state something for a box, a cover or a piece; the sentence stands in `MAP.tsv`.

## Size

The texts together take about 2.4 GB packed. Their compiled files take 18 KB each in the mean, packed.

## What Lean reads while it compiles such a file

The imported modules and nothing else. All texts of this folder were searched for names of files and for the words with which Lean reads a file or starts a program (`natfile%`, `include_str`, `IO.FS`, `IO.Process` and their like); none has one.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 399,651 files 356,075 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of these lines other folders give a part of the files now, and what stays here, 6,109 files, says something else, in whole or in part (25 to 45 files of each, or all where there are fewer, were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `K18P2`, `P2CMA` | 3,453, 2,656 | the valid tubes over one box (`TubeCell`; `Rc..`); one bound for all zeros over it (`CellHRRealW`; `Hc..`); the passage from one cell to the next at a common point (`TEdgeOKC`); in a smaller part cells with their pieces and a bound outside of them (`EscCell`), and cells with trees of sheets and folds, tested (`MixCell`) |
