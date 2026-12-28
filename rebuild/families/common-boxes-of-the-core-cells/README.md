# Common boxes of the core cells

A program with its tables. It writes 489,991 Lean files, `P1CG.*`: 405 packages, one for each special root of a core cell. They stand below `CoreTopFinalV41`.

## What a package says

Over a small box of the three parameters (the masses rho2, rho3 and s, where s^3 is the light mass) a quartic equation has a root in a given rectangle (the special root), and where it is the only one there, every point over it lies in a set that is dealt with: an end of a curve of configurations with its point in this set has the property that the proof asks for (`HREST.Light.LeafKill`, `RG.RestBoxKillAll`). Below, such a point is called excluded.

The pairs of the root's coordinate p and of s run over a region. It is covered by common boxes: every point lies in one of them, or it belongs to other masses or to another root (`Cov`). Over a common box the certified solutions of the package lie in rectangles that are pairwise apart, and their weights add up to 120, the largest number of solutions there can be; a group of solutions may lose as many as the curve through the box allows (`G`). So no further solution is left. Each certified solution is excluded by itself (`Good`). `Cell` puts this together, with the solutions and groups as hypotheses; `Top` is the same without a hypothesis. `Data` and `DataP` hold the definitions.

## Two ways of writing

* The files `G` (307,190, 75 to 76 GB of text) are calculated, all but 1,152 of one package that was proved in several pieces. A test needs, for every member of a box, two enclosures (`D`), and a tree of cuts that leaves few pairs to compare (`S`). Both follow from the numbers in `Data` by whole-number arithmetic: `program/boxes.py`, `program/common_boxes.py`. Only one thing is a choice of the search and is stored: which solutions and groups belong to a box (`data/common-boxes.book.zst`).
* All other files (183,953) are printed from `data/*.book.zst`: the finished texts, with their long integers taken apart into the numbers they consist of (`program/packed.py`, `program/book.py`).

`data/index.tsv.zst` gives for every module its place and the SHA-256 of its text. The program compares every text with it before it is written. In 8 of the 75 blocks of `data/data.book.zst` the packed numbers stand under a mask, because plain they happened to spell words that a search for names and addresses reports.

## How to call it

    bash make.sh P1CG.Cm9_m5_22_b0.G5 out          one file, about a second, most of it for the index
    bash make.sh @names.txt out 8                  every module of a list, 8 processes
    bash make.sh all out 64                        all of them: 84.6 GB of text

Python 3.8 or newer with its standard library, and `zstd`. The program reads nothing outside this folder (`INPUTS.tsv`: none). Whole numbers only, so the bytes are the same on every machine.

`program/make_data.py` and `program/make_sets.py` show how the tables were made out of the finished texts; a reader does not need them.

## Same bytes

All 489,991 texts were made again and have the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
