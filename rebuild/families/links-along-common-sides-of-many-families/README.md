# Links along common sides, many families

This folder writes 27,301 Lean files of 50 packages that all say the same kind of thing and use the same test (`HpH2P.CLP.EdgeLLV3`). They belong to input 35 (theorem `H2bP2FinalV1`). The folder `links-along-common-sides` holds the package `DKWELL` of the same kind.

## What the files say

The plane of the two mass parameters is covered by rectangles. Over each of them the solutions of the equations are enclosed by a family of sheets; a sheet is a tree of small tiles. Two neighbouring rectangles have to agree: a solution that belongs to a sheet over the first must belong to a sheet over the second at the points of their common side. It is enough to know this at one point.

A file proves it at one point of the common side. For each sheet of the first family it names the sheet of the second one that it meets and one tile of each (`entLL`, checked in Lean's kernel), and the lists together give `edge : EdgeOK A B`: the point, with the proof that every solution there that lies in a sheet of the first family lies in one of the second. In some files a few sheets have no partner that a single tile can show; such a file proves `step`, which leaves these sheets open, or closes them with further theorems before or behind the lists (links to tubes around two close solutions, links through a point between, columns of a wall).

## How to call it

```
bash make.sh SPS93.LL.hd0001 OUT       # one file
bash make.sh "ZetaB62.*" OUT           # all files of one package
bash make.sh all OUT                   # all files of this folder
```

One file takes a few seconds at most, all together about one minute of one processor. It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder. `names/links.txt.zst` lists the files.

## The data

`data/<package>.jsonl.zst` holds one line for each file; `program/links.py` explains the fields at its beginning: the two rectangles, the point (in units of 2^-80), and for each sheet its name, its partner and the two tiles. Where the beginning or the end of a text is not the usual one (more imports, further theorems), the line holds it as it stands: 3,718 of the 27,301 lines. The matches were found by searches in Lean over some points of each side; the search is not needed here, because Lean checks every match again. `python3 program/links.py read TEXTS TABLE` made the tables out of the finished texts.

## Same bytes

All 27,301 files were written with this program on a plain Debian 13 (Python 3.13) and compared with the published list of SHA-256 sums of the Lean texts: 27,294 are the same; in the first comment of seven files (`ETW1B.ELL912.b912x_0087`, `_0092`, `_0097`, `_0100`, `_0113`, `_0116`, `_0127`) a note on our work was taken out, nothing else, so these have another sum. Nothing in the texts depends on the machine or the time.

The head comments of the files name the programs that wrote them first and the makers of these programs by short names; the names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

The packages hold other files too (tubes, joins, kits, and some links with further theorems); those stand among the texts.

## Compiling

`lean -DElab.async=false`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only its imports and starts no other program.
