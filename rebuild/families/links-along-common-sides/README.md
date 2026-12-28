# Links along common sides

This folder writes the 565 Lean files `DKWELL.*` (557) and `DKWELLB.*` (8). They belong to input 35 (theorem `H2bP2FinalV1`).

## What the files say

The plane of the two mass parameters is covered by rectangles. Over each of them the solutions of the equations are enclosed by a family of sheets; a sheet is a tree of small tiles. Two neighbouring rectangles have to agree: a solution that belongs to a sheet over the first must belong to a sheet over the second at the points of their common side. It is enough to know this at one point.

A file `DKWELL.<first>_<second>` proves it at one point of the common side. For each sheet of the first family it names the sheet of the second one that it meets and one tile of each (`entLL`, checked in Lean's kernel), and the lists together give `edge : EdgeOK A B`: the point, with the proof that every solution there that lies in a sheet of the first family lies in one of the second. In a few files some sheets have no partner that a single tile can show; such a file proves `step`, which leaves these sheets open. The eight files `DKWELLB.*` close them with links between points of tiles.

## How to call it

```
bash make.sh DKWELL.clWTo002bL0_WTo000bL0 OUT     # one file, less than a second
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder.

## The data

`data/edges.jsonl.zst` holds one line for each file. `program/edges.py` explains the fields at its beginning: the two rectangles, the point (in units of 2^-80), and for each sheet its name, its partner and the two tiles. The matches were found by a search in Lean over 13 to 63 points of each side; the search is not needed here, because Lean checks every match again. The eight files `DKWELLB.*` are short and stand in the table as whole texts.

## Same bytes

All 565 files were written with this program and compared with the published list of SHA-256 sums of the Lean texts: 565 of 565 are the same. Nothing in the texts depends on the machine or the time.

The head comments of the files name the programs that wrote them first and the makers of these programs by short names; the names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DElab.async=false`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only its imports and starts no other program. A file took between 105 and 150 seconds in the runs that we timed.
