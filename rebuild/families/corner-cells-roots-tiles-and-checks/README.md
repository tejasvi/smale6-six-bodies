# Corner cells: roots, half planes, tiles and checks beside the leaf certificates

This folder writes 153,478 Lean files of the package `GBQ1E1C` (6.3 GB plain) out of 7,480 templates and their tables (33 MB). They are used in input 3, below the module `RCSA1.E1OfDiagV1`. The certificates of the leaves themselves are elsewhere: the series `C9*.HL` in the folder `corner-certificates-one-step`, the leaf files `C5.L`, `C8.LC` and their few sisters as texts.

What the files state: with the per-leaf facts of the leaf files they get the statement `RootEx3W` for every root of a chart over a cell, and join these roots to the tiles of the cell. The head comment of every file says in one line what the file holds; MAP.tsv says it for each group of names.

## How to call it

```
bash make.sh GBQ1E1C.C5.Rt.c0_l.mx2.Q24A_em_Am OUT    # one file, below a second
bash make.sh all OUT                                  # all files, some two minutes on one processor
bash make.sh all OUT GBQ1E1C.C5.Rt GBQ1E1C.C9.H       # some groups only (the names of the groups stand in data/index.json)
```

It needs Python 3.8 or later without further packages. Nothing is read outside this folder, and nothing depends on the machine, the time or the order.

## Program and data

`program/fill.py` puts the values of one row of a table into the places of a template; its first lines describe the form of the data files. One file `data/<first parts of the name>.xz` holds the templates and tables of one group, `data/index.json` says which. The numbers (boxes, trees of cuts, roots, half planes) are those of the proof. They were found by a search that is not part of this folder; Lean checks every one of these files by itself, so a wrong number would be refused.

## Same bytes

All 153,478 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts for the shorter closing text: every one is the same.

The heads of the files name the programs that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled with `--threads=1`; whether also with `-DElab.async=false` is not known to the author of this page. What Lean reads while it compiles such a file: only its imports.
