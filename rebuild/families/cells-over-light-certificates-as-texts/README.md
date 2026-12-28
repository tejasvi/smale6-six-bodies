# Certified cells over light certificates, as texts

These are texts, not a program: 8,744 Lean files of the package PK2, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each kind with the list of its names in `names/`.

## What a file says

- 8,695 files `names/cells-over-light-certificates.txt.xz`: up to ten certified cells whose numbers stand in a file of light certificates (packages PKC and PKW): the row test is carried over from there, and it follows that for all parameters of the cell the equations of the chart have exactly one solution within the outer radii around the centre (tube), which lies within the inner radii (loc). They hold no numbers of their own; 79,627 cells in all.
- 49 files `names/single-files.txt.xz`: the numbers of one certified cell, or a short module next to such cells.

The files with the light certificates come from the folders tube-cells (PKC) and pairs-of-zeros-in-one-tube (PKW), the charts and their joined programs from the folder signs-and-charts-beside-tube-cells-as-texts and from the library.

## Size

545 MB plain, 17 MB packed. The packs are sorted by name (zstd with a window of 128 MB); the table `TEXTS.tsv` beside them has the SHA-256 of each text as it is packed.

## What Lean reads while it compiles such a file

The imported modules, nothing else: above all the file with the light certificates of its cells, whose row test is the long computation.

## Heads

The first comment of many files names the program that wrote it and a working name of its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.
