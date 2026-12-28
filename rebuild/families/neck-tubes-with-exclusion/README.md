# Tubes around the solutions in the neck, with their exclusion tests, as texts

61,717 Lean files, as texts; `texts.list` has the names, `MAP.tsv` the kinds with their numbers. Nineteen general files of these packages stand in the library. Four further families of the same form (`PKS`, `PKHL`, `PKIL`, `NTO`, 79,854 files) are written by a program out of a small table, see the folder `neck-tubes-from-their-boxes`; that folder also holds the program that wrote the certificates here.

| package | files | solutions |
|---|---|---|
| `U54P` | 24,816 | upper part of the neck, near side, kinds A and B |
| `K1J1K` | 12,720 | lower neck, boxes at joins and seams |
| `PKU` | 7,546 | upper part of the neck, kinds E, H1, H4X |
| `NTE` | 5,576 | lower neck, parts of the cells that were left |
| `PKS.L..`, `PKS.Ch..` | 5,185 | strip of the neck beside e = 0, whole boxes |
| `PKQ` | 4,822 | strip of the neck beside e = 0, two further charts |
| `NTO.E..P..` | 1,052 | lower neck, parts of cells |

## What a file says

The files come in pairs. The first one treats one box of the three parameters. It holds a certificate for the unknowns that all solutions share, and one for each solution that the head names: a centre (a polynomial of degree 6 or 8 in the three parameters), an approximate inverse of the derivative (degree 3 or 5) and radii, all as whole numbers in units of 2^-64. The kernel checks each certificate, that the packed tube of the neck contains it, and that the exclusion test of the kind holds on the whole tube.

The second one has the same name with `Facts` or `F` at the end. Its theorem `dep_facts` says, for every solution of the first file: over the whole box exactly one solution of the equations lies in its tube, and the conditions that rule out an end of a curve there hold on the tube.

The files `PKS.L..` are another form: four to twelve certificates in one file, each with one theorem `ok`, for whole boxes of the strip.

## Why texts

The certificates were found by Newton's method and a fit in double precision. Their last digits depend on the processor, on the version of numpy and on the start values, and for these packages the start values were not kept beside the files. A program would write other numbers, and the files above name these numbers.

15.5 GB plain, 3.66 GB in three packs (sorted by package and name, long window), some 59 KB a file.

Every text was held against its SHA-256 in the list of the Lean sources before it was packed, and once more in the finished pack.

## Compiling

Lean 4.35.0, one thread, `-DElab.async=false`, the folder of the texts as root; for some files the options were not noted, therefore the question mark in `MAP.tsv`. The files read no data and start no program while Lean compiles them.

## Stored heads

The comments `/-! .. -/` are part of the compiled files and stand as they were. They name the box, the cell and the solutions, and by their short names the program that wrote the text and its maker.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 61,717 files 56,536 stay. The other 5,181 are the files `PKS.L..`; the folder `certificates-of-whole-boxes-beside-the-line-e-0` writes them with a program. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
