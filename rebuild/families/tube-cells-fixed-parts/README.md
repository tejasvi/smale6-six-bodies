# tube-cells-fixed-parts

Lean texts of 1783409 files of package PK2: the parts of certified cells that hold no numbers of their own.

A certified cell with the base name B is a family of files. PK2.B holds the numbers (polynomial centre, approximate inverse, radii, all as integers). PK2.BK, PK2.BR and PK2.BT are the prologue, the row test and the tube theorem. Their texts depend only on B, on the chart (the module with the equations) and on the kit (the size of the polynomials). So they are kept here as 130 fixed texts with two gaps, and a table says which text belongs to which file.

## Use

    bash make.sh PK2.D1WS213B0C00001R OUT        writes OUT/PK2/D1WS213B0C00001R.lean, about one second
    python3 program/fixed_parts.py --sums        name and SHA-256 of the text of every file of this folder, some ten seconds

Python 3 with its standard library is enough; no other package, no network.

## What is in the folder

- program/fixed_parts.py: the program
- data/forms.json: the fixed texts; the first letter says K, R or T; @MOD@ stands for B, @CHART@ for the chart
- data/parts.tsv.xz: B, chart, and the number of the fixed text for K, R and T ("-" = there is no such file, or it is not written here)
- names/*.txt.xz: the names of all files that this folder writes, one list for each line of MAP.tsv
- samples/: three texts as the program writes them
- INPUTS.tsv: what the program needs from other folders (nothing)

## Where the data come from

The fixed texts are those of the program that wrote the cells and of its later editions, with the names of cell and chart taken out. The table was made from the import lines of the compiled files. It was then checked whole: the text of every file named here was written by this program and its SHA-256 compared with the published list of Lean texts. All are the same, none is different.

## What does not repeat

Nothing: the same text byte for byte on every machine.

## What Lean reads while it compiles such a file

Only the imported modules: the data file PK2.B, for some forms small library modules, and for T the files K and R. The time of a row test is the time of the kernel's computation, some seconds to a few minutes, with up to some 15 GB of memory for the largest cells. The data files PK2.B are not written by this folder; the folder tube-cells writes them. The program itself reads nothing from outside of this folder (INPUTS.tsv says none).

## The comment at the head of a file

Lean stores the comment /-! .. -/ of a file in the compiled file. It names the program that wrote the file and a working name of its maker. It is kept as it was, because the compiled file would be another one without it.
