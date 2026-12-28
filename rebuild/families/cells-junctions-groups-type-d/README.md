# Cells, junctions and groups, type D

A program that writes the 77,256 Lean files of the package `K4TD` byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, and the program puts them back into the long form in which they stand in the Lean text. Every text that it writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

A polynomial in several parameters with integer coefficients a_0, a_1, .. stands in these files as one long decimal integer, a_0 + a_1 2^w + a_2 2^(2w) + .., because the kernel multiplies such integers fast. Most of the binary digits kept for a coefficient are not used, and in decimal digits no packing program sees that. `program/packed.py` takes such an integer apart into its coefficients and puts it together again.

## What the files say

`Z10` is a system of ten polynomial equations in ten complex unknowns at given masses. The files follow single solutions of it over small cells of a space of three mass parameters, each in a chart of its own. There are 13,926 cells, and each has five files:

* **Data** (`K4TD.<cell>`): the straight-line program of the equations in the chart, a polynomial centre, a matrix and the radii.
* **Program check** (`..K`): the program is well formed and has the stated number of outputs.
* **Row test** (`..R`): one computation of the kernel, together with the test for the inner radii.
* **Tube theorem** (`..T`): for all parameters of the cell the box around the centre holds exactly one zero of the equations of the chart, and this zero lies in the inner box.
* **Facts** (`K4TD.KPC.<cell>C`): the same cell in the terms of the masses. The tube is closed and its solutions are inner points of it (`TubeFacts0`), there are finitely many over every mass, they stay bounded near every mass of the cell; and what the junctions need.

The other 7,626 files put the cells together:

* **Junctions** (`KPJ`, `KPJN`, `J11`): two neighbouring tubes hold the same solution over their common masses.
* **Groups** (`KPG`, `KPS`, `KPW`, `KPE`, `KPT` and a few more): the union of all cells over one solution, the region of masses that it covers, and at most, or exactly, one solution over every mass.
* **Exclusions** (`KPK6`, `KCA`, `KCB`, `KPKL` and their variants): every solution in these tubes meets an exclusion criterion of the library (predicates `T1PL` and `TriHoldQ`), for the masses that the theorem names, mostly those with third mass at least 250.

`names/` holds one exact list for each of the five kinds of cell files and one for the others.

## The files here

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts.
* `data/new_sums.tsv`: see the section after the next one.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Neutral heads

In 2,073 of the 77,256 texts, all of them among the other files, the head comment was made neutral: a remark on where a file was generated was taken out. The number of lines and everything outside comments are unchanged. Lean stores this comment, so a file compiled from such a text differs from ours in the comment and in nothing else. `data/new_sums.tsv` has one line for each: module, SHA-256 of the text that was compiled, SHA-256 of the text as it is written here. In all other texts nothing was changed.

## How the tables were checked

A second reader, written apart from the program, read every text out of the finished tables and held it against its SHA-256: 77,256 right, 0 wrong. Then `make.sh all` wrote all 77,256 texts, and all sums were right.
