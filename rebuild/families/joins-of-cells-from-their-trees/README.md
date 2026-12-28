# Joins of cells, written from their trees

6,541 modules of input 1 that join the theorems of cells: 6.0 GB of Lean text out of .6 MB of tables. They hold no certificate and no search. A box of a chart is cut into cells; the certificate files prove something about each cell; the files here put these theorems together, from the ends of the tree of cuts up to its first box, so that one theorem stands for the whole box.

    bash make.sh X29R388N021G OUT              one file
    bash make.sh UYZp48GlueS OUT               all files of one series, that is of one tree
    bash make.sh @LIST OUT 16                  the modules and series named in the file LIST, one a line, with 16 processes
    bash make.sh all OUT 60                    all files, with 60 processes
    bash make.sh sums OUT 60                   no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. A single file takes a fraction of a second. Everything is done with whole numbers, so every machine gives the same bytes. Every text is compared with its SHA-256 (`data/sums.tsv.xz`) before it is written; the end code is 3 when one differs.

## What the files say

| files | number | what is joined |
|---|---|---|
| `X29R<r>N<n>G` | 4,689 | boxes of one chart, for each of 24 labels, a cube root and three signs (`KB`) |
| `SQ3H<r>G<n>` | 290 | boxes of one chart for abs(Q) <= 1/2 and mu2 between 8 and 64 (`KillQ0Hi`) |
| `W0FYC0B1AGlueU_<n>` | 1,338 | boxes of a chart around mu2 u = -1 and P^3 = 1, with six coordinates (`KillOKCTA`) |
| `UYZ[mp]<b>GlueS<n>` | 128 | boxes of a chart around u = infinity (`KillOKUi`) |
| `W8CXBZp<b>s<n>Glue` | 96 | boxes of a chart around a cone (`KillOKCB`) |

Each of these sentences says the same of its box: no solution off the slice, in the variables of the D form, has its coordinates there (and one chosen quantity, where the chart has one), apart from the regions that other files treat.

* **Lists** (the first two lines). A certificate file lists some hundreds of small boxes (`EL`) and proves them one by one. `leaf_..` turns each proof into the sentence, `root_..` joins the list to the box of the certificate file, and `uroot` does the same once more for a larger box `U`, which a small tree `T` cuts into those boxes.
* **Cells with numbers** (the other three lines). `ok_c<n>` says it for cell n: the lemma of the chart (`treeChunk`, `treeCheckAll_sound`) takes the certificate of the cell, `cert_c<n>`, and the theorems for the smaller cells that it leaves over. `root_..` says it for the first box of the tree; for the `GlueU` and `GlueS` files the top of the tree is joined in another file.

## The rules

For the lists there is nothing but the larger box, its small tree and the length of each list; a list is walked by halves, so that no term is deep.

The cells of a tree are numbered as they come up: the children of cell 0 first, then those of cell 1, and so on. So the number of children of every cell gives the whole tree with all its numbers: 2.8 million cells in .16 MB. The certificates stand 60 or 64 in a file, in the order of their numbers; a joining file imports those of its cells. A `W8CXBZp` file holds a whole tree; a `GlueU` or `GlueS` file holds what hangs below its first cells, and these are stored.

* `program/packed.py`, `program/numbered.py`: these rules and the texts, for the lists and for cells with numbers;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/packed.tsv.xz`: the numbers for the lists; `data/counts.xz`: the numbers of children, one stream a tree; `data/roots.xz`: the first cells;
* `data/series.tsv.xz`: for each of the 105 trees its places in the tables; `data/forms.json`: what is the same in all files of a kind;
* `data/sums.tsv.xz`, `data/sums_places.tsv.xz`: module and SHA-256 of its text.

## Same bytes, neutral head

Every one of the 6,541 files was written by this folder and has the listed SHA-256. The texts have a neutral head: the first line, a plain comment, named the program of the first maker, and another sentence stands there now, with the same number of lines. So the sums are not those of the list of the Lean sources. Lean does not store this comment, but it stores line numbers: in all 6,541 files the code begins on the same line as in the text that was compiled, and the whole text has as many lines: they are letter for letter texts of the program that made the comments neutral, which keeps the number of lines and has both sums of each in its table.

All files together, the lists one call of `make.sh` a file, the trees one call a series, took .4 processor hours (36 seconds with 40 processes). 170 files, by lot, of every kind and every tree of the `UYZ` files, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4; with Python 3.14.4 on AMD Zen 5 `make.sh sums` gave all 6,541 sums. With one changed number in a table the program names the files that come out otherwise, does not write them, and ends with code 3.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program.
