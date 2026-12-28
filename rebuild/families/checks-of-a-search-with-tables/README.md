# Checks of a search, with their tables of certificates

4,080 Lean files, `L6CheckF.C<k>.NG<j>` in 190 classes. Each of them reads one to 200 tables of numbers while Lean compiles it: 86,855 tables,
1,376,255,283 bytes. This folder holds the texts and the tables; `make.sh` lays them out.

## What the files say

A file consists of units, each in a namespace `N<i>` of its own with a table `T` of its own (`load_ctree T "data/f34k/c<k>/n<i>.tbl"`). There are two
kinds, and the kernel computes both:

* `ok` (64,303 units): `checkCellsAt` is true for the cells that the search finds below the listed nodes. Every cell has the key of its entry in the
  list `entries`; a cell whose entry is open carries no claim; every other cell has a claim that passes `claimK` and is of the kind that its entry names.
* `lv` (22,552 units): one step of the search, `treeLevelL (keepR T) D [p]`, which puts the body `p` into one node, gives exactly the listed children.

A table is a plain text with lines `C h i:y i:y ..`. The search meets lists of linear conditions, and it discards such a list only if a certificate
that stands in the table under the number `h` of this list passes an exact test (`keepR`, `checkR`). `L6K.F2S.keepR_sound` in the library proves for
every table that a discarded list has no solution: no rational point satisfies all its conditions strictly. So a table with a wrong line can make a file fail
or come out as another file, but it can not make the search lose a solution.

The last file above them is `L6CheckF.Final`.

## How it is used

`make.sh MODULE OUT` writes the text to `OUT/L6CheckF/C<k>/NG<j>.lean` and its tables to `OUT/data/f34k/c<k>/n<i>.tbl`. `make_many.sh NAMES OUT [PROCESSES]`
does it for every module named in a list. Start Lean inside `OUT` (or give it the full path of the text: a table is looked for from the folder of the text
upwards). Needed: `bash`, `awk`, `sort`, `tar`, `zstd`; a second or two for one file, some seconds for all of them with 8 processes.

## Folder

* `data/cells.tar`: a plain tar with one pack for each class (`c0.tar.zst`, ..), in it the texts of the class and their tables.
* `data/files.tsv`: file, its pack, number of its tables, their bytes.
* `names/L6CheckF_with_tables.txt`: the 4,080 names.

The packs were made with `zstd -19 --long=27`. This folder needs nothing from another folder.

## Same bytes

No text is changed: all 4,080 have the SHA-256 of the published list, stored heads included.

Nothing in the published list names the tables, so they were compared with the proof itself: the tree `T` that Lean built out of a table is stored in the
compiled file, and it holds the same entries in the same order, 86,855 of 86,855 tables, 19,280,083 certificates, 107,115,314 pairs `i:y`.

24 files drawn by lot were laid out by `make_many.sh` in an empty place and compiled there by Lean 4.35.0 with `-DElab.async=false` (half a minute to twenty
minutes each, on a busy machine): 24 of 24 gave the file that Lean had written for the proof, byte for byte. With one digit of a table changed one file was refused
and another one came out as another file.

## What Lean reads while it compiles such a file

Its tables, and the modules that it imports: `Class` and `Certs` of its class; for some files other files `NG<j>` of the same class; for 776 files also
data modules `L6CheckK.F4.C<h>.Data`; and the library (`L6K.F2S.Load`, `L6K.F34K.Check`, `L6K.F34K.CheckAt`).
