# Facts of tube families on boxes

A program that writes 53,572 short Lean files byte for byte: `bash make.sh MODULE OUT`, or `bash make.sh all OUT` for all of them (three seconds).

These files belong to 13,393 records. A record is a list `R` of twelve tubes over one box of parameters (the box stands in the name, for instance `S13o256x13o256x21o64x1o256x1o256x1o64xf35`: numbers `a o b` = a/b). Its numbers stand in a file of their own, `NF2N.<box>.R<r>RecV1`; those files are not written here, they are large and come from another folder of this release or stand among the texts. The four short files of a record hold no numbers of their own: they call the tests of the library on `R`, tube by tube and row by row, and put the answers together.

## The files

* `make.sh`, `program/write_short.py`: the program, one page.
* `program/templates/`: the texts with places for the box, its numbers, and the number of the root. The last file of a record has two forms, which differ in one word of the head comment (the name of the record file).
* `data/records.tsv`: box, number of the root, form of the last file. This is also the full list of the files.

## What a file says

* `..R<r>Ch0V1`, `..R<r>Ch1V1`: the tubes 0 to 9 and 10 to 11 of `R`, each with one theorem: the kernel computes `chunkBC` for this tube and it answers yes.
* `..R<r>Sep0V1`: twelve theorems, one a row: the kernel computes `sepRB` on the keys of the twelve tubes, and it answers yes: the key of this row meets no other.
* `..R<r>V1`: the theorems of the other three files joined for the whole list, and with them the statement `BoxTubesOKNsEc`: the family of tubes over this box is certified (no count: a family may be a part of a joined piece). The package `NF2O` reads it.

They stand below `SPSMGF.StageMGV3` (inputs 24 to 27).

## How it was tested

All 53,572 files were written and compared with the SHA-256 of the list of the Lean sources: all the same. After that one word was taken out of the head comment of the last file of every record, see below; `data/new_sums.tsv` has for these 13,393 files the sum of the list and the sum of the text as it is written now. Then the program as it lies here wrote all 53,572 files once more: 40,179 have the sum of the list, 13,393 the new sum of that table.

## What Lean reads while it compiles such a file

Its imports: the number file of the record, three files of the library, and for the last file the other three. Lean 4.35.0, options `--threads=1 -DElab.async=false`.

## Stored head changed (neutral head)

The last file of a record, `..R<r>V1`, names in its stored head the program that wrote it, its maker and the record file. Before the name of the record file stood the name of a working folder; here it is left out, nothing else is changed. The head comment is stored in the compiled file, so these 13,393 compiled files differ from ours in this comment and in nothing else.
