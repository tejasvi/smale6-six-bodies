# Short files of many packages, printed from forms, second lot

A program, grade A: it writes the texts byte for byte. 850,815 files of 74 packages, 3.57 GB of text, out of 114 MB of tables. `MAP.tsv` has one line for each package: what such a file says and which part of the proof uses it.

    bash make.sh MODULE OUT                       writes OUT/<path of MODULE>.lean, for instance `P2E1.RB.c8446Bc02304`
    bash make.sh all OUT 64                       all files, with 64 processes
    bash make.sh all OUT 64 LIST                  the same, every text held against a list of sums (module TAB SHA-256)
    bash make_many.sh NAMES OUT 64                the files that the file NAMES names (one name a line), with 64 processes
    bash make.sh sums OUT 64                      no files, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) with its standard library and nothing else, and reads nothing outside of this folder, so every machine gives the same bytes. With a list the end code is 3 when a text differs.

## What these files are

Each of them states a theorem, or a few, for one box, one cell, one piece of a curve or one step of a chain, and proves it with lemmas of the library, mostly by a test that Lean's kernel computes on the numbers of the file. They were written by many small programs, one or more for each package, that put names and numbers into a fixed wording.

## How the program works

The texts of a package have some forms: the same words, with names and numbers that change. Many of these follow from the module name, or from another one in the same text.

* `data/forms.json.xz`: for each package its forms. A form is a list whose parts are written one after the other. A string stands in the text as it is; a number k >= 0 is the value number k of the file's line in the table; -k - 1 is the piece number k of the module name, taken apart into runs of digits and runs of letters; a pair [k, c] is the same with the whole number c added; a part with "n" and "b" is a block of lines that is repeated n times (a list of imports or of members). The comment at the head of `program/forms.py` has all rules.
* `data/table.tsv.xz`: one line a file: module, number of its form, its values: what does not follow from the name, the numbers of the box and of its certificate. It is cut into blocks, each a stream of its own; `data/index.tsv` says where a block begins.
* `program/forms.py`: from form, name and values to the text; `program/print_files.py`: the command above, `program/print_names.py`: the one for a list of names.

The forms and the table were read out of the published texts, by a program that looks for what stays the same. How the numbers were found is not part of this folder. Nothing hangs on it: Lean checks every file. Files whose form serves fewer than three files are not here; they stand as texts in other folders, and so do the packages in which most of the text is numbers of its own.

## Neutral head

In 51,842 of the files a comment named a folder, a machine, an hour or a step of our work; these words are gone, and nothing else is changed. `data/new_sums.tsv.xz` has for each of them the published sum and the sum of the text as it is written here; `make.sh` with a list takes these into account. Where Lean stores such a comment, the compiled file has another SHA-256 than ours; every theorem and every proof in it is the same.

## Files that another folder has too

The table holds 960 more files than `MAP.tsv` names: 677 of `T9BTM`, 102 of `AS2WEt010`, 101 of `AS2WEt011`, 74 of `AS2WEt009`, 6 of `AS2WEt008`. The folders `cover-trees-on-rectangles-fifth-part` and `one-zero-cells-on-six-charts-part-two` write them from tables of their own, and the map of the release leaves them there; the texts are the same.

## What was compared

`bash make.sh all` of this folder wrote all files, and the SHA-256 sums of the files on the disk were held against the published list, for those with a changed comment against `data/new_sums.tsv.xz`: every one is the same (Python 3.13.5 and 3.14.4). A changed number in the table is seen. `bash make_many.sh` with the names of all files wrote the same files. `MAP.tsv` names 849,855 of them, each in exactly one line.

## What Lean reads while it compiles such a file

The imported modules; where a package needs more, its folder of texts says so. Lean 4.35.0; the options stand in `MAP.tsv`.
