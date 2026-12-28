# One cell of the proof: its short box files, printed from forms, inputs 30 and 31

A program, grade A: it writes the texts byte for byte. 1,092,489 files, 0.61 GB of text, out of 7 MB of tables: nearly all the short files of the cell `40`, the packages `K40CP`, `K40C0` to `K40C12`, `HGM40Q`, `K40S..`, `K40R..`, `K40GR` and smaller ones (`MAP.tsv`).

    bash make.sh K40CP5.mp6_56_8_5_s2_p0 OUT      writes OUT/K40CP5/mp6_56_8_5_s2_p0.lean
    bash make.sh all OUT 64                       all files, with 64 processes
    bash make.sh all OUT 64 LIST                  the same, every text held against a list of sums (module TAB SHA-256)
    bash make_many.sh NAMES OUT 64                the files that the file NAMES names (one name a line), with 64 processes
    bash make.sh sums OUT 64                      no files, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) with its standard library and nothing else, and reads nothing outside of this folder, so every machine gives the same bytes. With a list the end code is 3 when a text differs.

## What such a file says

The cell is a box of the mass ratios xi, eta and s. It is cut into small boxes, and for each of them, for each pattern of two signs and each branch of solutions, a file holds one or a few commands of the library, for instance

    j40d0 false true 7 112 16 10 1 with 300 1500 14 150 spot 0 curve 11 cubic 0 small 2 depth 0 4

(box and pattern, then limits and settings for the search). While Lean compiles the file, the command calls a search program, a planner, reads its plan, builds the proof term out of it, and the kernel checks every step. What each package says stands in `MAP.tsv`; the planners, and how to call them, are in the folder `cell-40-boxes-and-planners`.

## How the program works

The texts of a package have a few forms: the same words, with some numbers and short words that change. Most of these follow from the module name (`mp6_56_8_5_s2_p0`: pattern, box, solution, piece).

* `data/forms.json.xz`: for each package its forms. A form is a list: a string stands in the text as it is; a number k >= 0 is the value number k of the file's line in the table; -k - 1 is the piece number k of the module name, taken apart into runs of digits and runs of letters; a pair [k, c] is the same with the whole number c added.
* `data/table.tsv.xz`: one line a file: module, number of its form, its values: what does not follow from the name, mostly the settings of the search that had been chosen for this box. It is cut into blocks of up to 20,000 lines, each a stream of its own; `data/index.tsv` says where a block begins.
* `program/forms.py`: from form, name and values to the text; `program/print_files.py`: the command above, `program/print_names.py`: the one for a list of names.

The forms and the table were read out of the published texts, by a program that looks for what stays the same; how the settings for each box were chosen is not part of this folder. Files whose form serves fewer than three files, and the packages with certificates in the text, are not here; they stand in the folder `cell-40-boxes-and-planners` as texts.

## Neutral head

In 57,000 of the files (46,846 of `K40CP`, all of `K40GR` and some others) the comment at the head named a folder or an hour of our work; these words are gone, and nothing else is changed. Lean stores such a comment, so the compiled files of these texts have another SHA-256 than ours; every theorem and every proof in them is the same. `data/new_sums.tsv.xz` has for each of them the published sum and the sum of the text as it is written here; `make.sh` with a list takes these into account.

## What was compared

`bash make.sh all` of this folder wrote all files, and the SHA-256 sums of the files on the disk were held against the published list, for the 57,000 against `data/new_sums.tsv.xz`: every one is the same (Python 3.13.5 and 3.14.4). A changed number in the table is seen. `bash make_many.sh` with the names of all files wrote the same files. Each name stands in exactly one line of `MAP.tsv`.
