# Parts of trees written as terms

A program with its tables. It writes 64,413 Lean files of input 3, `EZH..PT.._<n>` (46,858) and `R3A3H1..P.._<n>` (17,555), byte for byte as they were compiled, with their heads: 629 MB of text out of 12 MB.

    bash make.sh EZH1G0PT2106501_470 OUT         one file
    bash make.sh @LIST OUT 40                    the modules of the file LIST, one a line
    bash make_many.sh NAMES OUT 40               the same for the file NAMES
    bash make.sh all OUT 40                      all files, with 40 processes: some seconds

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. Every text is compared with its published SHA-256 (in `data/files.xz`); the end code is 3 when one differs.

## What a file says

A family of statements about a box in five, six or seven real coordinates is shown by a tree of cuts: a node halves the box across one coordinate, and at a leaf one program of a table (the table `tab` of
the family, a short list of additions, products, inverses and square roots) is evaluated on the whole box with enclosures in whole numbers and has the wanted answer. The trees have up to 150,000 leaves
and are cut into parts. For part number k a file has

* `T_p<k>`: the part as a term, `BT.s<a> l r` for a cut of coordinate a, `BT.f n` for a leaf that program number n serves;
* `c_p<k> : chkB tab b T_p<k> .. = true`, computed by Lean's kernel: every leaf of the part is served by its program. The numbers behind the term are the ends of the box of the part, plus 2^114.

The files that join the parts to the whole tree (`EZH..JT..`, `EZH..LT..`, `R3A3H1..J..`, `R3A3H1..L..`) come as texts.

## How the program works

* `program/parts.py`: from the words of a part to the term and to the text; the words are explained at its head;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/files.xz`, `data/blocks.tsv`: one line a file: its form, its SHA-256, its parts (number, ends of the box, words);
* `data/forms.json`: the 922 forms, the lines in front of the parts and behind them, one for each tree.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Tested

The folder wrote every one of its files in a bare Debian 13 (python 3.13.5, nothing else): 64,413 of 64,413 have the SHA-256 of the list of the Lean sources.

## To compile them

Lean 4.35.0, Mathlib is not needed for these files; the options stand in the texts. A file reads nothing but the modules that it imports and starts no program.
