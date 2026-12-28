# Packs of trees in six coordinates

A program with its tables. It writes 73,421 Lean files `UK<slab>_<n>` of input 1: 2.3 GB of text out of 16 MB. As a rule a file holds 32 certificates, each for a box and a tree of cuts of it. `names/` has all names.

    bash make.sh UK000_00005b OUT                one file
    bash make.sh @LIST OUT 40                    the modules of the file LIST, one a line
    bash make_many.sh NAMES OUT 40               the same for the file NAMES
    bash make.sh all OUT 40                      all files, with 40 processes: a few seconds

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its
published SHA-256; the end code is 3 when one differs.

## What a file says

For a box in six real coordinates, given by twelve whole numbers at a fixed scale, a certificate has in a namespace of its own

* `R`: the box;
* `T0`: the top of a tree of cuts of it, packed into one number; `EL`: the boxes that it leaves over, computed from it by the test itself;
* `TR`: for each of these a small tree of cases, packed in the same way;
* `c<j> : ok <j> = true`, computed by Lean's kernel: the test accepts the small tree number j on its box. At a cut it halves one of the six intervals. At a test, a computation in whole numbers has to
  pass on the box; then the labels of its mask are done there. An end is allowed where no label is open, or where the box passes a region test.

There are 2,311,460 certificates in all. The files that draw the conclusions from them have the names `UG..`
and stand in the folder boxes-near-u-infinity-joined.

## How the program works

* `program/packs.py`: from the numbers of a certificate to its text;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/files.xz`, `data/blocks.tsv`: one line a file: its form, its SHA-256, its certificates (name, box, `T0`, `TR`);
* `data/forms.json`: the two running texts;
* `data/new_sums.tsv.xz`: module, SHA-256 in the list of the Lean sources (with the first comment as it was compiled), SHA-256 of the text as this folder writes it.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The first comment of each text was written anew for this release, with as many lines as before. Below it the texts are the ones that were compiled. Tested for all 73,421: with the old comment put back
each has the SHA-256 of the text that was compiled. The compiled files do not hold the comment.

## Tested

The folder wrote every one of its files in a bare Debian 13 (python 3.13.5, nothing else), and the SHA-256 sums of the files on the disk are the published ones.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program.
