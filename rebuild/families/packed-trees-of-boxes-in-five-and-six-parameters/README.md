# Packed trees of boxes in five and six parameters

45,548 modules of input 1, `NSX12C1<chart>M<number>`: 1.2 GB of Lean text out of 4.5 MB of first boxes and codes. The closing file `X12H2T2Final_v1` uses all of them, by way of the files that join them. `names/` has all names.

    bash make.sh NSX12C1ZFmXAM3126 OUT           one file, a second
    bash make.sh NSX12C1ZFmXA OUT                all files of one chart
    bash make_many.sh NAMES OUT 48               the files whose names stand in the file NAMES, one a line
    bash make.sh all OUT 48                      all files, with 48 processes: some seconds
    bash make.sh sums OUT 48                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same
bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

There are 66 charts, 52 of them in five real coordinates and 14 in six. The region of a chart is one box, given by whole numbers at a fixed scale. The module `<chart>Top` cuts it
into smaller boxes, the first boxes, and the module `<chart>Jobs` lists them: 64,517 in all charts. Each file here takes some of them, one after the other, and settles them
completely. From each first box a tree of boxes goes out; all trees together have 4.93 million pieces.

A file holds its trees in seven long whole numbers:

* `bslab`: the boxes of the pieces, 12 digits of base 16 for each end of an interval, the sign in the lowest bit;
* `aslab`: for each piece the labels that are open on its box, as the bits of a number;
* `tslab`: the codes of the trees of cases of the pieces, one after the other; `oslab`: the place at which each code begins;
* `kslab`, `koslab`: for each piece the numbers of the pieces that it leaves over;
* `rkslab`: which pieces are first boxes.

The short functions behind them read these numbers: `boxK k`, `aK k`, `treeK k`, `kidsK k`, `rK i`. The rest of the file are checks, `kcheck <name> : b`. This short command (module `KDecide_v3`) states
the theorem `<name> : b = true` with the proof `Eq.refl true`; so Lean's kernel has to compute `b`.

* `ch_<k>`: the test of the chart (`treeCheck` in the module of the chart, which the file imports) goes through the tree of cases of piece k, on the box of piece k with its open labels, and answers `true`. The boxes that
  it leaves over, each with its open labels, are the ones of the pieces `kidsK k`. Those have higher numbers and are pieces of the same file.
* `rt_<i>`: the first boxes of the file are the ones with the numbers `S0`, `S0 + 1`, .. in the list of the chart (`jobBox`), with all eight labels open; eight of them in one check.

In a tree of cases a cut halves one of the intervals. At `.kill` a computation in whole numbers has to pass on the box; then the labels of its mask are done there. An end is allowed where
no label is open, where the box passes a region test, or where the box is left over.

So all labels are settled on every first box of the file: a piece that leaves nothing over is settled by its own check, and the others follow from the pieces with higher numbers. The
joining files (`<chart>GlueP<i>`, `<chart>Glue`) say this as theorems. They are not in this folder, nor are the modules `<chart>Top` and `<chart>Jobs`. The folder
certificates-of-many-smaller-trees-of-boxes has trees of the same kind, with the boxes written out.

## How the program works

The pieces of a file are numbered tree after tree, and in a tree in the order in which their boxes are left over. So the boxes, the open labels and the numbers of the pieces follow from
the first boxes and the codes alone.

* `program/slabs.py`: from the first boxes and the codes to the pieces, the seven numbers and the text; the digits of a code are described at its head;
* `program/write_files.py`: the commands above; the columns of the tables are described at its head; `program/write_list.py`: the same for a list of names;
* `data/charts.tsv`: for each chart the number of files, the form, the names in it, and the places in the tables;
* `data/codes.xz`: one stream a chart, one line a file: the codes of its pieces;
* `data/boxes.xz`: one stream a chart, one line a first box: number of its file, ends of its intervals;
* `data/forms.json`: the two forms, for five and for six coordinates: the lines between the head and the checks;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a chart.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The comment at the beginning of each text was written anew for this release, with as many lines as before. Behind it the texts are the ones that were compiled. Tested for
all 45,548: the program made every text, and with the old comment put back each has the SHA-256 of the text that was compiled. The compiled files do not hold the comment.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts
no program.
