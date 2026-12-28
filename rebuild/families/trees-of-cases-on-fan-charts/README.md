# Trees of cases on the fan charts

1,067,273 modules of input 1, all `NSFanK8<chart>_<number>`, `NSFanKM8<chart>_<number>` and `NSFanG8<chart>` with its parts `_P<number>`: 100.4 GB of Lean text out of
112 MB of codes. `names/` has all names.

    bash make.sh NSFanK8R34EQhR1M1_c8_0 OUT      one file, a second; in the largest charts up to half a minute
    bash make.sh R34EQhR1M1_c8 OUT               all files of one chart
    bash make.sh all OUT 48                      all files, with 48 processes: three minutes
    bash make.sh sums OUT 48                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same
bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs. A process that writes the joining files of the largest
chart needs 3.3 GB of memory.

## What a file says

There are 543 charts. A chart (`NSFanMeta6<chart>_v1`) is a domain in five real coordinates with 24 labels, one for each of three cases and each choice of three
signs. A label has one or more tests: computations in whole numbers with all rounding on the safe side, which show, when they pass on a box, that the label
is excluded there.

For every chart there is one tree of cases. It starts from one box, given by ten whole numbers at the scale 2^40, with all 24 labels open. At a node it cuts one
of the five intervals, or it excludes a set of labels on the whole box. A branch ends where no label is open or where the box lies outside of the domain. The 543
trees are cut into 43.9 million pieces, small trees with at most 8 (`_c8`) or 16 (`_c16`) ends; above them stand 5.3 million nodes where labels are excluded.

* `NSFanK8<chart>_<n>` holds the list `CK` of consecutive pieces, each as (box, labels still open there as the bits of a number, small tree). For every range of
  entries `ck_<j>` says that all of them pass the check of the kit: at `.split` the point lies in the interval, at `.kill` every label of the set is excluded by one
  of its tests on the whole box, at `.done` no label is open, at `.out` the box misses the domain. The check is `chunkOK6` in `NSFanC8Defs_v1`; in many charts it
  is `chunkOKM`, from which `chunkOK6` follows: there the computations of all labels are merged into one program, and common parts are computed once.
* `NSFanKM8<chart>_<n>` holds the list `KM` of nodes above the pieces where labels are excluded: (box, set of labels). `km_<j>` says that every label of the set is
  excluded on the box of entry j.
* `NSFanG8<chart>` joins them: `cover_root` says that at every point of the first box that lies in the domain of the chart every label is excluded. In larger charts
  2.5 million theorems `cover_part_<k>` say the same of smaller boxes and of the labels still open there; most of them stand in the parts `_P<n>`. A term follows
  the tree: `cover6_split` at a cut, `cover6_kill` at a node with excluded labels, `chunkRange6_cover` at a piece.

The kernel of Lean computes each check of the lists. In most files it computes a faster test (`ckD_<j>`, `kmD_<j>`), and a theorem of the kit leads from there to
`ck_<j>` or `km_<j>`. The joining files compute nothing.

## How the program works

Every box and every set of open labels follows from the first box and the codes of the trees alone.

* `program/fans.py`: from the codes to the boxes and the texts; the letters of a code are described at its head;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`: one stream a chart, the tree above the pieces and then the pieces;
* `data/plans.xz`: one stream a chart, which file holds how many pieces and in which ranges they are checked;
* `data/joins.xz`: one stream a chart, at which nodes of the tree a theorem of a joining file begins and which file holds it;
* `data/charts.tsv`: for each chart the places in the tables, the numbers of files and pieces, the first box;
* `data/forms.json`: the 14 forms: the fixed lines before the list, the wording of a statement, the last lines;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a chart.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The comment at the beginning of each text (one line, two in the parts) was written anew for this release. Behind it the texts are the ones that were compiled. Tested
for all 1,067,273: the program made every text, and with the old comment put back each has the SHA-256 of the text that was compiled. The comment keeps its number of
lines, and the compiled files do not hold it.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no
program.
