# Exclusion trees in cone charts

771,000 modules of input 1, `WC.._<number>`, `WC..Glue_<number>` and `WC..Roots`: 8.8 GB of Lean text out of 5.4 MB of codes and tables.

    bash make.sh WCBOw1p00_0 OUT         one file, a fifth of a second (WCBOw1p00Glue_0, WCBOw1p00Roots in the same way)
    bash make.sh WCBOw1p00 OUT           all files of one series
    bash make.sh @LIST OUT 16            the modules and series named in the file LIST, one a line, with 16 processes
    bash make.sh all OUT 60              all files, with 60 processes
    bash make.sh sums OUT 60             no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its SHA-256 (`data/sums.tsv.xz`) before it is written; the end code is 3 when one differs.

## What a file says

The charts are cones: polar coordinates around a point where two quantities vanish together, so that one coordinate is a power of the distance from the tip. The last two coordinates are the real and the imaginary part of a complex number; in the charts with six coordinates (`WCB..`, `WCCI..` to `WCCU..`) its absolute value is 1, and those with five (`WCA..`, `WCCA..`) have a free one.

A series starts from one or more first boxes in such a chart, given by whole numbers in units of 2^-40, and cuts them into smaller ones; the 1,675 series have 18,866 first boxes and 6.4 million pieces in all. For the piece number k a certificate file has

* `box_c<k>`: the box;
* `tree_c<k>`: a small tree of cases, written out;
* `cert_c<k> : treeCheck 0 box_c<k> 255 tree_c<k> = (true, [..])` (or `treeCheckF`), computed by Lean's kernel. 255 is the set of the labels that are open on this box, all eight, as the bits of a number.

The test goes through the tree of cases. At `split` it halves one of the intervals. At `kill` a computation in whole numbers has to pass on the box; then the labels of its mask are done there. An end is allowed where no label is open (`done`), where the box passes a region test (`region`), or where the box is left over (`ext`). `true` says that all tests passed, and the list holds the boxes that are left over, each with its open labels. They are pieces of the same series again, with higher numbers; the series `WCBI..`, `WCBpT..` and `WCCI..` also leave 6,577 boxes that other files close (the letter y in a code).

The files `<series>Glue_<g>` join a series, from the highest piece number down: `ok_c<k>` says that box k is done, because its certificate is right and all its left-over boxes are done. Behind the theorem of a first box stand one to three more (`root_..`, `top_..`) that name the box by its ends and carry it into the neighbouring chart. So for every first box: outside of a stated region, no solution of the equations has its coordinates in the box. `<series>Roots` imports the last of these files and asks Lean for the axioms of these theorems.

## How the program works

The pieces are numbered in the order in which they are left over. So the boxes, the open labels and the lists follow from the first boxes and the codes of the trees of cases alone.

* `program/certificates.py`: from the first boxes and the codes to the pieces and the texts; the letters of a code are described at its head;
* `program/joins.py`: the joining files, out of the same codes;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`: one stream a series, the codes of its pieces;
* `data/series.tsv.xz`: for each series the places in the tables, the numbers of files and pieces, the first boxes;
* `data/plans.xz`: for four series, which file holds which pieces; in all others the files hold eight or sixteen pieces one after the other;
* `data/forms.json`: the 23 forms, one for each test: the fixed lines before and behind the pieces and the wording of a piece;
* `data/joins.tsv.xz` and `data/joins.json`: for each first box its number in the plan of the charts and its neighbours; the 40 heads and 57 wordings of the joining files;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a series.

The folder certificates-of-covers-in-five-parameters works in the same way for other series of input 1.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Same bytes, neutral head

Every one of the 771,000 files was written by this folder and has the listed SHA-256. The texts have a neutral head: their first lines, a plain comment, named a folder of the first maker, and that was taken out for this release. So the sums are not those of the list of the Lean sources; it was tested that with the old first lines put back every certificate file and 23,912 of the 24,927 joining files have the SHA-256 of that list (the old comment of the others was not looked up). Lean does not store this comment, but it stores line numbers: in all 771,000 files the code begins on the same line as in the text that was compiled, and the whole text has as many lines (counted with the old first lines put back; 12,683 joining files are letter for letter texts of the program that made the comments neutral, which keeps the number of lines and has both sums of each in its table).

All files together, written in 1,675 calls of `make.sh`, one for each series, took 3.2 processor hours (four minutes with 52 processes). 194 files, by lot and of every form, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4 and on Intel Sapphire Rapids.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program.
