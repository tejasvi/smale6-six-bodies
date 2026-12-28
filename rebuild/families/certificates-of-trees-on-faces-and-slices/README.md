# Certificates of trees on faces and slices

546,016 modules: 510,267 certificate files and 35,749 files that join them: 24.1 GB of Lean text out of 10 MB of codes. `names/` has all names, grouped by the closing files that use them.

    bash make.sh X12H2CTQXAS345_158 OUT          one file, seconds
    bash make.sh X12H2CTQXAS345 OUT              all files of one tree
    bash make.sh all OUT 48                      all files, with 48 processes: two minutes and a half
    bash make.sh sums OUT 48                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same
bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

There are 3,827 trees. A tree starts from one box (two of them from some forty) in five or six real coordinates, given by whole numbers at a fixed scale, and cuts it into
smaller boxes, 21.9 million pieces in all. Files of the tree T are named `T_<number>`; where the name has a point (`GBIN1..`, `GBINL..`) they are named
`TD<number>V1`, the number with three or four digits at least (`..D007V1`), and are written into a folder with the name before the point. For the piece number k a file has

* `box_c<k>` (`bxc<k>`, `bxk<k>`): the box;
* `tree_c<k>` (`trc<k>`, `trk<k>`): a small tree of cases;
* `cert_c<k>` (`chkc<k>`, `chkk<k>`)`: treeCheck .. box m tree = (true, [..])`, computed by Lean's kernel (in some trees the test is called `treeCheckS` or
  `treeCheckR`). `m` is the set of the labels that are still open on this box, as the bits of a number.

The test (`checkTree` in `NSO2TreeDefs_v1`, `checkTreeG` in `NSO2TreeDefs_v2` for six coordinates, with the box test and the region test of the module that the file
imports) goes through the tree of cases. At a cut it halves one of the intervals. At `.kill` a computation in whole numbers has to pass on the box; then the
labels of its mask are done there. An end is allowed where no label is open, where the box passes a region test, or where the box is left over. `true` says that
all tests passed, and the list holds the boxes that are left over, each with its open labels. Nearly all of them are pieces of the same tree again, with higher numbers; in 22 trees
(`GBINL..`) some are done by other files.

A joining file (`<tree>Glue_<i>`, `..GlueU_<i>`, `..GlueP_<i>`, `..GB_<i>`, `..G<i>`, `..GlueTop`, `..Glue`) has one theorem `ok_c<k>` for each of its pieces: every label that is
open on the box of piece k is settled there. It follows from `cert_c<k>`, by the theorem of the kit that the certificate is right, and from the theorems `ok_c` of the
boxes that piece k leaves over. Each file holds whole branches of the tree, and a piece comes after all that come out of it. The joining files of `GBIN1..` and
`GBINL..` and the files above come as texts. The folders certificates-of-trees-in-five-parameters,
certificates-of-covers-in-five-parameters, certificates-of-trees-in-five-and-six-parameters and exclusion-trees-in-cone-charts have files of the same or a like form from
other trees.

## How the program works

The pieces are numbered in the order in which they are left over, beginning with the first boxes. So the boxes, the open labels and the lists follow from the first
boxes and the codes of the trees of cases alone.

* `program/certificates.py`: from the first boxes and the codes to the pieces and the texts; the letters of a code are described at its head;
* `program/joins.py`: the joining files out of the same codes: which pieces a file holds, what comes out of each, which files it imports;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`: one stream a tree, the codes of its pieces;
* `data/trees.tsv`: for each tree the places in the tables, the numbers of files and pieces, the first boxes;
* `data/plans.xz`: for 148 trees, which file holds which pieces and in which form; in all others the files hold the same number of pieces one after the other;
* `data/forms.json`: the 230 forms: the fixed lines before and behind the pieces and the wording of a piece;
* `data/joins.xz`: for each tree with joining files its series of files and which branches belong to them; `data/joins.json`: the 105 fixed strings of these files;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a tree.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Neutral head

The comment at the beginning of each text was written anew for this release, with as many lines as before. Behind it the texts are the ones
that were compiled. Tested for all 546,016: the program made every text, and with the old comment put back each has the SHA-256 of the text that was compiled.
The compiled files do not hold the comment.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts
no program.
