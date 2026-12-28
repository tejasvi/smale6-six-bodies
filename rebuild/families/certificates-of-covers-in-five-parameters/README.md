# Certificates of covers in five parameters

4,140,668 modules of input 1: 3,994,454 certificate files `<tree>_<number>` and 146,214 files `<tree>Glue..` that join them: 109.5 GB of Lean text out of 63 MB of
codes. `names/` has all names, grouped by the closing files that use them.

    bash make.sh NSH2KZB2pmDq2_100030 OUT        one certificate file, at most two seconds
    bash make.sh NSH2KZB2pmDq2Glue_g7_157 OUT    one joining file, seconds; in the largest tree seven, with 1 GB of memory
    bash make.sh NSH2KZB2pmDq2 OUT               all files of one tree
    bash make.sh all OUT 60                      all files, with 60 processes: three minutes
    bash make.sh sums OUT 60                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same
bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

There are 20,170 trees. A tree starts from one box in five real coordinates, given by ten whole numbers at a fixed scale, and cuts it into smaller boxes, 82
million pieces in all. For the piece number k a file has

* `box_c<k>`: the box;
* `tree_c<k>`: a small tree of cases, packed into one number or written out;
* `cert_c<k> : treeCheck .. box_c<k> m tree_c<k> = (true, [..])`, computed by Lean's kernel (in some trees the test is called `treeCheckD`, `treeCheckS` or
  `treeCheckT`). `m` is the set of the labels that are still open on this box, as the bits of a number (255 = all eight).

The test (`checkTree` in `NSO2TreeDefs_v1`, with the box test and the region test of the module that the file imports) goes through the tree of cases. At a cut it
halves one of the five intervals. At a test, a computation in whole numbers has to pass on the box; then the labels of its mask are done there. An end is allowed
where no label is open, where the box passes a region test, or where the box is left over. `true` says that all tests passed, and the list holds the boxes that
are left over, each with its open labels. Most of them are pieces of the same tree again, with higher numbers; some are done by other files.

A joining file (`..Glue`, `..GlueP_g<j>_<i>`, `..GlueS_g<j>_<i>` and their like) has one theorem `ok_c<k>` for each of its pieces: every label that is open on the box
of piece k is settled there. It follows from `cert_c<k>`, by the theorem of the kit that the certificate is right, and from the theorems `ok_c` of the boxes that
piece k leaves over. The pieces of a tree are spread over several series of files (`_g0`, `_g1`, .., and one without `_g` for the uppermost pieces). A series
holds whole branches, and in each file a piece comes after all that come out of it. The computing is done in the certificate files. The files above them
(`..Root` and their like) come as texts.

79,764 further files of such trees also hold chains of numbers of another kind (`lam_c<k>_..`); they come as texts. The folder
certificates-of-trees-in-five-parameters has 1.5 million files of the same form from other trees.

## How the program works

The pieces are numbered in the order in which they are left over, beginning with the first box as piece 0. So the boxes, the open labels and the lists follow from
the first box and the codes of the trees of cases alone.

* `program/certificates.py`: from the first box and the codes to the pieces and the texts; the letters of a code are described at its head;
* `program/joins.py`: the joining files out of the same codes: which pieces a file holds, what comes out of each, which files it imports;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`: one stream a tree, the codes of its pieces;
* `data/trees.tsv`: for each tree the places in the tables, the numbers of files and pieces, the first box;
* `data/plans.xz`: for 1,646 trees, which file holds which pieces and in which form; in all others the files hold the same number of pieces one after the other;
* `data/forms.json`: the 537 forms: the fixed lines before and behind the pieces and the wording of a piece;
* `data/joins.xz`: for each tree with joining files its series and which branches belong to them; 903 files that settle some boxes by other words stand there as they are;
* `data/joins.json`: the 1,683 fixed strings of the joining files;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a tree.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Neutral head

The comment at the beginning of each text was written anew for this release (two lines in the certificate files, as many as before in the joining files;
where two comments stood there, one with as many lines takes their place). Behind it the
texts are the ones that were compiled. Tested for all 4,140,668: the program made every text, and with the old comment put back each has the SHA-256 of the text that
was compiled. The comment keeps its number of lines, and the compiled files do not hold it.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts
no program.
