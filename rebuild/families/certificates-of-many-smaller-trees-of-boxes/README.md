# Certificates of many smaller trees of boxes

181,187 modules of input 1: 176,969 certificate files and 4,218 files that join them: 7.4 GB of Lean text out of 3.8 MB of codes. `names/` has the names, grouped by the closing files that use them, but for
10,056 files `CmhB..`: those are counted in the folders certificates-of-cover-trees-and-cells and joins-of-cover-trees-and-windows. The program here writes them too, with another comment at the beginning.

    bash make.sh W0FYC0B1A_100 OUT               one file, a second
    bash make.sh W0FYC0B1A OUT                   all files of one tree
    bash make.sh all OUT 48                      all files, with 48 processes: a minute
    bash make.sh sums OUT 48                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same
bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

There are 1,906 trees. A tree starts from one box in five real coordinates (34 trees: six), given by whole numbers at a fixed scale, and cuts it into smaller boxes,
9.4 million pieces in all. The files of the tree T are named `T_<number>`. For the piece number k a file has

* `box_c<k>`: the box;
* `tree_c<k>`: a small tree of cases, packed into one number or written out;
* `cert_c<k> : treeCheck .. box_c<k> m tree_c<k> = (true, [..])`, computed by Lean's kernel. `m` is the set of the labels that are still open on this box, as the bits of a
  number.

The test (`checkTree` in `NSO2TreeDefs_v1`, `checkTreeG` in `NSO2TreeDefs_v2` for six coordinates, with the box test and the region test of the module that the file
imports) goes through the tree of cases. At a cut it halves one of the intervals. At `.kill` a computation in whole numbers has to pass on the box; then the
labels of its mask are done there. An end is allowed where no label is open, where the box passes a region test, or where the box is left over. `true` says that
all tests passed, and the list holds the boxes that are left over, each with its open labels. They are pieces of the same tree again, with
higher numbers; only 100 of them, in 4 trees, are done by other files.

A joining file (`<tree>Glue`, `..Glue_<i>`, `..GlueP_<i>`, `..GlueS<i>`) has one theorem `ok_c<k>` for each of its pieces: every label that is open on the box of piece k is
settled there. It follows from `cert_c<k>`, by the theorem of the kit that the certificate is right, and from the theorems `ok_c` of the boxes that piece k leaves
over. Each file holds whole branches of the tree, and a piece comes after all that come out of it. The joining files of 1,810 trees are here; some others are in the
folder joins-of-cells-from-their-trees, and the files above come as texts. The folders certificates-of-covers-in-five-parameters,
certificates-of-trees-in-five-parameters, certificates-of-trees-on-faces-and-slices and exclusion-trees-in-cone-charts have files of the same form from other trees.

## How the program works

The pieces are numbered in the order in which they are left over, beginning with the first box as piece 0. So the boxes, the open labels and the lists follow from
the first box and the codes of the trees of cases alone.

* `program/certificates.py`: from the first box and the codes to the pieces and the texts; the letters of a code are described at its head;
* `program/joins.py`: the joining files out of the same codes: which pieces a file holds, what comes out of each, which files it imports;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`: one stream a tree, the codes of its pieces;
* `data/trees.tsv`: for each tree the places in the tables, the numbers of files and pieces, the first box;
* `data/plans.xz`: for 145 trees, which file holds which pieces and in which form; in all others the files hold the same number of pieces one after the other;
* `data/forms.json`: the 102 forms: the fixed lines before and behind the pieces and the wording of a piece;
* `data/joins.xz`: for each tree with joining files its series of files and which branches belong to them; `data/joins.json`: the 454 fixed strings of these files;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a tree.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Neutral head

The comment at the beginning of each text was written anew for this release, with as many lines as before. Behind it the texts are the ones that were compiled. Tested for
all 181,187: the program made every text, and with the old comment put back each has the SHA-256 of the text that was compiled. The compiled files do not hold the
comment.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts
no program.
