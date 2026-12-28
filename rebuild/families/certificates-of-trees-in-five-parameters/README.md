# Certificates of trees in five parameters

1,516,939 modules of input 1: the files `AnnHkL..r<n>_<i>`, `AnnHwL..r<n>_<i>` and `AnnH2L..r<n>_<i>`, 20 GB of Lean text, out of 32 MB of codes.

    bash make.sh AnnHkL2r1300_140 OUT       one file, a tenth to a third of a second
    bash make.sh AnnHkL2r1300 OUT           all files of one tree
    bash make.sh all OUT 64                 all files, with 64 processes: one minute
    bash make.sh sums OUT 64                no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives
the same bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

There are 8,652 trees. A tree starts from one box in five real parameters, given by ten whole numbers in units of 2^-40, and cuts it into smaller
boxes, 36,306,796 pieces in all. A file holds up to 24 pieces of one tree. For the piece number k it has

* `box_c<k>`: the box;
* `tree_c<k>`: a small tree of cases, packed into one number;
* `cert_c<k> : treeCheck 0 cx cy r box_c<k> m tree_c<k> = (true, [..])`, computed by Lean's kernel. `m` is the set of the labels that are still open
  on this box, as the bits of a number (255 = all eight); `cx`, `cy`, `r` belong to the tree.

`treeCheck` (`checkTree` in `NSO2TreeDefs_v1`, with the tests of `P3ZZ6BLP..WAChkAnnG24..`) goes through the tree of cases. At a cut it halves one
of the five intervals. At a test, a computation in whole numbers has to pass on the box; then the labels of its mask are done there. An end is
allowed where no label is open, where the box passes a region test, or where the box is left over. `true` says that all tests passed, and the list
holds the boxes that are left over, each with its open labels. These are pieces of the same tree again, with higher numbers, and a file further on has
their certificates.

The folder trees-joined-from-their-certificates joins the certificates of a tree to one theorem on its first box; its page says what is proved of it and
where `NSTopFinalP02_v10` and `NSTopFinalP06_v16` use it.

## How the program works

The pieces are numbered in the order in which they are left over, beginning with the first box as piece 0. So the boxes, the open labels and the lists
follow from the first box and the codes of the trees of cases alone.

* `program/certificates.py`: from the first box and the codes to the pieces and the texts;
* `program/write_files.py`: the command above;
* `data/codes.xz`: one stream a tree, the digits (base 16) of the codes one after the other, every byte 128 + digit. The digits: 0 to 4 cut this
  interval, first the lower half, then the upper; 5, n and n digits: a test for the labels in this mask; 6 no label open; 7, n and n digits: a region; 8 left over;
* `data/trees.tsv`: for each tree the places in the two tables, the numbers of files and pieces, the numbers `cx`, `cy`, `r` and the first box;
* `data/forms.json`: the five kinds of fixed lines (imports, options, names) that stand before the pieces;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a tree.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The first two lines of each text, a plain comment, were written anew for this release. From the third line on the texts are the ones that were compiled.
Tested for all 1,516,939: the folder wrote every file, and with the two old lines put back each has the SHA-256 of the text that was compiled.
The comment keeps its two lines, and the compiled files do not hold it.

## To compile them

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A file reads nothing but the modules that it imports and starts no program.
