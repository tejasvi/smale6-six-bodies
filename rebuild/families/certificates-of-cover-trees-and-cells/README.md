# Certificates of cover trees and cells

574,030 modules of input 1, whose names have the form `<tree>_<number>` (`B48..`, `B864..`, `BX48..`, `BX52..`, `CmhB..`, `HH5..`, `SX55..`): 19.7 GB of Lean text out of 34 MB of codes. `names/` has all names, grouped by the closing files that use them.

    bash make.sh B864Zp002_2 OUT               one file
    bash make.sh B864Zp002 OUT                  all files of one tree
    bash make.sh @LIST OUT 60                    the modules of the file LIST, one a line
    bash make_many.sh NAMES OUT 60               the same for the file NAMES
    bash make.sh all OUT 60                      all files, with 60 processes: one minute
    bash make.sh sums OUT 60                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its
published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

There are 3,612 trees. A tree starts from one box in five real coordinates, given by ten whole numbers at a fixed scale, and cuts it into smaller boxes. The boxes of the files `CmhB..` have six coordinates
and twelve numbers. In the files `HH5..` and `SX55..` a tree has many first boxes (cells), 27,103 in all, and piece number n of cell c is called c<c>_k<n>. There are 34 million pieces. For the piece number k a file has

* `box_c<k>`: the box;
* `tree_c<k>`: a small tree of cases, packed into one number or written out;
* `cert_c<k> : treeCheck .. box_c<k> m tree_c<k> = (true, [..])`, computed by Lean's kernel. `m` is the set of the labels that are still open on this box, as the bits of a number (255 = all eight).

The test goes through the tree of cases. At a cut it halves one of the intervals. At a test, a computation in whole numbers has to pass on the box; then the labels of its mask are done there. An
end is allowed where no label is open, where the box passes a region test, or where the box is left over. `true` says that all tests passed, and the list holds the boxes that are left over, each with
its open labels. Most of them are pieces of the same tree again, with higher numbers; some are done by other files.

The files that join a tree (`..Glue`, `..GlueP<n>`, `..GlueS<n>` and their like) stand in the folder joins-of-cover-trees-and-windows. There a box of the tree is done when its certificate is right and all its left-over boxes are
done. The folders certificates-of-covers-in-five-parameters and certificates-of-cover-trees-and-windows have files of the same form from other trees, written by the same program.

## How the program works

The pieces are numbered in the order in which they are left over, beginning with the first box as piece 0. So the boxes, the open labels and the lists follow from the first box and the codes of the
trees of cases alone.

* `program/certificates.py`: from the first box and the codes to the pieces and the texts; the letters of a code are described at its head;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`: one stream a tree, the codes of its pieces;
* `data/trees.tsv`: for each tree the places in the tables, the numbers of files and pieces, the first box;
* `data/plans.xz`: for 60 trees, which file holds which pieces and in which form; in all others the files hold the same number of pieces one after the other;
* `data/forms.json`: the 53 forms: the fixed lines before and behind the pieces and the wording of a piece;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a tree.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Neutral head

The first lines of each text, a plain comment, were written anew for this release. Below it the texts are the ones that were compiled. Tested for all 574,030: with the old comment put back each has
the SHA-256 of the text that was compiled. The comment keeps its number of lines, and the compiled files do not hold it.

## Tested

The folder wrote every one of its files in a bare Debian 13 (python 3.13.5, nothing else), and the SHA-256 sums of the files on the disk are the ones of `data/sums.tsv.xz`. A process takes up to one GB of memory.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program.
