# Joining files of cover trees and windows

314,066 modules of input 1: the files that join the certificates of the folders certificates-of-cover-trees-and-windows and certificates-of-cover-trees-and-cells to statements about whole boxes.
90.6 GB of Lean text out of 212 MB of tables. `names/` has all names, grouped by the closing files that use them.

    bash make.sh Kck10wannR115e4e7W68Glue OUT    one file
    bash make.sh @LIST OUT 60                    the modules of the file LIST, one a line
    bash make_many.sh NAMES OUT 60               the same for the file NAMES
    bash make.sh all OUT 60                      all files, with 60 processes: five minutes
    bash make.sh sums OUT 60                     no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its
published SHA-256 (in `data/rows.xz`); the end code is 3 when one differs. A process takes up to 6 GB of memory for the largest tree (9 million pieces), as a rule less than one;
`all` with 60 processes needs up to 80 GB for some minutes.

## What the files say

A tree starts from a box in five real coordinates (six in the files `CmhB..`; from many boxes, the cells, in `HH5..` and `SX55..`) and cuts it into pieces; the certificate `cert_c<k>` of piece number k, computed by Lean's kernel, says that all tests of
a small tree of cases pass on the box `box_c<k>` and which smaller boxes are left over. Here the conclusions are drawn.

| files | number | content |
|---|---|---|
| `..Glue`, `..GlueP<n>`, `..GlueS<n>`, `..GlueV<n>`, `..GlueG<n>`, `..Glue_<n>` | 230,569 | for each piece k the theorem `ok_c<k>`: no point of the equations outside the regions that other theorems treat lies in `box_c<k>`; from the certificate by the soundness theorem of the test and from the same statements about the boxes that are left over, so the pieces come from the last to the first. A large tree is divided among many files. The last one ends in the statement `root_..` about the first box. Where a box is done elsewhere (`xbox_<j>`), the statement about it is a hypothesis `hext_<j>` |
| `..WP<n>` | 69,868 | for some of these boxes `xbox_<j>` (windows): certificates and joining theorems of a small tree of their own, one after the other |
| `..Final` | 13,629 | from the windows and the tree to the statement about the first box without hypotheses |

## How the program works

The pieces are numbered in the order in which they are left over. So for every piece its box, its open labels and the pieces below it follow from the first box and the codes of the trees of cases; all
theorems of a tree have one wording (with no box left over, with one, with more), and a file is a head, the theorems of its pieces, and an end.

* `program/certificates.py`: from the first box and the codes to the pieces and the certificates;
* `program/joins.py`: the tree with what lies below each piece, the joining theorems, the windows, the closing files;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/codes.xz`, `data/trees.tsv`, `data/plans.json`: the codes of the pieces of 201,338 trees and which certificate file holds which piece;
* `data/rows.xz`, `data/blocks.tsv`: one line a file: its tree, the running text it has, which pieces it treats (subtrees or stretches), the codes of its windows, its SHA-256;
* `data/forms.json`: the running texts;
* `data/new_sums.tsv.xz`: module, SHA-256 in the list of the Lean sources (with the first comment as it was compiled), SHA-256 of the text as this folder writes it.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test.

## Neutral head

The first comment of each text was written anew for this release, with as many lines as before (some files had two comments, one after the other). Below it the texts are the ones that were compiled.
Tested for all 314,066: with the old comment put back each has the SHA-256 of the text that was compiled. The compiled files do not hold the comment.

## Tested

The folder wrote every one of its files in a bare Debian 13 (python 3.13.5, nothing else), and the SHA-256 sums of the files on the disk are the published ones.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports (certificates, other joining files, the soundness
theorems) and starts no program.
