# Tubes out of boxes and rough zeros

One program writes 2,473,584 Lean texts of 24 packages, byte for byte: `P55L`, `P55N`, `P55E` (1,041,530 files: one solution in a tube over a box, box after box) and `P55QT`, `P55QM`, `P55Q` and 18 smaller ones (1,432,054 files: the tests that exclude these solutions). Packed as texts they are about 300 GB; here they come out of 2.6 GB of tables. 432 small files that belong to them stand beside it as texts (`texts/`, `texts.list`). All of them are used in input 3.

## What the files say

The system has eight unknowns (`a`, `rho2`, `rho3` and five numbers of the kind) and three real parameters. Five kinds of coordinates (A, B, C, D2, D1; the last three with a sign) keep the equations regular beside a curve of poles; the formulas stand at the beginning of `program/tubes.h`.

| names | files | content |
|---|---|---|
| `P55L.<set>.A<cell>_b<branch>.S<solution>`, `.._<n>` | 636,619 | up to twelve boxes along one solution of one cell. For the box `r<k>`: centre and half widths, the centre polynomials of the tube, the inverse, sixteen radii, eight rectangles, all as whole numbers over 2^64; `r<k>_ok`: the integer test, evaluated by the kernel; `r<k>_tubeC`: at every point of the box there is a solution in the tube, it lies in the rectangles, and it is the only one in the tube. The sets `LWB..` are slanted or bent boxes with coordinates of their own; there `r<k>_tubeBd` says the same for the equations at the point (Re p, Im p, s) that belongs to them |
| `P55N.<group>.M<first box>` | 399,837 | the same for finer boxes inside of larger ones |
| `P55E.S<slab>.M<first box>` | 5,074 | four slabs at the end of the curve, earlier form of the text; `r<k>_tube`: at every point of the box there is a solution in the rectangles, the only one in the tube |
| `P55QT.<group>.K<n>`, `P55QC..` | 853,136, 3,107 | for one to some eight such boxes the tube once more, its centre polynomials in decimal digits, and a tree of cuts with its leaves; the kernel evaluates every leaf; `r<k>_tb`, in some groups `r<k>_th` or `r<k>_tn` (by the kinds of leaves): the test of the box answers yes |
| `P55QM.<group>.K<n>`, `P55QCM..` | 496,875, 7,702 | the same with leaves of further kinds; `r<k>_tn`, `r<k>_tg`, in one group `r<k>_th`: every leaf of the tree passes |
| `P55Q.<group>.K<n>`, `P55QTb..`, `P55Qh..`, `P55QV..`, `P55QMb..`, `P55Qn..`, `P55QX..` | 65,360, 1,683, 544, 44, 38, 12, 1 | the same, one box a file: the first groups and the hardest boxes; `r<k>_tb`, `r<k>_tn`, `r<k>_tg`, `r<k>_th` (by the kinds of leaves): every leaf of the tree passes |
| `P55Kb`, `P55Fb`, `P55WOb`, `P55Kbb`, `P55WYb`, `P55WVb`, `P55Gb`, `P55WUb`, `P55WXb` (`.S<slab>.K<n>`) | 676, 253, 60, 50, 24, 15, 14, 5, 5 | the same for boxes of the first cover; where a file holds the zero and the inverse in digits, `r<k>_rec`: the decimal digits are those of the centre polynomials that follow from them |
| `P55Qe.<group>.K<n>` | 2,450 | boxes next to p = 0: `r<k>_td`: the test of the distance to a limit point |
| `P55E.C<slab>.G<n>` | 161 | for the boxes of some thirty files `P55E.S..`: the solution itself lies in the tube (texts) |
| `P55L.S<slab>.L<n>`, `.F<n>` | 271 | the tubes of the four slabs hold no solution that belongs to an end, in the sense said below the table (texts) |

What these tests mean is proved in the library (`Q12R`, `Q12M`) and used by the files above them (`P55X`, `P55XV`, `P55XU`, `P55XT`, `P55L.S..`): no solution in the tube with 0 < |p| < 1, s > 0 and positive real `rho2`, `rho3` belongs to an end with the signs of the core (D14 = i s D01, D24 D01 = - D14 D02, D34 D01 = - D14 D03), for either sign of the lift. Ends with other signs are treated elsewhere.

## How a text comes about

1. The table gives a box, the kind and a start: sixteen rough numbers with mostly three digits, or `=`: the zero of the box before.
2. Newton steps lead to the zero at the centre of the box, with 33 digits, or with 66 where an error estimate or a rounding close to one half asks for it. The zero and the inverse of the Jacobian are rounded to multiples of 2^-64.
3. From there on whole numbers only: the zero as a polynomial of degree 6 over the box, the inverse as one of degree 3, by Newton steps on polynomials (`program/taylor.h`, the same integer arithmetic as in the Lean files).
4. The radii: the smallest that pass the test, times 9/8, 33/32 or 2 (a letter in the table), plus 2, sixty rounds in double arithmetic in a fixed order.
5. The rectangles, then the text: the frame and the lines of a tube stand in `data/forms.txt`, the numbers are put in.

A file of the exclusion packages is kept in the table as its own lines with holes: the program fills in the centre polynomials and the radii (about nine tenths of such a text), the leaves of the tree stay as they are.

## Tables

`data/<package>/<group>.tsv.zst`, one for each group; what the fields mean is written in `program/tables.h`. `data/directions.tsv.zst`: nine numbers for each slanted or bent map. `data/forms.txt`: the forms of the texts.

## Use

`bash make.sh MODULE OUT` writes one text, `bash make.sh PACKAGE.GROUP OUT` all texts of a group. Needed: g++ (C++17, x86-64, with libquadmath) and zstd. The program reads nothing but this folder (`INPUTS.tsv`: none).

`zstd -dc data/P55N/LW100p.tsv.zst | build/tubes data/forms.txt build/directions.tsv check 0 1` prints the SHA-256 of every text of a group and writes no file.

## What repeats, and why

Every text comes out the same on every x86-64 processor. The doubles of the Newton steps only have to lead to the right zero; what is rounded has 33 or 66 digits. The radii need plain IEEE doubles without fused operations, therefore `-ffp-contract=off` in `make.sh`. Tried with g++ 15.2 on AMD (Zen 4, Zen 5) and Intel (Sapphire Rapids) processors.

## Time

0.01 to 0.04 s for one box on one processor, 0.1 to 0.4 s for a file; all files some 130 processor hours.

## What was compared

The program as it stands here wrote every one of the 2,473,584 files once more, in a bare Debian 13 (g++ 14.2), and the SHA-256 of every file is the one in the list of the library's sources: 2,473,584 of 2,473,584. The same holds for a draw of 283 files on an Intel processor and for 136 files with builds without optimisation, with other levels and for processors with AVX-512. The 432 small files were compared one by one.

## What Lean reads

Only the imports. Options: `--threads=1 -Dlinter.all=false -DElab.async=false`. A file takes seconds to a few minutes and up to 3 GB.

The first comment of each file is stored in the compiled file; it names the makers of the programs by their short names and is left as it was.
