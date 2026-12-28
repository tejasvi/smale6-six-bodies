# Boxes of the low corner: 80,619 files

One program writes 80,619 Lean files `PieceB1.*`: 75,397 certificates of single boxes and the 5,222 files above them. 29 files of the same family are written by hand: 13 of them stand in the library, 16 are named in `MAP.tsv` as library.

## What is proved with them

The theorem `EP1G1.PieceB.census_piece_b`: masses 1, rho0, rho1, rho2 with 1 <= rho0 <= 4, rho0 <= rho1, 362 <= rho2, 1024 rho1 <= 35 rho2, away from two small regions that other theorems count. For all cube roots of unity, every solution y in C^4 other than 0 of the four leading equations y_i^2 = l_i(y) has g(y) other than 0.

The region is cut into boxes. The equations have at most 15 solutions other than 0 (class ww2: 14). The program finds them with 60 digits at the centre of the box, puts a ball around each, and rounds everything to whole numbers at scale 2^80. Lean's kernel then computes with these whole numbers that each ball holds a solution for every mass of the box, that the balls are disjoint, so that they hold all solutions, and that g is not 0 on them. Nothing about the search enters the proof.

* Part 1, outside a neighbourhood of a double root: chart (s, alpha, eta), 8,917 boxes, 5 files a box (one for each choice of the cube roots).
* Part 2, inside it: chart (q, w, p), a tree of boxes for each choice; the sets main (30,543 files), corner (30) and edge (239).

## Use

    bash make.sh MODULE OUT       one file (a file above the boxes brings the others of its class)
    bash make.sh ABOVE OUT        the 5,222 files above the certificates, 12 seconds
    bash make.sh ALL OUT 32       everything, about 70 processor hours

Python 3 with `mpmath` (tried: Python 3.14 with mpmath 1.3.0, without gmpy2); `PYTHON=...` chooses another interpreter. A certificate takes about .6 seconds in part 1 and 5 to 12 seconds in part 2. No start values are needed. Every number that is printed comes out of arithmetic with 60 digits, which is the same on every machine; ordinary floating point only picks some starting points for Newton's method (class w1) and ends iterations that cannot succeed.

## Data

* `data/part1_boxes.tsv`: the boxes of part 1. How they lie in the tree follows from their coordinates.
* `data/tree_<set>_<class>.tsv`: the trees of part 2: path (capital letter = lower half), number, box, and for a box without certificate the reason why it needs none. For a box with one the line also keeps which of several tests was used, so that the files above can be written without computing the certificates again. The program compares it when it writes the certificate.

The boxes were found by halving until the certificate passed. The four small trees `tree_edge_11`, `w1`, `ww`, `ww2` were read back out of the Lean files of the proof.

## Same bytes

All 5,222 files above the certificates have the SHA-256 of the list of the Lean sources; so have all certificates that were drawn by lot and written again (1,509 of 75,397, no other sum). The head comment `/-! .. -/` of a file names its first maker and program. Lean stores it in the compiled file, so it stays as it is.

## Lean

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A certificate needs only the files that it imports; Lean reads and starts nothing else.

`make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).
