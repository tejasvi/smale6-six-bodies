# Contacts of leaves at single points

A program with its tables. It writes 4,168 Lean files `MFI1O..` of input 33; they stand below the theorem `D3ASM1.LastThmR23`. `names/contacts.txt` lists them. They import the leaves `RCF1W..`, which the folder `leaves-fold-strips` writes.

## What the files say

The strips along a fold of the solution set are covered by leaves. A leaf is a box in two parameters and a third one, measured from the fold, together with a neighbourhood of one solution over this box, or of two solutions that run together at the fold. Leaves that touch have to hold the same solutions over the parameters that they share. For this it is enough that these common parameters are connected, and that at one point of them one solution lies in both leaves. A file shows that for up to 300 pairs of leaves:

* `T<i>`, `o<i>`, `w<i>`, `p<i>`: the leaves of the file, the theorem of each, whether it holds one solution or two, and which leaves belong to the same piece of the fold (the same polynomial);
* `P<j>`: a certificate at one point. One whole number packs 186 others: the point, the value of the polynomial there, nine complex numbers (the solution of nine equations), a radius, and an approximate inverse of the matrix of derivatives. `x<j>`: the kernel computes a test on these numbers and it answers yes, so there is a solution within the radius. `a<j>_<i>`: it lies in the leaf `T<i>`;
* `f<a>_<b>`, `j<a>_<b>`: the common parameters of two leaves are connected, or a part of them that is large enough;
* `c<k>`: the result for a pair of leaves: every solution that one of them holds over a common parameter lies in the other, and the other way round; if one of the two holds two solutions, only in the direction from the smaller leaf to the larger one;
* `n<k>`: two leaves have no parameter in common. `l<k>`, `e<k>`: every solution of a leaf that holds two lies in one of two other leaves.

At the end a file lets Lean print the axioms of its results.

## The tables

The 180 numbers of the solution and the inverse are 95 percent of a text. They were computed in double arithmetic, and `program/points.c` computes them again, digit for digit: Newton's method for the nine equations, then the inverse by elimination, all rounded to multiples of 2^-40. So the tables hold for a point only the place, the value of the polynomial, from which earlier point of the file Newton's method starts, and what differs in the last digits.

* `data/files/<number>.xz`: one line a file; `data/index.tsv` says in which table a file stands. The form of a line is described at the head of `program/write_files.py`.
* `data/chart.txt`: the nine equations as a list of 1,634 steps, sums and products.
* `data/sums.tsv.xz`: SHA-256 of every text.

Together that is 41 MB for 4,566 MB of text, with 720,126 points and 749,504 pairs of leaves.

Where the leaves lie very close to the fold, the inverse has entries up to 2^18, and its last digits are the rounding noise of the computer run that made them first. Nobody can compute these digits from the equations; the table keeps them as differences (about one point in sixty). A certificate with other last digits would do as well, but it would be another text.

## Use

    bash make.sh MFI1OQL36_o0 out
    bash make.sh --all list_of_names out 8

`python3` (3.8 or newer, no other library) and a C compiler have to be there; `make.sh` compiles `program/points.c` into a temporary folder. A file takes about half a second, and all of them some two minutes with eight processes.

Every text is held against `data/sums.tsv.xz` as it is written; if one differs, the program says its name and ends with 1.

## Same bytes on every machine

The numbers come from sums, products and quotients of doubles in a fixed order, compiled without contraction (`-ffp-contract=off`); no function of a mathematical library has a share in them.

## Heads

The comment at the head of a file names the program that printed it; this short name has no other meaning.

## Compiling

Lean 4.35.0. The files set `Elab.async` to false themselves; they read nothing but their imported modules and start no program.
