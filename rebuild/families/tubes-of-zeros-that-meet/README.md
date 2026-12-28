# Tubes of zeros that meet

The equations of a central configuration of four bodies with two parameters have several hundred complex zeros. These files treat small cells of the parameter plane in which two of the zeros come together. A cell is cut into small boxes; over each box a tube about a zero, or about the two zeros together, is tested in Lean's kernel, and the tubes over neighbouring boxes are fitted together.

These are texts, not a program: 3105 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They are used in input 35, below the theorem of the module `H2bP2FinalV1`.

## Kinds of files

* 12 files `P2NX\.C[0-9a-z]+\.F[0-9]+`: small boxes in which two zeros meet, each packed into one number, and the kernel computes that their tests hold (theorem ok).
* 17 files `P2NX\.C[0-9a-z]+\.(?:L|QF[0-9]+_[0-9]+)`: the lists of the packed files of a cell, and that all their tests hold (theorems hS, hF).
* 3059 files `P2NX\.C[0-9a-z]+\.Q[0-9]+_[0-9]+_[0-9]+`: a part of the tree of boxes over which one pair of zeros is followed: the small boxes fill the part and fit together along its cuts, computed in the kernel.
* 12 files `P2NX\.C[0-9a-z]+\.Q[0-9]+_[0-9]+`: the top of such a tree and the four facts of a valid tube for the pair of zeros over the whole cell (theorem valid).
* 5 files `P2NX\.(?:C[0-9a-z]+|W[0-9]+)\.(?:Extras|Edge_.*|At_.*)`: the finished tubes of a cell as a list for the files above, and single points where one tube passes into another.

The other zeros of these cells, those that stay alone, are followed one by one. Their small boxes stand in 1,715 packed files `P2NX.<cell>.S<k>`, which the program in the folder `packed-cells` writes. The lists `L` name them, so they have to be there before these texts are compiled.

## Size

About 0.03 GB before packing.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
