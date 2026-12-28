# Trees of squares over parts of boxes

These are texts, not a program. `texts.list.zst` holds all 4,938 module names, sorted; `MAP.tsv` has one pattern that meets them all. Each text has its SHA-256 in the list of the Lean sources.

## What the files say

Each file belongs to one box of parameters and one root (its name tells the box, the root `k<n>` and the running number `M<n>`). It treats one or several parts of the box. For each part it shows that no lead point over the part has its root in the given disc. The proof is a tree of squares in the plane: every square is closed by computations of the kernel with whole numbers, and the last theorem `ex` of each part joins them.

A file `NPF.<box>_k<n>` puts the parts of one box and one root together again.

## Size

About 800 KB plain for each text. Packed, some 1 GB for all: two texts took 185 KB each (`zstd -19`), six others some 240 KB each (`xz`), which gives between 0.9 and 1.2 GB. The two texts have the SHA-256 of the list. The others were not compared here.

## Stored head

The module comment names the program that wrote the text and the short name of its maker. It stands in the compiled file too and stays as it is.

## What Lean reads while it compiles such a file

Only the file that it imports, `S0EY.JointV1`.

## How they were written

By a program that cuts the box into parts and searches the tree of squares with whole numbers. The program is not part of this folder.
