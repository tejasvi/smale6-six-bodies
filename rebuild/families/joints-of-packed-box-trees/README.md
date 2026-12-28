# Joints of packed box trees

This folder writes 4,706 Lean files byte for byte: all modules whose names begin with `SQ0HG` (4,593) and `SQ2HG` (113). They belong to input 1, below the theorem `NSVSQhFinalP21_v4`. As texts they are 6.5 GB, here they are one short program and a table of 0.5 MB.

## What a file says

A *box* is a product of five intervals: for a number `s > 0` and for the real and imaginary parts of two complex numbers, in units of 2^-40. The statement about a box is

    KillQ0Hi B  :=  KillOKSQh (1/2) 8 64 ExclL7 B

that is: no point of the equations in question (a *D-form point* in the disk of radius 1/2, with a ratio of masses between 8 and 64) that lies outside the region `ExclL7` has its five coordinates in the box `B`.

Such statements are proved for small boxes by certificates, the modules `SQ0HK_<unit>_m000`, `_m001`, .. and `SQ2HK_..` (389,372 in all with `SQ3HK_..`; they are not in this folder and go out as texts). A certificate holds a box, a tree that cuts it into numbered pieces, and tests on the pieces, sixteen at a time or fewer. The files here join them. A file is made of 4 to 150 *units*; each unit is a box:

| name in the file | what it says |
|---|---|
| `leaf_<certificate>`, `root_<certificate>` | piece `j` of a certificate is excluded because its test says yes; so the whole box of the certificate is excluded |
| `T_<unit>`, `uroot_<unit>` | the tree that cuts the box of the unit into the boxes of its certificates; so the box of the unit is excluded |
| `ui_<unit>` | for 12,294 of the 30,472 units: one small tree with the tests inside, checked in this file, without a certificate |

The proofs run through the numbers of the pieces by halving. That is why the texts are long: they hold one line for every piece and for every cut.

## How to call it

    bash make.sh SQ0HG0n0000 OUT          # one file
    bash make.sh @names.txt OUT           # all files of a list
    bash make.sh --all OUT 3 16           # the share 3 of the 16 shares 0 to 15, to run many calls side by side
    bash make.sh --sums                   # writes nothing, prints the SHA-256 of every text
    bash make.sh --names                  # only the names

It needs Python 3.8 or later without further packages, and `zstd`. It reads nothing outside this folder. All files together take about two minutes of one processor.

## The tables

`data/units.tsv.zst` has one line for each unit: its name, its box, the packed tree, and for each certificate the number of its pieces; `program/write.py` explains the fields at its beginning. `data/styles.json` holds the three forms of the first lines of a file; `data/new_sums.tsv` see below. Everything else follows from these numbers. They were read out of the finished texts.

## Same bytes

With the first comment as it was, all 4,706 files were written with this program and compared with the published list of SHA-256 sums of the Lean texts: 4,706 are the same.

**Neutral head.** That first comment, two lines, named a place on the maker's machine. Here it is neutral, and nothing else is changed: the same number of lines, the same code. It is an ordinary comment (`/- .. -/`), which Lean does not keep in the compiled file. So the files that `make.sh` writes have other sums than the published list. `data/new_sums.tsv` gives for every module the published sum and the sum of the file as it is written here.

## Compiling

`lean -DElab.async=false -o X.olean X.lean`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
