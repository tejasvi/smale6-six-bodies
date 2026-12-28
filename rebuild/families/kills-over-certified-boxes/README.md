# Kills over certified boxes

This folder writes 268,563 Lean files, all modules whose names begin with `HDP1.KD.`. They are used in input 3, below the module `X12HD.Dg39_3a521155`.

## What the files say

A certificate `c<i>` proves that at every point of a small box of three parameters a system of polynomial equations has a solution, or a pair of solutions, close to given Taylor polynomials; the solution gives the shape and the masses of a group of four bodies (a *block*). The certificates themselves stand in another family, `FLW494.KS.<root>.M<k>` (single solutions, at most six in a file) and `FLW494.K.<root>.M<k>` (pairs, at most three). The files here show that these blocks are harmless: they satisfy the size condition `F2HD.SizeOKb (2528 / 10000)`. It says: *if* the block fulfils its relations (`RG.BK.Rel`) and m5 is a positive real multiple of m1, *then* its energy E satisfies |E|^3 (|m1| + |m2| + |m3| + |m5|) < (sum of |mi mj| over the six pairs)^3, and |m5| is at most 0.2528 of |m1| + |m2| + |m3| + |m5|. A block whose m5 is not real, or negative, satisfies it without more. The set of all blocks with this condition is treated once in other files.

`HDP1.KD.KS.<root>.M<k>` and `HDP1.KD.K.<root>.M<k>` treat the certificates of the file with the same root and number. For each of them:

* `c<i>_pc`, `c<i>_h`, `c<i>_rR`, `c<i>_rI`, `c<i>_X`: its box, radii and polynomials, the same numbers once more;
* `p<i>`: a polynomial of degree 4 for every unknown, with its distance to the Taylor polynomial;
* `t<i>`: a tree that cuts the box into small boxes;
* theorem `k<i>`: `killU .. = true` (single solutions) or `killT leafG .. = true` (pairs), computed by the kernel (`decide +kernel`). It says that on every small box of the tree one of three things is seen in whole numbers: the box holds no point of the region that is needed; the mass that belongs to the solution is not real; or it is real, and for each sign that it can have an inequality between whole numbers gives the size condition. The library theorems `HDP1.KL2.certSetS_kill` (single) and `HDP1.KL2.certSet_killT` (pairs) draw the conclusion for the blocks of the certificate, and for the blocks with the opposite sign.

Letters behind the number (`M4e`, `M4f`, ..) are later runs over other certificates of the same file. Where a file would hold many small boxes there is one file for each certificate (`M4c2`), and a large tree is checked in parts (`M4c2d` the data, `M4c2s0`, `M4c2s1`, .. the parts, `M4c2` the theorem).

## How they are made

`bash make.sh MODULE OUT`. Needed are python 3 (3.9 or later) and the command `zstd`, no other package. The program `program/kills.py` reads the certificates out of the text `OUT/FLW494/..` of the same number, computes the polynomials exactly as the Lean definitions do, finds the tree by halving, and writes the text. The files of one number are written together. `data/groups.tsv.zst` says for every root and number which certificates are used, in which of the forms above the file was written, and the cell and class of the root. `data/cellbox.json` and `data/folds.txt` are the parts of the region without a needed point.

The texts `FLW494.KS.P..` and `FLW494.K.P..` come from another folder of this package, `root-certificates-in-three-parameters` (the certificates out of a box and one root; `INPUTS.tsv`), and have to stand below `OUT`. For the samples they stand in `data/sources`.

`bash make_many.sh NAMES OUT LANES` writes the modules named in the file `NAMES`, one a line; `bash make.sh all OUT LANES` every file whose certificates are there. About .8 seconds a number on one processor.

## What Lean reads while it compiles such a file

The library files `HDP1.KL2D`, `HDP1.KL2J`, `FLW494.EncV2`, `MixTMKitsV5`, `MixTMKitsW192V1` and `WDL1.F.CB.c<cell>`, nothing else.

## Versions

Whole numbers only, plus two divisions of floating point numbers that choose the side to be halved: the same text on every machine tried (python 3.13 and 3.14). Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing. Every one of the 268,563 files was written once by this program, out of certificates that the program of `root-certificates-in-three-parameters` had written, on two kinds of AMD processors, and has the published SHA-256. The head of each file names the program that wrote it first; this folder prints that line as it stands.
