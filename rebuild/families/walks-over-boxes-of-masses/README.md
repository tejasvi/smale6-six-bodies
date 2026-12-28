# Walks over boxes of masses

This program prints the 58,830 modules `BCL1C<class>.<box>...` of input 33, byte for byte. The number after `BCL1C` is the
class (0 to 31). The second part of a name is a box of three masses, sorted and divided by the largest one, in powers of two:
`m4xm3` = from 2^-4 to 2^-3, `m99` = 0. There are four boxes: the first mass from 0 to 1/8, the second from 1/256 to 1/8, the
third from 2^(-1/2) to 1.

* `T<t>.P<n>` (57,762 files): some pieces of the tree number `t` of the box. A piece is ONE long integer that writes down a walk
  through a tree of small boxes; the theorem says that the walk of the kit (`walkG2` of `Kap8L1.DNWalkG2`, `walkG4` of
  `Kap8L1.DNWalkG4` or `walkN` of `PairForm1.DirN.WalkV1`) returns 1 on it, and Lean's kernel computes that.
* `T<t>.E<k>` (250), `T<t>.End` (719): the pieces of one tree put together: no rank-2 core of the class with sorted masses lies
  in the root block of the tree (half open: the lower ends of the masses do not belong to it).
* `Box` (99): the six trees of a box put together, theorem `direct`.

## What it does

    bash make.sh MODULE OUT          one file, a few seconds
    bash make.sh all OUT LANES       all files, 7.4 GB; some two to four minutes on 16 processors

It prints SAVED trees. It is not the search that found them: that search ran for many processor hours, and its trees are the
tables of this folder. `program/walks.py` takes a walk integer apart into three kinds of streams (the cuts, the heads of the
leaves, the further numbers of the leaves) and puts it together again; `program/print_texts.py` reads the tables;
`program/make_data.py` made the tables out of the finished texts. The blocks `data/b<number>.xz` hold 400 files each;
`data/index.tsv` says which file stands in which block. The bytes of a walk are stored as numbers above 127 (seven bits each), so
that no letters stand in the tables by chance. As texts the family has some 3 GB packed, as these tables 1.08 GB (`DATA.tsv`:
the same tables in one archive).

Test of all files against a list `module TAB SHA-256`:

    python3 -I -B program/print_texts.py data check LIST LANES

## Versions

Python 3.10 or newer, its standard library only; whole numbers only, so nothing depends on the processor. It reads no file
outside this folder (`INPUTS.tsv`: none). Compared: all 58,830 files with Python 3.13.5, the three samples with 3.14.4 too.

## Compiling the files

Lean 4.35.0 with `--threads=1`. A part of the files `P` was compiled with `-DElab.async=false` and a part without it; which file
belongs where was not collected, so `MAP.tsv` has the usual option with a question mark. The other three kinds were compiled with
both options. The files read no data file and start no program while they are compiled.
