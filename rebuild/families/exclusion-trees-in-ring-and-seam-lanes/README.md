# Exclusion trees in the lanes of a ring and of a seam

293,659 modules of input 1, `W0AL_..` and `W0TL_..`: 18.4 GB of Lean text out of 29 MB of trees and discs. The program does here what the first program did: it takes one large tree of cuts for each part of a lane, makes certificates of it by a fixed rule, and writes them together with the files that join them.

    bash make.sh W0AL_a_p_z_s22_C5 OUT       one file
    bash make.sh W0AL_a_p_z_s22 OUT          all files of one part of a lane
    bash make.sh @LIST OUT 16                the modules and parts named in the file LIST, one a line, with 16 processes
    bash make.sh all OUT 60                  all files, with 60 processes
    bash make.sh sums OUT 60                 no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. A file takes as long as its whole part, a fifth of a second for most parts, 17 seconds and .6 GB of memory for the largest one. The texts depend on whole numbers and on sums of the three costs 1, .06 and .02, so every machine gives the same bytes. Every text is compared with its SHA-256 (`data/sums.tsv.xz`) before it is written; the end code is 3 when one differs.

## What the files say

`W0AL`: a ring around one point of the configuration space, cut into eight lanes, one for each choice of a sign and one of four types (`a_p_o`, `a_m_o`, `a_p_z` ..); in some of them a few parts use a second form of the test (`o2`, `z2`). `W0TL`: a tube around a point of the seam where three quantities come together, cut into lanes in the same way (`x_b1r_p_t1_z` ..). Each lane is cut into 64 parts, and each part into boxes in five real coordinates, given by whole numbers at a fixed scale. Together the files show: outside of a region that the lane file names (`RegL`), and that other files treat, the equations have no solution in these boxes.

* **Certificates** (`.._s<part>_C<n>`): `cert_s<part>_<k> : chkL box 255 (unpackT ..) = (true, [..])`, computed by Lean's kernel: all tests of a small tree pass on the box, and the smaller boxes in the list are left over. 255 is the set of the labels that are open on a box, all eight, as the bits of a number.
* **Boxes with one more cut** (`.._s<part>_M<n>`): the range of a further complex unknown is covered by discs (`Lsq`, `tree6`), and for each disc one computation closes the box (`ball`); together they close it (`lamKill`).
* **Joins** (`.._s<part>_G<n>`): `ok_s<part>_<k>`: a box is done when its certificate is right and all its left-over boxes are done; `oks_<part>` is this sentence for the box of the whole part.
* **Lane files** (`.._S`: the test of the lane, its region, the lemma that joins boxes) and **lane theorems** (`.._T`: the sentence for the whole lane). These, and 558 files of certificates that were cut into smaller files later, are not made by the rule; they come as texts in `data/texts.tar.xz`.

## The rule

A tree of cuts closes a box: it halves one of the five intervals, or tests labels, or ends in a region test. The kernel cannot check a large tree in one step, so it is cut into certificates: from the bottom up, wherever the tests of a piece would cost more than the limit of the lane, the dearer half becomes a certificate of its own. The exact words stand at the head of `program/lanes.py`. So neither the boxes of the certificates nor their numbers are stored: they follow from the box of the part and its tree.

* `program/lanes.py`: the rule, and the texts of the three kinds of files;
* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/trees.xz`: the trees, one stream a part; `data/discs.xz`: the discs;
* `data/parts.tsv.xz`: for each part its box and its places in the tables;
* `data/lanes.json`: for each lane the limit, the costs and the fixed lines of its files;
* `data/sums.tsv.xz`: module and SHA-256 of its text.

The searches that found the trees are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## Same bytes, neutral head

Every one of the 293,659 files was written by this folder and has the listed SHA-256. The texts have a neutral head: the first line, a plain comment, named a folder of the first maker, and that was taken out for this release. So the sums are not those of the list of the Lean sources; for every file that the rule writes it was tested that with the old first line put back it has the SHA-256 of that list. Lean does not store this comment, but it stores line numbers: in all 293,659 files the code begins on the same line as in the text that was compiled, and the whole text has as many lines (counted with the old first line put back).

All files together, written in 5,505 calls of `make.sh`, one for each part, took 1.2 processor hours (89 seconds with 52 processes). 192 files, by lot, one of every kind out of each of the 90 lanes and their second forms, came out the same in a bare Debian 13 (Python 3.13.5) on AMD Zen 4 and on Intel Sapphire Rapids. With one changed number in the rule the program says that the text differs, writes nothing and ends with code 3.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1 -DElab.async=false` on the command line. A file reads nothing but the modules that it imports and starts no program. The certificates of the lanes `o` take the kernel minutes each.
