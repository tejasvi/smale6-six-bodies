# Checking files of the apex cones

373,216 modules of input 22, all named `GbP3DC.._S<number>_v1`: 2.0 GB of Lean text out of 4 MB of tables. `names/cones.zst` has all names.

    bash make.sh GbP3DCApexB_K15x26x16x36sfull_S60148_v1 OUT      one file, a second
    bash make.sh GbP3DCApexB_K15x26x16x36sfull OUT                all files of one cone
    bash make.sh all OUT 20                                       all files, with 20 processes: twenty seconds
    bash make.sh sums OUT 20                                      no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) and nothing else, and reads nothing outside of this folder. It only puts whole numbers into fixed wordings, so every machine gives the
same bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs. The texts are the ones that were
compiled, without any change. Tested for all 373,216.

## What a file says

There are 321 cones and parts of cones. For each of them a box in four real coordinates `(t, m, xL, yL)`, given by whole numbers at the scale 2^30, is cut into
smaller boxes, the chunks, 592,729 in all. A data file `GbP3DC.._D<number>` holds, for a few chunks, their trees of cases (`trC_<k>`) and, for the hard ends of
these trees, the box (`boxL_<l>`) and a list of witnesses (`survL_<l>`, `witL_<l>_<w>`). The 29,503 data files are not part of this folder; they come as texts.

A checking file imports one data file. Each of its theorems is computed by Lean's kernel:

* `chkC_<k> : checkConeTree.. b trC_<k> = true`: on the box b of chunk k its tree of cases passes. At a cut one of the four intervals is halved; at an end a test in
  whole numbers passes on the box.
* `chkHead_<l> : checkLeafB8QEHead.. boxL_<l> survL_<l> = true`: on the box of the end l each of the 128 choices of signs is excluded by a test or stands in the list
  `survL_<l>`.
* `chkWit_<l>_<w> : checkLeafB8QEOne.. boxL_<l> witL_<l>_<w> = true`: for choice w of the list a test with an 8 x 8 matrix and eight weights, both from the witness, passes on
  the whole box: in each row the weighted sum of what is left of the identity after the product with the matrix stays below the weight of that row. In many
  files the eight rows are theorems of their own (`r_<l>_<w>_<row>`), and `chkWit` puts them together.

Where the name of a test ends in `M5`, some square roots and quotients are computed with other scales. The files `.._Asm_v<n>` put the theorems of a cone
together; they come as texts.

## How the program works

* `program/write_files.py`: the command above; the columns of the tables are described at its head;
* `data/cones.tsv`: for each cone the places in the tables and the numbers of files, chunks, ends and witnesses;
* `data/pieces.xz`: one stream a cone, for each file its data file and which theorems it holds, then the boxes of the chunks;
* `data/frames.json`, `data/wordings.json`: the 10 forms of the first and last lines, the 216 wordings of a theorem;
* `data/sums.tsv.xz`: module and SHA-256 of its text, one stream a cone.

The searches that found the trees and the witnesses are not part of this folder. Nothing hangs on them: the kernel runs every test again.

## To compile them

Lean 4.35.0; the options are in the texts, `--threads=1` on the command line. A file reads nothing but the modules that it imports and starts no program.
