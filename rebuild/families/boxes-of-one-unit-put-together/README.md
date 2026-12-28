# Boxes of one unit, put together

A program with its tables. It writes 1,872 Lean files of two kinds. Both put closed boxes together, two halves at a time:

* 418 files `X1CertU_<charts>_<unit>`. They stand below the closing file `CaseIpB2SliceFinalTop_v14`; the 67,457 files `X1CertP_<charts>_<unit>_<number>`, which they import, are written by the folder `boxes-closed-by-coded-trees`.
* 1,454 closing files, listed in `names/closing-files.txt`: 1,277 files `G2Cert_<chart>_<root>_top` and 177 files `T39WCU_<chart>_<root>`. They import the files `G2CertP_..`, `G2CertQ_..` and `T39WCQ_..`, whose coded trees are written by the folders `boxes-closed-by-coded-trees-..`. (108 more files of these names have another form and stand among the texts.)

## What a file says

A box is given by four real parameters of a chart, as eight ends, two for each parameter, in whole numbers in units of 2^-40. That it is closed is the statement `BoxClosed_<chart>`: a tree of certificates over the box passes the test of the chart. What a closed box gives stands in the theorem `boxClosed_<chart>_sound` of its chart, in another file: the equations of the chart have no solution at a point of the box that meets the conditions of that theorem; its complex coordinate lies in a disc of stated radius around 0, and in some charts there are further conditions, for example that a second coordinate lies in a disc, or that a named expression is zero or is not zero. The files with coded trees close small boxes; the files of this folder join them:

* a box is halved in one parameter, both halves are closed, so the box is closed (`boxClosed_split0` to `boxClosed_split3`): theorems `g<k>`, or `c<u>_g<k>` and `c<u>t<k>` inside the unit number `u`;
* `u<u>` in a closing file: the unit number `u` of the root box is closed; `r<k>`: a part of the root box made of units; `root_<name>`: the root box is closed. In the files `T39WCU` the units are not joined, and some of them may be missing: other files close these in another way and join them;
* `n<k>` in the files `X1CertU`: the same in the words of the chart to which the unit belongs, `NoKBox`: the system of that chart has no solution at a point of the box that meets the conditions of its own theorem `boxClosed_<chart>_sound` (the statement also has a set of exceptions; it is empty in these files). Such a theorem comes from a closed box (`nok_of_closed_x`) or from the two halves of a box (`noK_split`); here the halves may have been closed in different charts, and in 20 files some of them by theorems of other files (`C1SeamCertB_..`). The last theorem, `nok`, says it for the box of the unit.

## The tables

Every box of a file follows from one box by halving, and every theorem names only the theorems of the two halves. So a file is a tree, and the table holds it as one word, a letter for each box. What the letters mean stands at the head of `program/unit_text.py` and `program/closing_text.py`.

* `data/units.txt.xz`, for the files `X1CertU`: 1.1 MB for 2,085 MB of text. A line has the name of the file, the number of its piece files, the eight ends of the box, the charts (lines of `data/charts.tsv`), the word and, in 20 lines, the names of theorems and files from elsewhere.
* `data/closings.txt.xz`, for the closing files: 0.6 MB for 905 MB of text. A line has the name, the first lines of the file as they stand, the eight ends of the root box, the names of the statement and of the halving lemma, the last lines, names of theorems from elsewhere, the word, and three marks (see `program/closing_text.py`).

## Use

    bash make.sh X1CertU_X1MixG2MRPH1_mrphR3_u129_u1 out
    bash make.sh T39WCU_G2MRPLS1_g2r_m2rplL3_u34_u0_lo_u1 out
    bash make.sh --all list_of_names out 8

`python3` (3.8 or newer) has to be there, nothing else. Most files take a fraction of a second, the largest one (81 MB) about one second, and all 1,872 together some ten seconds with eight processes.

Every text is held against `data/new_sums.tsv` as it is written; if one differs, the program says its name and ends with 1. Only whole numbers are used, so the bytes are the same on every machine.

## Neutral head

A text begins with a plain comment `/- .. -/` that names the program that wrote it. In the texts as they were compiled this line also named a folder of ours; here it is shorter, with the same number of lines, and nothing else is changed. Lean does not store a plain comment, so the compiled file is the same. `data/new_sums.tsv` has for every file its name, the SHA-256 of the text as this program writes it, and the SHA-256 of the text as it was compiled. With the old lines in their place all 1,872 texts have the second sum.

## Where the trees come from

A search cut the boxes until every part was closed. It is not part of this folder, and nothing depends on it: Lean checks every step.

## Compiling

Lean 4.35.0. The files set `Elab.async` to false themselves (two do not: `G2Cert_G2WedgeRNI2_brni1_top` and `G2Cert_G2WedgeRPH1_brph1_top`); they read nothing but their imported modules and start no program.
