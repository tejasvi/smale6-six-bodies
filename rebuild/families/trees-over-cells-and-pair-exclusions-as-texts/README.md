# Trees over cells with one solution, and exclusions of close pairs: 32,270 files as texts

These are texts, not a program: short files, 120 MB in one pack. `texts.list` names all of them, `MAP.tsv` the three kinds. Each text has its
SHA-256 in the list of the Lean sources.

## JDPK and S716JD: trees over cells (14,505 files)

A cell is a box of three parameters with a tube round one solution of the ten chart equations. The files of the cells (`P<k>`) are written by the
program folder `cells-around-one-solution-three-parameters`. Here stands what joins them:

* `<package>.Z.<run>.S<j>`, `.Q<j>`, `.Tree`: a binary tree over the region of the parameters. Each node cuts a box in two. A leaf is a cell of a
  file `P<k>`, or a box outside the region. At every cut a test at one point shows that the cells on both sides follow the same solution
  (statement `OkT`, every leaf and every bridge leaf passed its check). The last file of a tree, `Tree`, has the theorem `all`: over the whole
  region there is one continuous solution, and at every zero near it the three real inequalities `TriHoldQ` hold.
* `JDPK.<name>V<n>`: the kit of the charts (equations, regions, the test of a cell, the tests behind `TriHoldQ`, the point test of the trees).
* the other files join such trees to one piece over a larger region, or give the raw disc of a solution at one mass (names with `J`, `FM`, `ND`).
  205 files `P<k>` are here too: their cells are tiny and their numbers have more digits than the program of the cells writes.

## SCPK: exclusion of close pairs (17,765 files)

One file for one certificate of two close solutions (the certificate itself is an imported data file). `kill`: every zero of the pair lies in a rest
box that is excluded. `kill_lpq`: the same handed on for the lifts of both members. Written by a script from the data of the certificate.

## What Lean reads while it compiles such a file

Only the imported modules.

## Changed comments

neutral head: in one file, S716JD.J99C1V1, an internal remark was taken out of one comment. The number of lines is the same and no code was
changed; the sum of this text is therefore not that of the list. All other texts are byte for byte those that were compiled.
