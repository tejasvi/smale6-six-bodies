# One cell of the proof, whole: its box files as texts, and the planners that Lean starts while it compiles them

The files of this folder belong to inputs 30 and 31 of the closing statement: one cell of the parameters xi, eta, s, cut into boxes, with a pattern of two signs for each.
The masses are 1, x = xi^2 and y = eta^2, and s is the parameter of the curve.
`MAP.tsv` has one line for each package of names, with the number of its files and what such a file says.

## What is here

| | |
|---|---|
| `MAP.tsv` | 230 lines, 1,210,808 names of the list; 844 of them (`SCLeaf1` outside `SCLeaf1.K40Q`) serve input 33 |
| `data/texts.tar.zst` | 1,210,841 Lean texts in one pack of 359 MB (5.8 GB unpacked), path `A/B/C.lean` for the module `A.B.C`; the other 24 names of the map stand in the library of the release, and 57 texts of the pack (`C65S`, `C65P`) have their line in the folder `tiles-sheets-and-tubes-on-parts-as-texts` |
| `texts.list.zst` | the names of the texts, one a line |
| `make.sh` | `bash make.sh MODULE OUT` takes one text out of the pack; `zstd` may then say `Write error .. Broken pipe`: this only means that `tar` has found the text and stopped reading, the text is whole |
| `NEUTRAL_HEADS.tsv.zst` | the 57,110 texts with a changed head comment: module, SHA-256 before, SHA-256 after |
| `program/put_planners.sh` | one call that builds the planners and lays them, with their starters, where Lean looks for them |
| `program/planners/` | the sources of all planners, a script that builds them, the SHA-256 of the programs with which the proof was made |
| `program/starters/` | the small shell texts that a command starts, and the table command, starter, program |
| `samples/` | three texts as `make.sh` writes them |

The three files with the ending `.zst` are read with the program `zstd`; `make.sh` uses it together with `tar`.

Most texts are very short: nine of ten are below one kilobyte. A line such as `i41p ..` or `chart_box ..` names a box, and a command of the library does the rest.
The large ones (the packages `K40PBB`, `SCLeaf1`, `SCLK`, `HGM40P`) carry their certificates in the text and need no planner.

What the boxes say, they say for `0 < eta <= xi`: of a box on the diagonal they speak of the half below it. Where a box meets the curve of special solutions or one of the special places of the
cell, its statement can have the hypothesis that no datum lies close to that curve or at that place (`KnE`, made of `NoC2E` and `NoSpotAt`). The packages along that curve and at those places
prove it, and the statement for a whole box (`CellN`), from which the joins are made, has no such hypothesis.

Besides the library and each other, the texts import some ten thousand files of other folders of this release (`T49LH`, `T49RH`, `TRICFk40`, `S0SF`, `C65W`, `T49KK`, `T49RP`, `T49LC`, `PK2C2..` and
smaller ones); the map of the release names them.

## What Lean starts while it compiles these files

787,600 of the files (65 percent) import a command module of the cell. Most of these commands start a program, a **planner**, and read its output: a search tree with numbers. Out of the
plan the command builds the proof term, and the kernel checks it. A planner is no part of the proof. A wrong plan is refused; a missing one leaves the file without
its theorem.

To compile such a file:

1. `bash program/put_planners.sh OUT/lib 40` builds the planners and lays them, with the small shell texts that start them, beside the compiled files of the library in `OUT/lib`
   (a folder of `LEAN_PATH`). It needs `LEAN_HOME`, `MATHLIB_PACKAGES`, `g++` and `ld` (`program/planners/README.md`, point 3), and in `OUT/lib` the compiled files of the modules in
   `program/planners/NEEDED_LIBRARY.tsv`; some seven minutes with 40 to 60 processes, 35 GB of memory and 10 GB of disk. A planner that cannot be built stops it with its name, and then
   nothing is laid.
   The modules of `program/planners/NEEDED_LIBRARY.tsv` that do not lie below your files, but for the three that this folder makes itself, have to be planned and built too; the
   script writes their names, one a line, into `OUT/lib.planners/log/missing.lst`. `python3 rebuild.py plan OUT NAME.. @OUT/lib.planners/log/missing.lst --packs`, with your own
   names again, then `fetch`, `texts` and `build`, bring them into the same `OUT/lib`; then call the script again.
2. compile the file as any other, with the options of `MAP.tsv`.

What the script does can be done by hand: build the planners (`program/planners/README.md`); for each line of `program/starters/STARTERS.tsv` that you need, put the starter under its name
`PACKAGE/name.bin` into a folder of `LEAN_PATH`, make it executable, and put the programs that it names beside it (where the table says "the program itself", the program goes there under
that name).

If a starter has several forms, the one with the largest number in the last column was used for most files. Where no form has a number, the script takes the first, for
`SCLU/plannerU4.bin` the second, which has the longer time limit. The forms differ in time limits, in the order in which settings are tried and now and then in the program that searches; the
kernel checks every plan.

## What comes out the same, and what does not

* The texts are those from which our compiled files were made: each was held against its SHA-256 in the list of the release. The exceptions are 57,110 texts whose head comment named a folder or an
  hour or a word about our work; these words are gone (neutral head), nothing else is changed. They are 46,846 files of `K40CP` (one hour each), all 9,519 of `K40GR`, 341 of `K40GK`, 286 of `K40GC` and 118 in
  14 other packages. Lean stores such a comment, so the compiled files of these texts have another SHA-256 than ours; every theorem and every proof in them is the same.
* 66 of the 67 planners come out of their sources with the SHA-256 of the programs that we used, in one run from nothing (25 of them but for the name of the folder in which Lean lies, which
  `lean.h` writes into them: the script puts a neutral one there, `program/planners/KEPT.tsv` has both sums). The other one, `hgpU2x`, is an older version of the program `hgpU2`; the exact
  wording of one function was not saved, the text here was written again and gave the same answers in 32 of 32 trials (`program/planners/README.md`, point 5).
* The planners work against a clock and take the search that was quickest. On a slower or faster machine another one can win; the file then has the same theorem, with other numbers inside the
  proof, and another SHA-256. We compiled 177 files of this cell, drawn by lot, a second time out of these texts with the same planners: 171 were the same to the byte, 4 had the same theorem
  with other numbers inside, 2 did not finish within the time limit of the test. With planners built by another compiler
  (g++ 14.2 of Debian 13) five more files were compiled three times: all have their theorem; on one machine four of the five were the same to the byte, both times, on another machine none of
  the four. To compare, bring your file into the form in which the compiled files are kept (`checks/stored-form` of the release): the published SHA-256 is the sum of that form, not of what
  Lean writes.
* `SCLK.FolS2` has our SHA-256 only when it is compiled without the option `-DElab.async=false`.
* Lean 4.35.0, Mathlib as in the release. In that draw one file took 223 seconds in the middle, one tenth less than 81, one tenth more than 835, the longest 4,842 seconds, on
  machines that did other work as well. Files without a planner take seconds.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 1,210,808 files 117,641 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
