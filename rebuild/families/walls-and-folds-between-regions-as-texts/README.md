# Walls and folds between regions: 3,264 files as texts

Lean files `PieceB1S.*`. They join families of zeros that other parts of the proof found: at the wall between two regions of masses the families of the two sides hold the same zeros, and where two zeros come together (a fold) the boxes and trees around them are one union.

These are texts, not a program. The heads of 3,060 of the files name a small program that wrote them (52 programs, which read the finished files of other families); the others are written by hand or do not say it. `texts.list` names all of them; each has its SHA-256 in the list of the Lean sources. In 39 files working notes were taken out of the head comment `/-! .. -/`, nothing else; Lean stores this comment, so these files and their compiled files have other sums than the list. `data/new_sums.tsv` gives for each of them the sum of the published text and the sum of the text as it lies here. `MAP.tsv` says what each kind of file states. They stand below `D3ASM1.LastThmR23` (input 33).

Size: 109 MB, 22 MB packed.

## How such a file looks

* A part (`F07T`, `F07B`): the boxes of a finished tree and the facts of its tube, in the form that the union needs.
* A joint (`F07H`, `F07J`, `H`, `K`): exact masses, a ball in whole numbers, and `decide +kernel` that the ball lies in the box of the tree.
* A cover (`F07S`, `F07W`, `F01W`, `F02W`): a tree of cuts with whole-number certificates, which shows that the parts fill the region.
* A wall (`DT`, `HBR`, `C9B`, `W12`, `W16`): the two families meet at one exact mass and stay together along the wall.

Lean 4.35.0, options `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles them.
