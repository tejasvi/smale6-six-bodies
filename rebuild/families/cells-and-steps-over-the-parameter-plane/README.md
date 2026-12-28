# Cells, and steps from cell to cell, over the plane of the parameters

The equations of a central configuration of four bodies with two parameters have several hundred complex zeros. In input 35 the plane of the parameters is covered by cells; over a cell every zero is followed by itself, and from each cell to the next there is a step at one common point. These files hold the trees of small boxes over the cells, the finished cells and the steps.

These are texts, not a program: 47169 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They are used in input 35, below the theorem of the module `H2bP2FinalV1`.

## Kinds of files

* 18766 files `HpH2P\.[^.]+\.T[0-9]+`: the trees of small boxes of up to some twenty zeros of a cell: they fill the cell and fit together along their cuts, computed in the kernel.
* 711 files `HpH2P\.[^.]+\.L`: the list of the packed files of a cell or of a group of cells, and that all their tests hold (theorem hS).
* 762 files `HpH2P\.[^.]+\.(?:C[0-9]+|Cell)`: finished cells as records MixCell: the box and the trees of all zeros that are followed over it.
* 14262 files `HpH2P\.E\..*`: a step from one cell to the next (record EdgeOK): at one common point every zero in the tubes of the first cell lies in the tubes of the second.
* 7664 files `HpH2P\.EL\..*`: the same test for a step in which some zeros of the first cell pass into further tubes beside the second (checkMixEdgeL), computed in the kernel.
* 4557 files `HpH2P\.ELL\..*`: such steps at points that need not be exact in the numbers of both cells.
* 447 files `HpH2P\.(?!E\.|EL\.|ELL\.)(?![^.]+\.(?:S[0-9]+|T[0-9]+|L|C[0-9]+|Cell)$).*`: steps into tubes of pairs of zeros and out of them, and the lemmas for such steps.

The packed files of the small boxes of the same cells are written by the program in the folder `packed-cells`. The lists `L` name them, so they have to be there before these texts are compiled.

## Size

About 4 GB before packing, estimated from the files whose size we know.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The head comments of the last kind but one name, in some files, a letter or a machine of the way the file was made. A neutral word takes its place, the number of lines stays (stored head changed). The other heads name only the maker or the program that wrote the file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 47,169 files 42,660 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
