# Cells joined over 36 choices, and values of a short program on boxes: as texts

25,036 modules of input 3, two families, whose Lean texts go out as they are, in place of a program. All names stand in `texts.list`, one a line, sorted; `MAP.tsv` has one line for each kind of file. The other 182 files of these packages (general lemmas) are in the common library.

## Family one: `HBGbfP.*` (9,855) and `HBGbfE.*` (3,942), cells joined over 36 choices

A cell is a small box of three real numbers of a point of the chart: the real and the imaginary part of `uE`, and `rho23 - 1`. To a file `NT..M` belong a cell, a branch (`Bp` or `Bm` in the name) and two half-planes in which two further complex numbers of the point lie. Its theorem `item` (`NearItemSemP2G` for `Bp`, `NearItemSemM2G` for `Bm`) says: no point with the properties of a true configuration of this region (`TY2FactsZ`, `GBFacts`) has its three numbers in the cell, with that branch and in these half-planes.

Such a point would belong to one of 36 choices: two signs, three sheets and six labels. Each choice is excluded by a tree of boxes.

* `NT..M` files (10,831) join the 36 choices of a cell to the theorem `item`.
* `NB..` files (2,945) hold the trees of one or several cells: for every leaf of a tree a computation in Lean's kernel (`decide +kernel`) on the numbers of the file answers yes, and the theorem `root` says what then holds on the whole box.
* `NT..C` files (12) hold the trees of two heavy cells in the same way.
* `E2Staged..` files (9) are short general lemmas: a leaf may be checked in stages that several labels share.

They are used by `TY2BP.*` and `TY2BE.*` (one file for each larger piece), and through them by `HREST.ClosedAllV1`.

## Family two: `TY3E.H3.*` (5,944), `TY3E.SB2.*` (4,854) and `TY3E.H3R8.*` (441), values of a short program on boxes

A short straight-line program (a list of sums and products of complex numbers) is run on a box of real numbers and some fixed constants. A file states for each of its boxes (1 to 96, mostly 84; 850,762 in all): at every point of the box the values of the program satisfy a list of conditions, each an alternative of inequalities. The proof is one computation in Lean's kernel for each box (`by decide +kernel`), with the numbers that stand in the file: for 487,036 boxes the enclosures on the whole box are enough (`leafSelXB .. = true`), the other 363,726 are cut by a tree (`treeCheckN .. = true`).

They are used by `TY3GA.G.*` and `TY4GA.G.*`, which show for one piece of a region after the other that no true configuration lies there, and through them by `TY3GA.H3FinalV1`, `TY4GA.SB2FinalV1` and `HREST.ClosedAllV1`.

## Why texts and not a program

Chains of small programs printed them out of the results of searches. Those results lie scattered, and for the first family they are far larger than the texts. The texts hold every number that Lean checks, and they fold up very well.

## Size

20.4 GB plain, 122 MB packed (one pack, `part_00.tar.zst`, zstd with a long window, sorted by family and name), so 4.9 KB a file; the largest text has 18 MB. Measured on all files.

## Heads

The comments in the files name the programs that wrote them. These short names have no other meaning.

* `HBGbf`: nothing was changed. The texts stand as they were compiled, so every one of the 13,797 has the SHA-256 of the list of sources (tested on all).
* `TY3E`, neutral head: a folder name was taken out of the first comment, the name of the program stays; nothing else was changed, and the number of lines is the same. With the old words put back every one of the 11,239 texts has the SHA-256 of the list of sources (tested on all). This comment is stored in the compiled file, so a file compiled from these texts differs from ours in this comment alone.

`TEXTS.tsv.zst` has for every module the SHA-256 of the text as it goes out and the name of the pack. The finished pack was read back: all 25,036 texts have the sum of this table.

## Compiling

Lean 4.35.0, options as in `MAP.tsv`. The files read no data file and start no program. An `NT..M` file imports the `NB..` file with its trees; only the two heavy cells have their trees in files of their own (`NT..C`).
