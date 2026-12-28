# Cells and columns of boxes, each from one tree

A program with its tables. It writes 325,098 Lean files of input 1, 41.9 GB; the tables take 65 MB. The first comment of every text is a neutral one, everything behind it is the text of the release, byte for byte (with one more comment in one file, see below).

| names | files | what they are |
|---|---|---|
| `B3X..`, `B3G..`, `B3B..`, `B3Q..` with `N<g>_m<k>` or `K<g>_m<k>` at the end | 256,765 | certificates |
| the same with `N<g>G` or `K<g>G` at the end | 23,873 | the certificates of one part of a cell put together |
| `B3..Pil` | 1,876 | a whole cell |
| `VQ2GNC..`, `VQ2GRC..`, `VQ2GTC11..` with `G<g>` or `Glue` at the end | 42,420 | one part of a column put together, and the whole column; the certificates `..P<k>` of these columns are written by the folder `pieces-of-columns-of-boxes` |
| `PUEc..T`, `MUX..Top`, `B3Q..RestAsm_v1`, `B3X..KC` | 164 | cells put together to larger ones; the box of a cell in another chart |

Two of them (`B3X3a2046c13KC`, `B3X3a2046c15KC`) stand in the library of the release too; `MAP.tsv` does not count them.

## What the files say

In this part of input 1 a point of the equations (`NSDFormPoint`, with the unknowns P and Q) has real chart coordinates s, t, psi and one complex number Y. A box is a row of ten whole numbers in units of 2^-40, two ends for each of
s, t, psi, Re Y, Im Y. `KillOKPol At Fib Reg B`: no point outside the region `Reg`, with chart coordinates given by `At` and a value Y given by `Fib`, lies in the box B.

* `B3X..`, `B3G..`, `B3B..`: the chart `W0aAt 1`, Y = Q / P with |Y| <= 4/5 (`FibQh`), the region `RegW0aQB3`.
* `B3Q..`: the chart `UinfAt`, Y = Q / P with |Y| <= 8/5, the region `RegUinfQB` or `PiSide`.
* `VQ2G..`: the bulk of the parameters, in the charts 01 and 11. `rootsOK_..` in the file `Glue`: no point outside the region (`BulkHand9Qi`, `BulkHand11`) lies in the chart and in the box of the column. It is stated for each label that a point can have: `canonQi`, which of
  three cube roots, and `canonEps`, which of eight choices of signs (`RootOK`).

The proof for a cell is one tree. A node halves the box across one of the five parameters. A leaf says that every choice of root and signs is impossible on its box, and names for each of them the test that shows it (the digits of a mask), or that its box lies in the region. The tests are
enclosures in whole numbers, the kernel evaluates them.

A tree has up to some eight million leaves. So its upper part stands in the last file of the cell, the next part in the files `G`, and the rest in the certificates. In a certificate:

| part | content |
|---|---|
| `R` | its box |
| `T0`, `TR` | its tree, cut once more: the part above the portions, and a small tree for each portion, as numbers whose hexadecimal digits are the nodes (`unpackT`) |
| `BN` | the boxes of all portions, one behind the other in one number |
| `bx`, `ch0`, `ch1`, .. | what the kernel computes: `T0` cuts `R` into just these boxes, and the test of each portion answers yes |

`uroot` in a file `G`: the statement for the box `U` of this part of the cell. `pilot_..` and `rootsOK_..` in the last file: the statement for the whole cell or column.

Whether the numbers are right is decided by Lean alone; nothing is proved by this program.

## What the program does

* `data/trees_NNN.xz` hold for each of 23,416 cells and columns its box and its tree, cut at the places where another file begins. Of a certificate that is not written here only the number of its portions is kept.
* `program/tree.py` halves the boxes on the way down, cuts the tree of a certificate into portions (a portion begins at the first node from above with at most one mask below it; in some families marks of a region count too) and writes boxes and trees as numbers. There are no floating point numbers and nothing is
  searched, so every machine writes the same text.
* `data/forms.json` holds the running texts of 71 kinds of files with marks where something is filled in; `program/forms.py` explains the marks. The statement for many boxes is put together by halves (`allR_split`).
* `data/single_texts.xz`: 801 files are kept as they are, among them the `Pil` files of cells whose certificates have other names, and the files that put cells together.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each choice.

## Use

    bash make.sh B3Q8p7c470s2t10N109_m002 OUT
    bash make.sh check OUT 8

`python3` (3.8 or newer) with its standard library, nothing else. A file takes a few seconds, most of them for reading the tables; all files together some twenty minutes of processor time. The program reads nothing outside this folder.

Result of `check`: 325,098 files, every sum right (Python 3.13.5).

## The first comments (neutral head)

The first comment of a text as it was compiled (`/- .. -/`) names programs and folders of ours. Here it says in the same number of lines what the file is; nothing else is changed, but for one line of comment further down in `B3G5b1790c15Pil`. Lean does not keep such a comment, so the compiled file is the same.
`data/new_sums.tsv.xz` has for every file the SHA-256 of the published text and the SHA-256 of the text as it is written here. Every text was held against the text of the release: the same behind the first comment, but for that one line.

## Compiling

A file reads nothing but its imported modules and starts no program. Lean 4.35.0; `Elab.async false` stands in the texts; whether every file was compiled with one thread was not collected.
