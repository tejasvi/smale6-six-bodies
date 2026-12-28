# Tests and theorems beside certified cells

A program with its tables. It writes 194,355 small Lean files, 450 MB of text out of 2.4 MB. They belong to 31 packages with 62,232 certified cells; the largest are `C1PK`, `R0OS`, `S0LH`, `G9Bridge`, `R1B` and `T1PWL`.

## What the files say

A certified cell is a module `<package>.<name>` with numbers only: a box of three real parameters, polynomials for the zero of a system of equations over this box, an approximate inverse of the matrix of derivatives, and radii, all as whole numbers. These modules with the numbers are written by the folder `certified-cells-of-further-families`. Beside each stand three files with the same name and one letter more:

* `..K`, the prologue: the kernel computes that the straight-line program of the cell is well formed, that the parameters lie in the range of the arithmetic, and how many equations there are;
* `..R`, the row test: one computation of the kernel over the numbers of the cell; it shows in every row that the radii are large enough and, with smaller radii `rinN`, that the zero lies further inside. In some files the computation is cut into steps, and the numbers between the steps stand in the text;
* `..T`, the theorems: at every point of the box the equations have exactly one zero in the tube round the polynomials (`tube`), and it lies within `rinN` (`loc`).

Some packages have more of them:

* `R1B`: `..H`, the expressions of two lists have positive real part at every point of the tube (`facts`, `factsR`); `..F`, the cell as a leaf of the covering with its facts (`tubeFacts`); `..DP`, the real part of one more expression stays above 1/2 at every point of the tube;
* `G9CP` with `..Q` and `S0L1H2B` with `..POS`: some expressions have positive real part at every point of the tube, by a test with stored numbers;
* `G2E1ZA`, `G2E1ZB`, `G2E1ZP` with `..B` and `CN1PT4`, `CN1TU2` with `..C`: the cell round one point in the form that a junction of two families needs.

## What the program does

The texts are fixed but for four things: the name of the cell, its last part, the name of the module with the equations, and long numbers. `data/forms.json.xz` holds the 1,237 fixed texts, `data/files.tsv.xz` a line for every file with what has to be put into it and the first eight digits of the SHA-256 of the text; the whole sums stand in the list of the Lean sources.

## Use

    bash make.sh R0OS.R0POmix1BV9V9q05n118x160b1r2x01k0T out
    bash make.sh --all list_of_names out 8

`python3` (3.8 or newer) is enough, no other library and no compiler. All 194,355 files take less than ten seconds with 8 processes. This was done with the Python 3.13 of Debian 13, and every text was the published one but for the 1,694 comments named below. Every text is held against its sum as it is written; if one differs, the program says its name and ends with 1.

## What Lean needs

Lean 4.35.0, `-DElab.async=false`. The files read nothing but their imported modules, first of all the module with the numbers of the cell. The time of a row test is the time of the kernel, some seconds to some minutes.

## Heads

The comment at the head of a file names the program that wrote it and in some packages its maker by short names; Lean keeps this comment in the compiled file, so it is left as it was. The names have no other meaning.

In the 1,694 files `R1B...DP` a bracket with working notes was taken out of this comment, nothing else; so they have other sums than the list of the Lean sources, and their compiled files other bytes in the place of the comment. `data/new_sums.tsv` has for each of them the sum of the text as it is written here and the sum of the text that was compiled.
