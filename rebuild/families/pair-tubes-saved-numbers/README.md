# Tubes around two solutions that may meet: saved numbers and what follows from them

A program that writes 37,830 Lean files (`R0PK`, `R0LK`, `R0LKa`, `R0LZ`) byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers and computes whole numbers that follow from them.** It is not the search that found the saved ones. Every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

As texts the files take 18.8 GB, packed about 7.6 GB; the tables here take .76 GB. Three things make the difference.

1. **Halved boxes.** Most of these files prove a statement on a box by halving it. For every smaller box the text holds eleven pairs of polynomials in three variables, the centre of the tube over that box. They are the polynomials of the larger box in the new variable, rounded to whole numbers, and the kernel checks that they are. `half` in `program/rules.py` computes them. In the files `R0PK.KillSd` they are more than four fifths of the text.
2. **Outputs of a straight-line program.** At a leaf of `R0LK` and `R0LKa` the text holds nine polynomials, the polynomials that replace seven divisions, and 28 polynomials with radii that a program of 568 steps gives when it runs on them in whole numbers. The last ones are not stored. `run` in `program/rules.py` runs the same steps (`program/straight_line.json`) with the same operations (`program/poly.py`) as the kernel does in the test of that leaf.
3. **Long integers.** A polynomial stands in the text as one integer in decimal, 96 binary digits for every coefficient, of which 20 to 60 are used. `program/words.py` stores the coefficients instead.

What remains is stored as it stands: the polynomials that a search in floating point gave, the trees of halvings, and the text around them.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them; `make.sh all - LANES` writes nothing and only holds every text against its SHA-256.
* `program/texts.py`: the short form of a text, both ways. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts.
* `names/pair-kit.zst`: the 23 files of `R0PK` that belong to none of the four large kinds.

## What a file says

Three real parameters (`sig`, `Cc`, `t`) run over a box. A tube is a centre, polynomials in the parameters, with a radius for the real and one for the imaginary part of each of the unknowns `Y`. Where two solutions of the equations come close to each other they are held in one tube, and the last unknown is a root `X` of a quadratic equation whose coefficients are unknowns of the tube. What is proved is proved for both roots: a quotient of two fixed expressions `N` and `D` in the parameters, `Y` and `X` does not have the real value that it would need. "Kill" in a name means this.

* `R0PK.Kill.<cell>`, theorem `killT2`: at every point of a small cell with `t > 0`, for all unknowns in the tube and both roots of `X^2 - Y1 X + Y2 = 0`: `D ≠ 0`, and `u N^2 / D^2` or `N^2 / (X D^2)` is no real number `>= 0` (`u = Y11 + Y12 X`). The kernel computes 25 numbers, or 14 where one test serves both roots, and sees that each has a positive real part.
* `R0PK.KillE.<cell>`, theorem `killE`: the same in the variable `E` with `X = t E`: `D ≠ 0`, and `N^2 / D^2` is no real number `>= 0`.
* `R0PK.KillPlB.<name>`, theorem `killPl` in the namespace of each tube: up to a dozen tubes in a file; for both roots of `X^2 = Y2` and every real number `r`: `N ≠ r D`.
* `R0PK.KillSd.<name>`, theorems `side0`, `side1`, `sides`: every point of one tube and both roots of `X^2 = Y2`. On side 0 `N ≠ r D`, on side 1 `-N ≠ r D`, for every `r >= 0`; or, at some points, an inequality at the outer mass 10^4 stands in its place (`PtAll`, `EndPt`). In some files only those points are meant where the first equation of the system holds (`PtAllX`), and in a few a second inequality of this kind is allowed as well (`PtAllS`, `SecPt`). Long proofs stand in several files: `<name>_d` holds the numbers, `<name>_p<k>` the tests, `<name>` the last step.
* `R0LK.<tube>`, `R0LKa.<tube>`: numbers and tests for a narrow part of a tube, for sides that need an argument for every outer mass. Only statements that a computation answers yes.
* `R0LZ.<name>`, theorem `side0` or `side1`: puts them together (`PtZL`). At every zero of the equations in the tube, for positive parameters, both roots are excluded on this side for every outer mass.

The texts `R0LKp`, `R0LKb`, `R0LKc` hold further tests on the numbers of `R0LK` and `R0LKa`; they are not written here.

## Where the numbers come from

Newton's method for the solution in the middle of a box, polynomials fitted to it over the box, approximate inverses, and halvings until every leaf has a test that passes, all in floating point. The proof uses the numbers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Python 3.8 or newer and `zstd`, nothing else; written and tested with Python 3.14 and zstd 1.5. Where the package `python-flint` is installed, the products use it: the same integers, five times faster. One text takes from a tenth of a second to a few seconds (the largest, 75 MB, seven); all of them some 20 hours of one processor, with `python-flint` about five.

The program reads nothing outside this folder. While Lean compiles one of these files it reads its imports and nothing else.

## What does not repeat to the byte

Nothing. All 37,830 texts were written by this program and compared: 37,830 right, none wrong. 303 of them, 40 of each of the seven large kinds by lot and the 23 of the list, were written with plain Python 3.13 as well, without `python-flint`: the same bytes.
