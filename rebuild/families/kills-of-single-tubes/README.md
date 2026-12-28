# Single tubes along one curve, and three smaller kinds

A program that writes 46,781 Lean files (`P1S`, `P55S`) byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

The texts take 40 GB, packed some 17 GB, the tables here 1.45 GB. The reason is the way in which these files write a polynomial. A polynomial in three parameters with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^160 + a_2 2^320 + ..

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Of the 160 binary digits kept for a coefficient 20 to 70 are used, and most coefficients are 0. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. `data/new_sums.tsv`: the files whose text differs from ours (see below). In a billion bytes of numbers some look like a word or an address by chance; in the 12 blocks where that happened the numbers are combined with a fixed byte (`mask`, see `book.py`).

## What a file says

* `P1S.F1<curve piece>.<box>_t<i>`: the box is a small piece of parameters beside one curve, `<i>` one of the tubes that hold the solutions over it (the tubes come from the package `FCF`). Theorem `c<i>` (`PTM.TFQ`): at every zero of the equations inside the tube, where the first two parameters are positive, the statement `Q` holds, for the solution and for its sign partner. The files above (package `FCKS`) put these statements into the rows of the curve piece. The proof is a tree: the box is halved, over some of the smaller boxes a new and narrower tube is certified (`h.._X`, `h.._Y`, `h.._rR`, `h.._rI`: centre, approximate inverse, radii), and at every leaf the kernel computes one test.
* `.._t<i>c`, `.._t<i>p<k>`: the same proof in several files where it is long: the certificates, and groups of leaves.
* `P1S.N5`: one large certificate for a family of solutions that runs to infinity; the kernel computes the parts of one polynomial identity.
* `P1S.S`, `P1S.Link`, `P1S.E2T0` and the other short names: sheets of solutions that run to infinity, their links, and the charts at their ends.
* `P55S`: straight-line programs of the equations over boxes that are bent, slanted and turned.

192 of the files are definitions and lemmas; they are part of the library as well.

## Where the numbers come from

A search in floating point: Newton's method for the solution in the middle of a box, a fit of polynomials over the box, an approximate inverse of the linear part, radii with which the exact integer test passes, and halvings until every leaf has a test that passes. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Nothing outside this folder is read (`INPUTS.tsv`: none). Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about a quarter of a second (some seconds where its integers have a million digits), all of them a few hours on one processor.

## What does not repeat to the byte

Six files have a neutral head: they differ from ours in one line of a comment, and because head comments are stored, their compiled files differ in this comment and in nothing else: `P1S.N5.C03.Core` and `P1S.N5.C05.Core` (the head named the folder of a data file, here it names only the file), `P1S.AllG`, `P1S.FamG`, `P1S.FamT` and `P1S.E2T0.E2TargetFinalV1` (a word about who worked on a part, or an hour). In 1,936 files of `P1S.N5` (`..T<i>B<k>`, `..R<k>`, `..Inc<k>`) one plain comment line is shorter than in ours: it named the program that wrote the file, here it names only the file. Lean does not keep a plain comment, so the compiled files of these 1,936 are the same as ours byte for byte. `data/new_sums.tsv` names all 1,942 files, each with the SHA-256 of our text and of the text that comes out here. All other texts are the same byte for byte.

## How the tables were checked

A second reader of the tables, written in another language without any code of this program, put all 46,781 texts together and compared each with the list of SHA-256 sums: all right. The program itself put all 46,781 together as well: all right. A table with one changed bit was refused.
