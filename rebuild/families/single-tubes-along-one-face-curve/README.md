# Single tubes along one face curve

A program that writes 8,677 Lean files (`FE1K`) byte for byte: `bash make.sh MODULE OUT`.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

The texts take 7.2 GB, packed 3 GB, the tables here 142 MB. The reason is the way in which these files write a polynomial. A polynomial in three parameters with integer coefficients a_0, a_1, .. stands in the Lean text as one integer

    a_0 + a_1 2^160 + a_2 2^320 + ..

in decimal, because the kernel multiplies such integers fast (all coefficients at once). Of the 160 binary digits kept for a coefficient only a part is used, and many coefficients are 0. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` takes such an integer apart into its coefficients and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. In a billion bytes of numbers some look like a word or an address by chance; in the blocks where that happened the numbers are combined with a fixed byte (`mask`, see `book.py`).

## What a file says

Beside one curve of the parameter space (three parameters p0, p1, p2) the space is covered with small boxes, and over every box the solutions of the equations lie in tubes round polynomials (the tubes come from the package `FCF`). In a tube file or a box file every theorem `c<i>` has the form

    TF prog out progLS GS pc h rR rI X

(`ANFL.Tube.TF`, in `ANFL.TFV1`): for every point p of the box (`pc`, `h`) and every solution x in the tube round the polynomials `X` with the radii `rR`, `rI`, if p0 > 0 and p1 > 0, then one of the alternatives of the list `GS` holds at (p, x), and one also at the sign partner of x. An alternative is a set of signs of quantities that the program `progLS` computes from p and x.

* `FE1K.U<list>.F1<curve piece>.<box>_t<i>` and `.._f<i>`: the theorem for one tube of a box, with a finer certificate of the box: polynomials with integer coefficients, an approximate inverse, radii, the contraction test computed by the kernel (`checkE`), and a tree of halvings with one test on every leaf.
* `FE1K.U<list>.F1<curve piece>.<box>`: the theorems for several tubes of a box, with the polynomials of the box file and a tree of halvings for each sign.
* `FE1K.UTR`: the same for a third chart, in the words of the rows above.
* `FE1K.Cd..`, `Kn..`, `Ct..`, `Kt..`: for every chart the program and its lists of alternatives, the form that the kernel runs, and the theorem `tf` that turns a passed test into `TF`.
* `FE1K.LkS..`, `Sc..`, `KSV..`, `KillT3R`, `SizesV10a`: the theorems that lead from an alternative to a statement about the configuration (`DeadK`, `Killed`, `KilledW`).

## Where the numbers come from

A search in floating point: a solution in the middle of a box, a fit of polynomials over the box, an approximate inverse of the linear part, radii with which the exact integer test passes, and halvings until every leaf has a test that passes. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## Versions and time

Nothing outside this folder is read (`INPUTS.tsv`: none). Lean 4.35.0, Mathlib at commit 56a005855ea1; compiled with `-j 1 -DElab.async=false`. Written and tested with Python 3.13 and zstd 1.5. One text takes 0.1 to 0.4 seconds, all of them half an hour on one processor, two minutes on 24.

## What does not repeat to the byte

Every text repeats to the byte: all 8,677 were written from this folder and compared. In one text, `FE1K.SizesV10a`, a comment line was changed before the tables were made (an hour of the day was taken out); Lean stores this comment, so the compiled file differs there from the first one. No statement and no proof is touched.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
