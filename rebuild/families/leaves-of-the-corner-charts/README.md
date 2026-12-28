# Leaves of the corner charts

A program that writes 42,210 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the number files `LBHCL1.W10hLeaf..`, `LBHCL1.K10WLeaf..` and `LBHCL1.K10Leaf..` of input 33, by way of the package `LBHCA1`, which joins the leaves of a region into one tube.

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the long form in which they stand in the Lean text. Nothing in a file is computed anew, and nothing is left out: every text that the program writes is compared with its SHA-256 before the program ends.

## Why a program and not the texts

Packed, the texts take some 6.5 GB, the tables here 3.5 GB. The reason is the way in which these files write their numbers: many numbers stand in the Lean text as one long integer in decimal, each with a fixed number of binary digits of its own, because the kernel cuts such an integer into its parts fast. Of the binary digits kept for a number only a part is used, and many numbers end in zeros because they were floating point numbers times a power of two. In decimal digits that cannot be seen, so no packing program finds it. `program/packed.py` takes such an integer apart into its numbers and puts it together again.

## The files

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts. The books are large and lie in the record of the tables; `DATA.tsv` has their sizes and sums. Put them into `data/` before `make.sh` is called.
* It needs nothing from other folders (`INPUTS.tsv`: none).

## What a file says

A leaf is a small box of three parameters in one of three corner charts, with a certificate that there is one solution over it. A file holds 1 to 32 leaves. For each leaf:

* `P<i>`: its numbers, packed into one integer (762 fields of 128 binary digits, each with 2^127 added): box, centre, its change over the box, the matrix of the inclusion and its change, radii; `QL<i>`: nine polynomials of the chart;
* theorem `D<i>_ell` (`C147LB.ellOK`): the kernel computes the rows of the Krawczyk inclusion with tight radii and they close;
* theorem `D<i>_hQ`: a check of the form of the nine polynomials (`vb 3`);
* theorem `D<i>_kill` (`C147LB.posTc`), in the files `K10Leaf` for every leaf and in the files `W10hLeaf` for all but 701 of 432,368: the real part of one polynomial is positive on the whole box, which excludes an end there. The files `K10WLeaf` hold no such theorem.

The second and third round of tests on the same leaves stand in the files `..LeafB..` and `..LeafD..` of the same names; they are among the texts of this release (folder `closed-families-as-texts`; the page of `corner-charts-unions-and-kills-as-texts` says what they show). In LeafB the kernel computes `posTc` for the separation of the bodies, a ball and a root (`h1`, `sep2`, `sep3`, `ball`, `root`), in the first two charts for most leaves also for a second exclusion (`killW`); in LeafD for the bounds of the domain of the chart.

## Where the numbers come from

They were searched in floating point: a solution at the centre of the box, the inverse of the derivative and its change over the box, radii. A small program packed the numbers of a leaf into one integer and wrote the text. The proof uses only these integers and the tests that Lean computes on them; another search would find other numbers that serve as well.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Written and tested with Python 3.13 and zstd 1.5. One text takes about a tenth of a second, all of them some two hours on one processor.

## What does not repeat to the byte

Nothing: all texts are the same byte for byte as those from which our compiled files were made. The first comment of each file names the program that wrote it and its maker; these short names have no other meaning, and since the comment is stored in the compiled file it is left as it is.

## How the tables were checked

Every one of the 42,210 texts was written once by the program of this folder as it lies here (`make.sh`), and its SHA-256 is the one in the list of the Lean sources. Before that a second reader of the tables, written in another language without any code of this program, had put all texts together, with the same result.
