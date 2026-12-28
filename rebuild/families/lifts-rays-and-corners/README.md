# Lifts, rays and corners of a close pair

A program that writes 108,609 Lean files (`REPOSL1`, `S1BHMU`): `bash make.sh MODULE OUT`. 83,331 of them are byte for byte the texts of the proof; in the other 25,278 a comment is shorter (see the end).

**It prints saved numbers.** It is not the search that found them. `data/` holds the numbers of every file in a short form, the program puts them back into the form in which they stand in the Lean text. Nothing is computed anew and nothing is left out: every text is compared with its SHA-256 before the program ends.

## Why a program and not the texts

The texts are 57 GB long. Most of that is one kind of number: a polynomial in three parameters with integer coefficients a_0, a_1, .. stands in the text as one integer

    a_0 + a_1 2^W + a_2 2^(2W) + ..

in decimal, because the kernel multiplies such integers fast. Few of the W binary digits of a coefficient are used and most coefficients are 0, but in decimal digits no packing program sees that. `program/packed.py` takes such an integer apart into its coefficients and puts it together again. The tables here take 3.1 GB.

## What the files say

A *record* is a small box of two ratios of masses, `r2` = m2/m1 and `r3` = m3/m1, for a close pair, with polynomials of degree 2 and radii that enclose one solution of the equations over it. With one of two signs (`false`, `true`) it is a *lift*. A *certificate* covers a larger box in the same way (its points: `certSet`). The closing statement is

    RG.RestBoxKillAll B

For all real masses, every end of a curve of solutions whose point lies in the set `B` satisfies the condition `Red9At` that the last step of the proof wants, apart from three cases that other files treat (`AnyIso`, `MonoACond`, `EqCubesAt`).

* **Lifts** (`EP`, 77,386 files). For one lift the box is cut into smaller boxes and the third coordinate into slabs. `M<i>H` holds the record and the boxes. In `M<i>B<j>` the kernel runs the first part of a straight-line program with Taylor models over a box and checks the stored values of its registers (`boxCk4`). In `M<i>L<k>` it runs the rest from there for a pack of leaves and computes the test that excludes each leaf. `M<i>` puts them together: the theorem `kill`, the closing statement for the points of the lift inside a window of the other coordinates (`Wn`).
* **Rays** (`RL`, 18,915 files): the closing statement for the points of a lift in any cell in which the square root of `rK` = m4/m0 stays between sqrt(2/7) and sqrt(7/2) (`kill`), and for the points with `zeta = 1` in any cell (`killZ0`, `killZ1`). The files `N..` join this with the closing of the other labels.
* **Corners** (`CORG`, `COR`, `CORC`, `CORP`, 8,064 files): the slab from `s = 0.996` to `s = 1`, in two sets of labels (`A`, `S`) and together (`C`).
* **The rest** (4,244 files): the same for certificates in turned coordinates, tests for an older list of certificates (`HF2Z1`), and the steps from lifts to certificates and to sides of cells: `PairL` and `SideL` for the part L of a set, `PairHv` and `SideHvA` for its points with one heavy mass (`HvLeafKill`: each of them lies in a set with the closing statement). These four, the joins over a whole slab (`RL.N..`, `CORG..C`, `CORC`) and the first part of a corner (`CORG..A`, `CORP`) speak of points of the sign class "Mono" only (`MonoGPn`, `RgS0`, the premise `hMonoR`, `GaugeMonoR` in `HvLeafKill`).

`MAP.tsv` has one line for each kind. `HREST.ClosedAllV1` uses nearly all of them, `DTSBW.EdgeF1LastV13F` and `RCSA1.E1OfDiagV1` a few hundred.

## The files of this folder

* `make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `make.sh @LIST OUT LANES` all modules of a list; `make.sh all OUT LANES` all of them.
* `program/packed.py`: integers and their coefficients. `program/book.py`: the form of the tables. `program/print_texts.py`: the program itself. They need Python 3.8 or newer without any further package, and `zstd`, and read nothing outside this folder.
* `program/make_data.py`: the way from the texts to the tables. It was run once and is here so that the tables can be checked.
* `data/index.tsv.zst`: module, book, place of its block, place in the block, SHA-256 of the text. `data/*.book.zst`: blocks of up to 64 texts, one `zstd` frame each.
* `data/new_sums.tsv`: the 25,278 files with a shorter comment, see the end.

## Where the numbers come from

A search in floating point: Newton's method for the solution in the middle of a box, a fit of polynomials over the box, radii with which the exact integer test passes, and halvings of boxes and slabs until every leaf has a test that passes. The texts hold what was found. The proof uses the integers and the tests, not the search; another search would find other numbers that serve as well.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0, Mathlib at commit 56a005855ea1, options `--threads=1 -DElab.async=false`.

## Time

One text takes one or two seconds, because its block of up to 64 texts is unpacked; all of them take about 2 hours on one processor.

## Comments

The comments name the program and its maker, and in many files the file of records and the line from which a certificate was taken, for example `cells9b_pfx/c37_37_b0_certs.jsonl:8823`. These record files are not part of the package: all their numbers stand in the Lean files.

In 25,278 files a comment is shorter than in the texts of the proof (a neutral head): beside the name of a record file it also said where that file was stored, and this is left out (in the 58 files `REPOSL1.RAYRJ` together with the name of the file; in `REPOSL1.FAR.EndV1` it is one other word). The code is the same, and so is the number of lines. `data/new_sums.tsv` names these files, with the SHA-256 of the text of the proof and of the text written here. Lean keeps these comments in the compiled file (all but the one in `EndV1`), so there a compiled file differs from ours in the comment, and in nothing else.

All 108,609 texts were written out of these tables and compared with the texts from which they were made: all of them the same, up to the shorter comments of the 25,278 files named above.
