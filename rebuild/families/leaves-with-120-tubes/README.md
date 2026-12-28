# Leaves with 120 tubes over a box: numbers from a table, everything else from a writer

Near a root of the limiting equation there are 120 classes of solutions over a small box of the parameters. A **leaf** catches all of them in discs ("tubes") whose centres are polynomials in the parameters, and Lean's kernel computes every test on them. This folder writes all leaves of two families and the files that join them:

* `SPSP3.B...` : 1,667 leaves over boxes of the middle band, 120 tubes in one leaf, 26 files each;
* `SPSP2.D3PTMA..`, `SPSP2.D3PTMV..` : 1,860 leaves near the double root in three charts. Here a leaf has two halves: `A` with the 108 regular tubes, `V` with the 12 crossing tubes, and the join of both (`JV1`);
* 3,851 short texts: two closing files for each of the 1,860 leaves (`D3PTMCK..`, `D3PTMCS..`) and 131 tables, unions and lemma files of the two packages.

Together 108,573 files. `MAP.tsv` says what each kind of file states. 25 further files of these two packages belong to the library.

## Call

    bash make.sh MODULE OUT          the text of MODULE at OUT/<its path>.lean
    bash make.sh all OUT LANES       all texts (some 100 GB)
    bash make.sh check SUMS LANES    writes nothing; every text is made and its SHA-256 held against a table (module TAB SHA-256)

Nothing but Python and its standard library is needed (3.9 or later; tested with 3.13 and 3.14). The programs read nothing from outside this folder: no text of another folder and no library file. The four large tables of `DATA.tsv` belong into `data/`.

## How the texts are made

* `<leaf>RecV1` holds the **numbers** of the leaf: for each tube its kind, the centres and an approximate inverse as polynomial models, the radii, the items of its exclusion tests and its keys, all integers. A long string `nathex% "..."` in such a text is one polynomial: a width, a count and the coefficients in fields of that width. `program/long_numbers.py` takes the strings apart. In `data/records-1.zip` to `data/records-4.zip` (6.0 GB; `DATA.tsv` has sizes and sums) each leaf has one block: the text without its strings, the different polynomials (many stand several times, some with the other sign), and for every string its number and its sign. The way back is exact, digit for digit.
* The **tests** (`Ch..`, `Sep..`, `X..`), the closing file `V1` and the join `JV1` hold no numbers. They depend on the names, the table and the number of tubes only, and one of the four writers `program/leaf_texts_*.py` prints them. `data/index.tsv.xz` names for each leaf its writer, its record, its table and the place of its block. `data/records-0.zip` holds the blocks of one leaf (`SPSP2.D3PTMACb0R1`, `SPSP2.D3PTMVCb0R1`), so that the samples can be made without the large files; every text but the other records can be made without them.
* The **short texts** stand as they are in `data/short_texts.xz`.

This folder prints finished numbers. It does not search them. They were found by floating point programs (follow the classes to the centre of the box, Newton steps, fit the polynomial models, choose the radii) and tested in exact integer arithmetic before they went into a text; the folder `near-root-partner-leaves` holds such a program for the sister families. The proof needs only that the numbers pass the tests, and Lean computes these.

## What repeats to the byte

All 108,573 texts were made again out of this folder and have the SHA-256 of the list of the Lean sources: 5,387 records, 99,335 texts of the writers, 3,851 short texts (Python 3.13.5; 48 processes, 7 minutes on a busy machine). No processor, library or setting matters: the programs use whole numbers only.

A record takes one to two seconds, the other files of a leaf together less than a tenth of a second; the start of the program about one second.

## Compiling

Lean reads nothing but the imported modules. All files were compiled with `--threads=1 -DElab.async=false`. A file with tests of ten tubes takes three to ten minutes and 7 to 13 GB of memory.

## Names in the texts

The head comment of a text names the program that wrote it first, and the file name of its record; some lemma files name the maker of a file they use. These heads are stored in the compiled files, so they stand as they did, and the texts have the published sums.
