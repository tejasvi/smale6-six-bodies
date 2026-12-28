# Leaves over pieces of tubes, written from tables

54,665 Lean files, 133 packages `SG54..`. Beside the first double curve of input 3 the solutions of the position equations are followed along tubes. A file of this family takes one to twenty-four pieces of such tubes (most files six, all together 398,118) and closes each of them. The folder `leaves-over-tube-pieces-second-part` has the files of a second run of the same kind.

    bash make.sh SG54OO.V8YM6Y9R1079 OUT

writes `OUT/SG54OO/V8YM6Y9R1079.lean`, and the other texts of its block of tables beside it (some ten seconds). For many files:

    bash make.sh @LIST OUT 8       the modules named in the file LIST, one a line, and no others; 8 blocks at a time
    bash make_many.sh LIST OUT     the same, as many at a time as the machine has processors and memory for
    bash make.sh all OUT 8         every text

Many calls may write into one folder OUT side by side.

## What a file says

One theorem `kill` for each piece. Some files prove beside it, as a step on the way, `no_end` for the region of a piece (no end of a curve of solutions there at all, for one or both signs). Let `Q` be a property of points; the file that uses this one chooses it, and hands on that the last coordinate of every point with `Q` is a real number in a fixed interval and that the point is of the class and orientation treated here, with s^3 above a fixed bound, Re a2 < 0 and a fixed sign of Im a2 (`PtOwn`). If a datum of the census runs inside the piece (`LocF` for a tube in chart F, `LocH` for one in chart H), then `KillQ` holds for the set of this datum: every point with `Q` whose position part lies in the set, or whose mirror image does, lies in a box `B` with `RestBoxKillAll B`. That means: every end of a curve of solutions whose limit point lies in `B` satisfies the relation `Red9At` that the last step wants, apart from three special kinds that other files treat.

## What stands in a text

One block for each piece (its name is the name of the tube and a word of zeros and ones, the halvings that lead to the piece):

* `cenSt`: the centre polynomials of the seven unknowns in three variables, real and imaginary part, total degree 6 or 8. Every polynomial is ONE decimal number, of up to 2,428 digits for degree 6 and 4,769 for degree 8: a slot of 96 bits for each coefficient (whole numbers in the unit 2^-64, the sign in the lowest bit).
* `radN`: the radii of the tube; `aL`: the cube root of the first parameter, expanded in whole numbers.
* `ys`: the nine digit lists of the test (for each one hexadecimal number for the real and one for the imaginary part, slots of 80 bits, and a radius).
* the tests, each evaluated by the kernel, and the theorem `kill`.

## How the texts are kept

The numbers of `cenSt` are nearly the whole weight of a text, and nearly all of their digits are padding of the slots. `program/tube_text.py` keeps each coefficient as a whole number; `ys`, `aL` and the error of the cube root follow from `cenSt`, `radN` and the box of the piece by whole-number arithmetic (small coefficients go into the radius) and are calculated when the text is written; everything else of the text is a template. 42 GB of texts become 2.3 GB.

* `data/tables_00.xz` to `tables_04.xz`: packed blocks (some 200 neighbours by name each; streams of xz one behind the other), templates and coefficients (byte columns in hexadecimal); `data/blocks.tsv`: where each block lies in them; `data/index.tsv.xz`: module and block.
* `program/write.py` writes one block, a list or everything, `program/tables.py` reads the tables.
* `python3 -I program/all_sums.py data 8` writes ALL texts in memory (8 processes) and prints the name and the SHA-256 of each (five minutes); with a list of sums as third word it compares and counts. Compared with the sums of the compiled texts: 54,665 of 54,665 the same.
* `program/make_tables.py` made the tables out of the texts: every text was held against its SHA-256, taken apart, put together again and compared; every block was read back and every text held against its SHA-256 once more.

Only whole numbers are used; the only floating-point operation is the product of a radius with 0.02, rounded down, so every machine gives the same texts. Python 3.8 or later, standard library only. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

## Where the numbers come from

The centre polynomials were found by a search with floating-point numbers (a fit over nodes in double precision); their last digits follow the arithmetic of the machine that ran it. They are recorded data. Nothing rests on how they were found: Lean checks every piece.

## Heads

The first comment of a text (`/-! .. -/`) names the program that wrote it and its maker's short name. It stays, because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules and starts no program. The options were not collected; `MAP.tsv` has the usual one with a question mark. 31 modules with the same first part of the name (`SG54LF`, `SG54TH`: general lemmas and joints; one of `SG54SC`) were written by hand and are not in this folder.
