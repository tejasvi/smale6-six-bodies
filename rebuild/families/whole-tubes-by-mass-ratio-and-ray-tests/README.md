# Whole tubes, settled by the mass ratio and by the ray test, written from tables

129,293 Lean files, all modules `JK2RedTube..`. Beside the double curves of input 3 the solutions of the position equations are followed along tubes. A file of this family takes some whole tubes, or large parts of them, and settles each of them, for both choices of the sign (the two lifts) and both mirror images.

    bash make.sh JK2RedTubeMMC900c0c30jnBV30m284P1V1 OUT

writes `OUT/JK2RedTubeMMC900c0c30jnBV30m284P1V1.lean`, and the other texts of its block of tables beside it (some ten seconds). For many files:

    bash make.sh @LIST OUT 8       the modules named in the file LIST, one a line, and no others; 8 blocks at a time
    bash make_many.sh LIST OUT     the same, as many at a time as the machine has processors and memory for
    bash make.sh all OUT 8         every text

Many calls may write into one folder OUT side by side.

## What a file says

* `JK2RedTubeMMC..` (49,683 files): theorem `dead` for each tube. For the position parts that belong to a point of the tube, and for those of its other lift, `DeadB` holds: none of them satisfies the relations of the problem (`Rel`) together with a real mass ratio m5 / m1 and a positive `r5`.
* `JK2RedTubeRayC..` (49,938 files; the tests: the fifth body is light on this range of masses, or a lemma on the ratio, or the ray test) and `JK2RedTubeZHC..` (29,651 files; the tests: the ratio in a form without 0/0, for a heavy or an almost massless fifth body): theorem `kill` for each tube. Let `Q` be a property of points; the file that uses this one chooses it, and hands on that the last coordinate of every point with `Q` is a real number in a fixed interval. If a datum of the census runs inside the tube, then `KillQ` holds for the set of this datum: every point with `Q` whose position part lies in the set, or whose mirror image does, lies in a box `B` with `RestBoxKillAll B`: every end of a curve of solutions whose limit point lies in `B` satisfies the relation `Red9At` that the last step wants, apart from three special kinds that other files treat.

* 21 modules with other names (`JK2RedTubeHKillV1`, `JK2RedTubeRayCensusV1`, ..) are the kits of this family, written by hand; the tables hold them as they are.

## What stands in a text

For each tube `cenSt`, the centre polynomials of the seven unknowns in three variables, real and imaginary part, total degree 6 or 8 (every polynomial is ONE decimal number, of up to 2,428 digits for degree 6 and 4,769 for degree 8: a slot of 96 bits for each coefficient, whole numbers in the unit 2^-64, the sign in the lowest bit); `radN`, the radii; the numbers of the test; the tests, each evaluated by the kernel; the theorem.

## How the texts are kept

`program/tube_text.py` keeps each coefficient of `cenSt` as a whole number; everything else of the text is a template. 83 GB of texts become some 10 GB.

* `data/tables_00.xz` and so on: packed blocks (some 150 texts each; streams of xz one behind the other), templates and coefficients (byte columns in hexadecimal); `data/blocks.tsv`: where each block lies in them; `data/index.tsv.xz`: module and block.
* `data/new_sums.tsv.xz`: module, SHA-256 of the text as this folder writes it, SHA-256 of the text as it was compiled. They differ by one word in the head, see below.
* `program/write.py` writes one block, a list or everything, `program/tables.py` reads the tables.
* `python3 -I program/all_sums.py data 8` writes ALL texts in memory (8 processes) and prints the name and the SHA-256 of each; `python3 -I program/all_sums.py data 8 data/new_sums.tsv.xz` compares them with the table of sums.
* The tables were made out of the texts: every text was held against its SHA-256, its head made neutral, taken apart, put together again and compared; every block was read back and every text held against its SHA-256 once more. `program/make_tables.py` does this for a folder of texts.

Only whole numbers are used, so every machine gives the same texts. Python 3.8 or later, standard library only. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

## Neutral head

The first comment of a text (`/-! .. -/`) says at its end that the file is a component and has no row in our register of finished parts. The name of that register is left out here; the number of lines and everything outside this comment are as they were compiled. Because Lean keeps such a head inside the compiled file, the compiled file differs from ours in this comment and in nothing else.

## Where the numbers come from

The centre polynomials were found by a search with floating-point numbers (a fit over nodes in double precision); their last digits follow the arithmetic of the machine that ran it. They are recorded data. Nothing rests on how they were found: Lean checks every tube.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules and starts no program. The options were not collected; `MAP.tsv` has the usual one with a question mark.
