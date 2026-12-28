# Tubes and narrow rows of the face curve

**What these files are.** 269,596 Lean files below input 3 of the theorem (`MAP.tsv` has one line for each kind; `FCPC.TplV1` stands in the library), and the text of one file written by hand, `texts/FCPU/AG2V1.lean`. Most of them hold *tubes*: a solution of a polynomial system with 6, 11 or 16 unknowns, followed over a small box of three parameters. For each box a file gives a Taylor polynomial X of the solution, an approximate inverse Y of the Jacobian along it, radii, and the numbers of a Krawczyk check that the kernel repeats (`checkE .. = true`). The theorem says: over the whole box there is exactly one solution inside the tube, and its coordinates lie in the given rectangles T. The *narrow rows* (FCPU) cut such a tube down to a smaller window and state what the proof for a box needs there. FCPC and FCPCG do the same for groups of three solutions.

**How the numbers were found.** A search in double precision looks for a root in the middle of a box, develops X and Y, tests the check, and cuts the box when it fails. Then the emitter writes the Lean file. All its numbers except the box, X, Y and the radii follow by whole-number arithmetic. `program/as-used/` holds the main search and writing programs as they were run (17 of them, to be read: folder names are replaced by neutral ones, and the task lists of the searches are not here). The start roots of the searches were not kept, and the last digits of X and Y depend on them: a new search finds the same tubes with other last digits.

**What is kept here instead.** For every tube the box, the radii, and what a new computation of X and Y lacks.
*X:* a start for each unknown in units of 2^-20; Newton steps lead from there to the solution, and X is developed anew. Its last places come from rounding errors of the search, which nobody can find again; they stand here as differences.
*Y:* the search made Y out of X by a fixed chain of operations in double precision. `program/double_order.c` repeats this chain in the same order (one form for processors with AVX-512, one for those with AVX2; one bit says which), so most numbers of Y come out exactly. The text holds X rounded to 2^-64; the places that were lost there are kept as far as Y can feel them, and what still differs stands as a difference.
The new computation uses whole numbers and those operations in double precision whose result the IEEE standard fixes to the last bit (sum, product, quotient, square root, fused multiply-add). So it gives the same digits on every machine; the compiler must not contract `a * b + c` by itself (`-ffp-contract=off` in `make.sh`). Everything else in the text is made again by the same exact arithmetic as in the Lean check. Each text is held against its SHA-256.

| file | size | content |
|---|---|---|
| `data/index.tsv.xz` | 14 KB | one line a block of 64 texts: its first module, the numbers of its two files |
| `data/core-00.zip` | 1.04 GB | the short lines of the texts, boxes, radii, series X |
| `data/second-00.zip` | 1.76 GB | what the series Y lacks after its forecast |
| `data/heads.txt.xz` | 0.4 MB | texts of the frames, meetings and curves: the polynomial systems as programs |

The tables hold 1,367,979 tubes and 553,367 long lines of narrow rows, about 10.4 KB a file; a text by itself has 1.1 MB. The zip members are coded numbers without any pattern: a search for words over the zip files finds chance hits. The texts inside were searched after unpacking.

**Use.**

    bash make.sh MODULE OUT                      one text, at OUT/<path>.lean
    bash make.sh all OUT LANES PATTERN           every text whose name fits the regular expression
    python3 program/tables.py names data LANES   all modules with their SHA-256
    python3 program/tables.py check data work/codec work/heads.txt LANES     make all of them in memory, compare the sums, write nothing

A narrow row needs its tubes; they are read out of the same tables, nothing has to be made before it. Nothing is read from outside this folder (`INPUTS.tsv`).

**Needed.** gcc and g++ with C++20 and 128-bit integers (tried with 14.2 and 15.2), Python 3.9 or newer (tried with 3.13 and 3.14, standard library only), xz. The first call compiles the reader (10 to 20 seconds, kept in `work/`). After that a file with tubes takes one to two seconds, a narrow row up to some ten seconds when it is asked for alone (its tubes are read first), all other files less than a second. Tried on AMD and Intel processors.

**With the small part alone** (`core-NN.zip`, without `second-NN.zip`): the word `core` at the end of `tables.py one` gives files with the same boxes, radii, series X, rectangles T and theorems, but new numbers in Y and in the magnitudes A and B, so other bytes. `tables.py core` tests whether the check still holds with the new numbers; the last section says for how many files that was done. Lean itself was not asked about these files. The sums of our list need both parts.

**What Lean reads while it compiles such a file:** only its imports. No data file, no planner.

**Heads.** The comment at the top of a text names the emitter and its certificate file. It is stored in the compiled file and stays as it was.

**How the tables were made.** `codec enc` read every text once, held it against the list of right sums, split it into the short lines and the numbers, and read its own record back before it was kept. `tables.py pack` sorted the records by name. The numbers of a first edition of these tables (twice as large, with a simpler forecast) were then written in the present form, and every number was compared.

**What was tested.** All 269,596 names stand in the tables with the sum of the list. Every one of the 269,596 texts was written again from the tables by this program and its SHA-256 was held against the list: all are right. Planted faults: 97, in 43 files by lot (one bit of the second part, one bit of the first part, or one digit of a short line): all were refused, and the 43 untouched files passed. 240 texts by lot, read again with `codec encfile`, gave the same records that stand in the tables.

**The small part alone, tested.** The inequality of the check was tested with the new numbers of Y on one file in thirty of all kinds (7,705 files with tubes) and on one in six of the files `FCPX.Box..` (6,568 files): it holds in all of them. This was done in whole numbers, not with Lean.
