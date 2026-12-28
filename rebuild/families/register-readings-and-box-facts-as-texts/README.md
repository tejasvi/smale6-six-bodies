# Straight-line programs read back as formulas, and facts on single boxes, as texts

These are texts, not a program: two families whose files are long but alike, so that they pack well.

* `L13Low` stands below the module `RealCurve.C25OrbM5Final` (curves of solutions that run to the edge of the space of configurations). A straight-line program computes the coordinates of a curve near its end. A file `L13Low.L1.<name>` proves for every register of one such program a closed formula in the variables of the chart; the file `L13Low.Br.<name>` turns these formulas into the statement about the chart that the files above read (theorems `bridge` and `hbr`).
* `RCEngG9B<number>MainV1` stands below input 3 (`HREST.ClosedAllV1`). For one box of a chart it takes the program (`ProgV1`), the reading of its registers (`BridgeV1`) and the tree of tests (`TreeV1`) together: strict inequalities between the quantities of the chart that hold on the whole box.

## Kinds of files

* 1,376 files `L13Low\.L1\..*`: for every register of one straight-line program over a chart near the end of a curve: a closed formula in the variables of the chart (theorems r0, .., e<n>, f<n>).
* 1,376 files `L13Low\.Br\..*`: the formulas of one program give the statement about its chart: at every point of the domain one of the listed tests holds (theorems bridge and hbr).
* 14 files `(?!(?:L13Low\.Base1|L13Low\.L2f|L13Low\.L2w2)$)L13Low\.(?!L1\.|Br\.).*`: written by hand: lemmas on the charts at the low end that the files Br use.
* 4,928 files `RCEngG9B[0-9]+MainV1`: strict inequalities between the quantities of a chart on one whole box, out of the program of the box, the reading of its registers and its tree of tests.

3 more files of the same families stand in the library part and are not repeated here: `L13Low.Base1`, `L13Low.L2f`, `L13Low.L2w2`.

## The texts

7,694 names stand in `texts.list`, one a line, sorted. Every text is held against the published list of SHA-256 sums of the Lean texts.
Together 5.8 GB plain and 0.16 GB packed. A file of `L13Low` has 2.0 MB plain and 50 KB packed, a file of `RCEngG9` 46 KB plain and 1.5 KB packed.

## Compiling

What Lean reads while it compiles such a file: only the files that it imports. No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.
