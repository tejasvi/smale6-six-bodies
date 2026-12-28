# Lemmas beside the inputs: 16 small families, as texts

These are texts, not a program: 16 small families that the main proof uses beside its 39 inputs, for instance the closing of joined clusters (`C116..`), of slices (`B1NL..`) and of mixed cases (`G4HCs..`). The last column of `MAP.tsv` says in one sentence what a file of each family states, the fourth which families read it.

## Kinds of files

* 4,472 files `C<n>b..`: 1,709 files `WD.C..L<n>`: many small boxes of two parameters; the kernel computes for each that its points satisfy one of the listed tests (`checkM`). 804 more files `WD.C`: the rectangle with its tests (`Base`), and that every point of it satisfies one of them or lies in a box that is left to other files (`PRect`, in `G` and `Top`). 268 files `WD.J`: what a passed test means for the masses. 1,017 files `WD.MG`: a quantity of the masses equals the one that a program computes, times powers of a few variables. 459 files `WD.B`: the steps of these programs one by one as formulas; 153 files `WD.P`: the programs. 62 files with general lemmas and the closing.
* 4,467 files `B<n>NL..`: lists of terms of large polynomials as packed numbers, and tests that the kernel computes on them.
* 3,666 files `F<n>RCF..`: the kernel computes the box test chkHB with stated radii and it answers yes.
* 3,594 files `G<n>HCs..`: boxes of a mixed case of joined clusters are closed (BoxClosedMix), with the lemmas they need.
* 2,615 files `M<n>JQ..`: the kernel computes the box test chkHB with stated radii and it answers yes.
* 2,229 files `C<n>g..`: 1,215 files `..Sub<n>`: one expression of the tests written in the variables of a chart, as a quotient with powers of the variables taken out. 244 files `GM..`: two forms of one condition are equivalent. 494 files (`GM..Mean`, `GP5J..`, `HT..`): what a passed test means: the points of a box that satisfy it are settled (`TestMeansR`). The rest: such identities for the terms of a program, and general lemmas.
* 808 files `R<n>HUTM..`: the enclosure of one quantity over a box by a Taylor model.
* 555 files `Hord..`: coefficients of the Taylor expansion of one expression in general form.
* 360 files `CBP..`: identities between the polynomials of a mixed case for pairs of couplings, checked by the kernel.
* 286 files `RMean..`: identities that bring expressions in masses and distances into the variables of a chart (`Sub_..`, 180) or into a shorter form (`Red..`, 90, with the denominators that are not 0); four files `Final_F<n>`: under the stated conditions `Phi5` is not 0 where `Phi3` is 0; lemmas for these.
* 281 files `RLink..`: the steps of a straight-line program as definitions, and their link to the formula that the program computes (MeanTF); in 80 files `V..`: from the tests follows the condition that excludes the point (`KillCondBF`).
* 274 files `C<n>rP<n>..`: 225 files `..Sub<n>`: one expression of the tests written in the variables of a chart, as a quotient with powers of the variables taken out; eleven files `..Final`: the closing statement (`Killed`); programs and lemmas for these.
* 138 files `HSDP..`: chart lemmas for pairs of couplings: a solution of the first system at the substituted point solves the system of the chart.
* 37 files `EngHord..`: canonical forms of the terms of an expansion of a determinant.
* 35 files `C<n>KitP<n>..`: thirteen programs (`Prog`), the closing statement of each (`Final`: `Killed`), and nine files with such expressions in the variables of a chart (`ES`).
* 18 files `HR<n>EqOm..`: cones of a fan inside one ray, and what holds for curves that run to infinity inside them. For `C<n>b..`, `C<n>g..`, `RMean..`, `C<n>rP<n>..` and `C<n>KitP<n>..` the one sentence of `MAP.tsv` names only one kind of these files, or none; this list is right.

50 more files of the same families stand in the library part and are not repeated here: `B1NL.A3.Ic_t2_E`, `B1NL.BRowsLinkV1`, `B1NL.BTDataV1`, `B1NL.BridgeHiV1`, `B1NL.BridgeLoV2`, `B1NL.BridgeV1`, `B1NL.CertIdV1`, `B1NL.CertV1`, `B1NL.ElabV1`, `B1NL.FrameGenV1`, `B1NL.FrameV1`, `B1NL.HeavyV1`, ...

## The texts

23,835 names stand in `texts.list`, one a line, sorted. Every text was held against the published list of SHA-256 sums of the Lean texts before its comments were made neutral; the table beside the packs gives the sum of the text as it stands in the pack.
Together 5.9 GB plain and 1.58 GB packed (246 KB and 65 KB a file in the mean).

## Compiling

What Lean reads while it compiles such a file: only the files that it imports. No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Before the texts were packed, words that belong to our workshop (paths, accounts, hours) were taken out of comments, line by line; the code is untouched and the number of lines is the same. Most of these comments leave no trace in a compiled file. Where Lean stores the comment (`/-! .. -/` or `/-- .. -/`), `MAP.tsv` says "stored head changed" with the number of such files: their compiled file differs from ours in this comment only.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 23,835 files 18,991 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
