# Lifts of records where the ratio m4/m0 of the end masses is large: as texts

Input 3, the closed ends (`HREST.ClosedAllV1`). A record is a small box of two ratios of masses, `r2 = m2/m1` and `r3 = m3/m1`, with six polynomials around a root of the limiting equations, all in whole numbers. Over a record a curve of solutions can end in several ways, one for each choice of signs; each choice is a lift. These files settle the lifts for the part of the masses where `m4/m0` is large.

These are texts, not a program: 99,865 Lean files, 97,126 of them with the SHA-256 that stands in the list of the Lean sources. In the other 2,739 (long files that were cut into parts, and the 47 files `FC1G`) the names of makers were taken out of a plain comment for this release; compiled files do not hold plain comments. The table `TEXTS` beside the packs has the SHA-256 of every text as it stands there. `texts.list` names them, `MAP.tsv` says what each kind of file states. 85 more modules of the same package, the general theorems, stand in the common library.

## What the files say

* `HVRK.Prod.<batch>.D<n>` (27,722 files): up to 100 lifts to which no positive masses belong. For each lift there is a namespace `R<k>` with the record, an enclosure of the product `bm5 * conj bm1` of two mass terms, a test of that enclosure on every cell of the box, and theorem `deadP` (`DeadOK`): for no solution that the record describes is the mass ratio `m5/m1`, here `bm5 / bm1`, a positive real number.
* `HVRK.Prod.<batch>.E<n>` (2,929 files): the same with a longer program for the enclosure (`DeadOK5`).
* `HVRK.Prod.<batch>.M<n>` (33,308 files): lifts that can occur, in groups `G<g>` of records that share one tree of leaves. The kernel tests the enclosures on the cells of each record and the leaves of every branch. Theorem `recKill_<k>` is `RG.RestBoxKillAll` of a set of limit points: the root lies in the region of the record, `m4/m0` is in the chart for ratios of at least 256, and one of the listed branches holds.
* `HVRK.Prod.<batch>.M<n>b`, `..h`, `..p<k>` (2,549 files): the longest files `M<n>` were cut into parts that compile side by side; the file `M<n>` then only puts them together.
* `HVRK.Comp<..>.<batch>.M<n>c` (33,308 files): one companion for each file `M<n>`. From the same enclosures it gives `RG.RestBoxKillAll` for the same records with `m4/m0` from 19 to 256, in four bands, and for a box where two faces meet.
* `HVRK.FC1G.FC1<..>.B<n>` (47 files): all lifts of one certificate together (`HVRF.FL.HvLeafKill` on the set of the certificate), in the form the chain above reads.
* `HVRK.HvR5ChainC1` and `HVRK.HvR5ChainC1L`: general theorems on leaves beside a corner.

`RG.RestBoxKillAll B` says: every end of a curve of solutions whose limit point lies in `B` satisfies the condition `Red9At` that the last step wants, apart from ends of three kinds that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`).

A line such as `-- record 0: c2_10_b0.jsonl line 0 sigma 0` names the list and the line from which the numbers of a record were copied, and the sign.

## Size

34.9 GB plain, 2.3 GB packed in the order of the names with zstd (level 16) and a window of 128 MB (`--long=27`), 23 KB a file; counted over all files.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Compiling

Lean 4.35.0 and Mathlib as for the whole proof, with `-DElab.async=false --threads=1`.

## How they were written

By programs that repeat the integer arithmetic of the kernel tests, search a small number of cells and leaves for which the tests pass, and write the result. The numbers of the records come from an earlier computation. The head comments name the program that wrote a file and its maker; they are stored in the compiled files and were left as they are.
