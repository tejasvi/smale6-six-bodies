# Certificates and closings of many small families in input 3, as texts

These are texts, not a program: 16 small families that stand below input 3 (the core window, `CoreTopFinalV41`, `HREST.ClosedAllV1` and the slice). They were written by many programs; the last column of `MAP.tsv` says in one sentence what a file of each family states, the fourth which families read it.

Many files hold the numbers of a certificate, a solution of a system of equations over a small box, and one test that the kernel of Lean computes on them (`by decide +kernel`). Others draw a conclusion from them, often `RG.RestBoxKillAll`: every end of a curve of solutions whose limit point lies in the set of the file satisfies the condition `Red9At` that the last step wants, apart from three special kinds that other files treat.

## Kinds of files

* 10,330 files `H<n>UV..`: one part of the exclusion of a piece with a pair of zeros (statement PK1).
* 9,296 files `I<n>Z<n>W..`: the check of one part of a window on a face at a zero.
* 539 files `R420O..`: one box of a branch: the numbers of its record and the test that links it to its neighbours (linkOK).
* 5,371 files `ZC<n>H<n>B..`: the certificate of one cell, tested over its whole box by the kernel (checkE, checkS).
* 2,928 files `ESCCL..`, three for each of 976 certificates of a cluster of two zeros: `D..` its numbers, `L..` that a computed value is not zero on the leaves of its tree, `C..` the closing theorem (LeafCloseDXr).
* 2,643 files `BDCQ<n>..`: leaves of a cover are closed for every mass of the outer body.
* 2,112 files `H<n>CL..`: the numbers of certificates of one row as data, and that one output of the equations differs from zero over each box.
* 1,538 files `RCO<n>C..`: up to 25 certificates of solutions over small boxes, each with the test checkE decided by the kernel.
* 1,056 files `H<n>HG..`: certificates of solutions over small boxes, each with the test checkE decided by the kernel.
* 183 files `WIN<n>P..`: one side of a tube beside a curve is closed for every mass of the outer body, by parts (LeafCloseDXrG).
* 2,661 files `FC<n>RLOW..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 1,554 files `FC<n>OBR..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 653 files `FOF<n>X..`: every end of a curve of solutions whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 221 files `LKCK..`: every end of a curve of solutions, in the sign class Mono, whose limit point lies in the set of this file satisfies the condition Red9At that the last step wants, apart from three special kinds that other files treat (statement RestBoxKillAll).
* 440 files `IY<n>L..`: theorems for single leaves of trees of small boxes, up to some hundred in one file, and their joins.
* 968 files `C<n>PDC..`: packed certificates of one chart with their tests; the files on top state RestBoxKillAll: every end of a curve of solutions whose limit point lies there satisfies the condition Red9At, apart from three special kinds.

160 more files of the same families stand in the library part and are not repeated here: `IY2L.AgreeMMK7V1`, `IY2L.AgreeMMK8V1`, `IY2L.AgreeMMT10V1`, `IY2L.AgreeMMT11V1`, `IY2L.AgreeMMT12V1`, `IY2L.AgreeMMT13V1`, `IY2L.AgreeMMT7V1`, `IY2L.AgreeMMT9V1`, `IY2L.AgreeTA10TV1`, `IY2L.AgreeTA10V1`, `IY2L.AgreeTA6V1`, `IY2L.AgreeTA9TV1`, ...

## The texts

42,493 names stand in `texts.list`, one a line, sorted. Every text was held against the published list of SHA-256 sums of the Lean texts before its comments were made neutral; the table beside the packs gives the sum of the text as it stands in the pack.
Together 18.4 GB plain and 3.08 GB packed (432 KB and 72 KB a file in the mean).

## Compiling

What Lean reads while it compiles such a file: only the files that it imports. No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Before the texts were packed, words that belong to our workshop (paths, accounts, hours) were taken out of comments, line by line; the code is untouched and the number of lines is the same. Most of these comments leave no trace in a compiled file. Where Lean stores the comment (`/-! .. -/` or `/-- .. -/`), `MAP.tsv` says "stored head changed" with the number of such files: their compiled file differs from ours in this comment only.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 42,493 files 23,254 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of this line other folders give a part of the files now, and what stays here, 1,088 files, says something else, in whole or in part (25 to 45 files of each were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `ZC13H1B` | 1,088 | about half: at every point of its box, in the range of the slice, the certificate gives a tip solution with the distances in its rectangles (`CertX`); lifts of a seam over its parts (`SeamLiftP`); tests of certificates, as the sentence says; a few closings |
