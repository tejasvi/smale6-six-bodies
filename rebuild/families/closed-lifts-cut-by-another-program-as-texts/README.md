# Closed lifts of stored certificates, on finer certificates of the parts: files of an earlier cut, as texts

The same two families `SMKF..` and `SMKS..` as in the folders `closed-lifts-from-certificates-1` to `-4`, whose program writes most of them. The 611 files named here are not written by that program: most of them are parts of long lifts that another program had cut (their names end with B, C, or P and a number), some are single files of an earlier edition.

These are texts, not a program: each has its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below `CoreTopFinalV41`.

## What they say

Each stored certificate describes a solution of six equations in six complex unknowns over a small box of three positive parameters: over every point of the box there is one inside a tube around a stated centre. It has two lifts, A and B; in lift B three coordinates (`d12`, `d13`, `d23`) have the opposite sign. A file says for one or several such lifts that they are closed over the box: every end of a curve of solutions whose point belongs to this lift satisfies the relation `Red9At`, apart from three kinds of ends that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). `GBR9.Red9At` is an implication that ends in `False`: with positive masses and the further properties that its premises list, there is no such end. The file says nothing about other solutions over the same box. In the words of the library this is `RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCert<name>.c<k>_data false)` for lift A, with `true` for lift B; the set `CellDF` holds the points over the box whose coordinates are this lift of a solution inside the tube. The theorems are called `kill`, one for each lift.

* 90 files hold whole lifts, or join the parts of a long one.
* 80 files `G..B` and `G..C` hold what the parts of a long lift share: its centres with their test, and the first facts on its box.
* 441 files `G..P01`, `G..P02`, .. hold parts of a long lift.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The heads of the files name the programs and makers that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
