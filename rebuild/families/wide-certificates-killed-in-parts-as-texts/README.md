# Lifts of wide certificates, closed part by part: as texts

This folder names 219,568 Lean modules that go out as texts, about 3.9 GB packed. `texts.list` holds the names, one a line, sorted; `names/` holds the same names by kind, one list for each line of `MAP.tsv`. All of them stand below input 3 of the closing theorem.

## What a file says

A wide certificate (the texts say "huge") belongs to one solution of the equations of a chart over a large box of three real parameters. It comes from another family (`MixTMCert..`, `MixTMCensus..`). Over every solution there are two lifts, A and B: the point itself and its image under `negD` (`liftOfB`). The theorem of a whole lift is

    kill : RG.RestBoxKillAll (P1H1B.HG.CellH <certificate> false)        false: lift A, true: lift B

`CellH` is the set of the points over the solutions of the certificate on that lift. `RestBoxKillAll` speaks of ends of curves with six masses: for every end whose point lies in the set it gives `GBR9.Red9At`, that is, from a list of facts about the end (positive masses, a determinant that is not 0, and facts that other theorems of the proof have shown for the ends that remain) follows a contradiction. Three kinds of ends are left out in the statement itself, and other theorems treat them: `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `RG.EqCubesAt`.

One test over the whole box is too coarse. So the box is cut into parts, and every part has a fresh certificate of its own and two theorems: `.._kill`, the same statement for the fresh certificate, and `.._leaf` (`P1H1B.HJ.LeafWH`), every solution of the wide certificate in this part belongs to the fresh one. A fresh certificate is closed by tests on the signs of the masses, on a light body, on sharp ratios, or by a tree of these tests, which the kernel runs. `P1H1B.HJ.cellH_of_treeH` puts the parts together.

The name of a module says where it belongs: `<package>.<box>_c<number><A or B>` is the whole lift. With `P..` behind it, it holds some of the parts; with `B`, the check of the wide certificate; with `H`, that check and all parts in one file; with `d` or `q..`, a block of a file that was too large for one compilation. Most lifts need the first kind alone: then check, parts and join stand in one file.

## Where the numbers come from

They were searched: a program halves the box until every part has a certificate that passes the tests, and a second program prints what was found. That second program holds the same numbers in another order, so a table for it would be no smaller than the texts. This is why the texts go out.

## The packs

| pack | bytes | texts |
|---|---|---|
| `wide-certificates-killed-in-parts_00.tar.zst` | 1035048618 | 98114 |
| `wide-certificates-killed-in-parts_01.tar.zst` | 1061622675 | 48278 |
| `wide-certificates-killed-in-parts_02.tar.zst` | 1041695418 | 49617 |
| `wide-certificates-killed-in-parts_03.tar.zst` | 780239164 | 23559 |


`packs.tsv` has the SHA-256 of every pack, `table.tsv.zst` has module, SHA-256 of the text and pack. A pack is one tar: `zstd -dc --long=27 PACK | tar -xf -` ; inside: the path of the module with `.lean`, sorted by package and name.

| first part of the name (`#` = digits) | files | plain MB | packed KB a file |
|---|---|---|---|
| `P#CW#` | 38688 | 1685 | 10.14 |
| `P#H#CV#` | 10040 | 1407 | 22.93 |
| `SMUP` | 1417 | 1029 | 127.47 |
| `SMUS` | 2486 | 836 | 58.52 |
| `SMUL` | 3804 | 816 | 33.99 |
| `SMUW` | 981 | 708 | 126.43 |
| `SMUX` | 2034 | 695 | 57.53 |
| `SMPD` | 7694 | 666 | 14.53 |
| `SMUAB` | 3143 | 645 | 34.13 |
| `SMUAN` | 3577 | 690 | 29.76 |
| `SMUM` | 3736 | 625 | 27.13 |
| `SMFA` | 15528 | 733 | 6.45 |
| `SMUAG` | 1344 | 594 | 73.90 |
| `SMUO` | 3599 | 544 | 24.08 |
| `SMUQ` | 2731 | 512 | 31.72 |
| `SMPK` | 4408 | 462 | 16.93 |
| `SMUN` | 3687 | 460 | 20.17 |
| `SMPC` | 5721 | 435 | 12.20 |
| `SMUV` | 3833 | 384 | 15.93 |
| `SMUBT` | 1686 | 371 | 34.84 |
| `SMUJ` | 3235 | 367 | 17.35 |
| `SMPG` | 3672 | 321 | 14.97 |
| `SMUAP` | 509 | 350 | 104.99 |
| `SMUDD` | 392 | 292 | 116.90 |
| 65 more | 91623 | 8197 | 13.7 |


## The heads of the texts

Every text was held against the list of SHA-256 sums of the Lean sources when it was taken, and again after the packing. The heads name the programs and makers that wrote the texts first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file. In 799 texts (the blocks) the head also named a folder; the folder is taken out there, nothing else: `changed_heads.tsv` has both sums. Their compiled files differ from ours in this one line of comment.

What Lean reads while it compiles such a file: only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1. The options in `MAP.tsv` are those of the build scripts that are known; not every file was asked, hence the question mark.
