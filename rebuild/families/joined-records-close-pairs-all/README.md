# Joined records of close pairs

This folder writes 145,818 Lean files: all modules `FC1RPG.*`, `FC1OBL.*`, `FC1OCS.*`, `FC1CPZ.*`, `FC1K1C.*` and `FC1PAR.*`. They stand below input 3 (the core window, `hMonoHR`).

## What the files say

A *record* is a small box of two ratios of masses, `r2 = m2/m1` and `r3 = m3/m1`, for a close pair, with a choice of sign (`σ`). It comes from a list of certificates (`c`). The closing statement is `RG.RestBoxKillAll B`: every end of a curve of solutions whose limit point lies in the set `B` satisfies the condition `Red9At` that the last step wants, apart from three special kinds that other files treat. Here `B` always holds points of the sign class "Mono" only (`GBRestQ.MonoGPn`, `MonoGP3n`; the class stands inside the definitions of the seven sets and of the region `RgS0` of the parts).

| files | number | content |
|---|---|---|
| `FC1RPG.<group>.G<cover>_tl<n>_g<σ>` | 132,353 | one record: seven theorems `kill`, `killConj`, `killL`, `killLConj`, `killLAll`, `killLAllConj` and (but for 3,806 early files) `killW`, for the seven sets `B` over this record that the files above need. `killW` is the one for all six orders of the labels |
| `FC1OBL.G<cover>_tl<n>_g<σ>`, `FC1OCS.G..` | 5,903 and 4,991 | the same for other records. 2,100 files `FC1OCS.*` have an earlier form without `killLAll` and `killLAllConj`; 81 others have no statement for the mirrored record |
| `FC1CPZ.*`, `FC1K1C.*`, `FC1PAR.*` | 2,571 | up to 25 small boxes each, with one theorem for each of the seven pieces of the range of `s`, in the form that the files `FC1RPG.*` read |

A file of the first two kinds joins finished theorems. The record is covered by tight boxes (theorem `tl<n>` of the module `KCPP.Link..` or `KCPOE1.Link..`; four of them in 135,352 records, one in 7,764, seven to 81 in the other 131), the range of `s` by seven overlapping pieces. For each box and each piece another file proves that no curve of solutions ends there, apart from three kinds of ends that other files treat (`RG.RestBoxKillAll`). The file checks in the kernel that box and piece are the right ones (`ag_..`, `b_..`) and puts them together (`cells`, then the seven theorems).

`<group>` only tells the round in which the file was written.

## How to call it

```
bash make.sh FC1RPG.RZ5A.Gc27_44_b2_v9b_tl425_g0 OUT     # one file, less than a second
bash make.sh --all OUT                                    # all of them, about two minutes, 3.4 GB
python3 program/glue.py --table data/records.jsonl.zst --sums     # only names and SHA-256
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder. The programs explain the fields of their tables at the beginning.

## Where the data come from

Nothing here is searched. A line of `data/records.jsonl.zst` (31 bytes a record, packed) names the certificate, its cover and the finished theorems that are joined; a line of `data/cells.jsonl.zst` the theorems that are cut into the seven pieces. A wrong line would be refused by Lean.

## Same bytes

All 145,818 files were written once by `make.sh --all` of this folder, as it lies here, in 47 seconds, and every text was compared with the published list of SHA-256 sums of the Lean texts: 143,718 are the same. Nothing in the texts depends on the machine, the time or the order.

neutral head: in the other 2,100, all of them `FC1OCS.*` with the earlier form, one comment in front of the theorem `killW` named a note of ours; these words were taken out, with the same number of lines. Nothing else differs: with the old words in their place all 2,100 texts have the sum of the published list. Both sums of these files stand side by side in `data/new_sums.tsv.zst`. The answers of this comparison: `test/all-files.txt`.

Short names in the heads of the files are names of writing programs and kits. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DmaxHeartbeats=0 -DElab.async=false -R <root of the texts> -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`. Lean 4.35.0, Mathlib at commit 56a005855ea1. Such a file reads only the files that it imports and starts no other program. A file of the first two kinds takes some ten processor seconds.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
