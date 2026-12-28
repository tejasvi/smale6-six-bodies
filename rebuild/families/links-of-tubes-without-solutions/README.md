# Links of tubes without solutions

This folder writes 49,586 Lean files, the modules `EKPL.<SET>.L<nnnn>`. They are used in input 3, on curve I, by the cells `P1CG.*` below the module `CoreTopFinalV41`. 672 more files of the package `EKPL` come as texts (see the end of this page).

## What the files say

A **tube** is a small box in three real parameters together with enclosures of eight complex functions over this box: polynomials with a radius for the error. It is a record in a file of the package `P55L` or `P55N`. A solution of the equations that lies in the tube has the values of these functions inside the enclosures.

A **certificate** is a record in a file of the package `EKPK` (or `APHK`, `APKK` where the phase is used as well). It holds the same box and the same enclosures in a shorter form, and Lean's kernel has checked there that such a solution cannot have positive masses, or cannot have the sizes that belong to its masses.

A file of this folder joins the two, for 40 tubes, in some large sets for 80. For each tube there are three steps:

| theorem | content |
|---|---|
| `r<n>_rec` | the numbers of the tube, written in the form of the certificate, are the numbers of the tube (kernel) |
| `r<n>_agr` | they are the numbers of the certificate (kernel) |
| `r<n>_killK` | therefore `Q12F.TubeKillK` holds for the tube. It speaks of the solutions inside the tube with positive mass ratios for which the complex number `p` (the first two parameters) is not 0 and lies inside the unit circle: every end of a curve of solutions over such a solution with the signs of the core (`D14 = i s D01`, `D24 D01 = - D14 D02`, `D34 D01 = - D14 D03`) lies in a killed set, that is a set for which it is proved elsewhere that it contains no end of the kind in question (`RG.RestBoxKillAll`) |

## How to call it

```
bash make.sh EKPL.WX100.L0000 OUT     # one file, a fraction of a second
bash make.sh --all OUT                # all 49,586 files, 1.6 GB, some seconds
python3 program/links.py --sums       # writes nothing, prints the SHA-256 of every text
python3 program/links.py --list       # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder (`INPUTS.tsv`: none).

## Where the data come from

`data/<SET>.tsv.zst` is one table a set: which tube (module and record) belongs to which certificate, and the kind of the tube. There are 518 sets with 2,429,791 tubes. They were made while the tubes and the certificates were made; nothing is computed here. A wrong line would be refused by Lean, because then the numbers differ. `program/links.py` explains the columns at its beginning. Some sets have more tubes than the proof uses; `data/names.txt.zst` names the files that it uses.

## Same bytes

All 49,586 files were written with this program and compared with the published list of SHA-256 sums of the Lean texts: 49,586 are the same. Nothing in the texts depends on the machine, the time or the order.

The head of each file names the program that wrote it first and the makers of the tubes and of one rule by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean -DElab.async=false -o L0000.olean L0000.lean`, with the files that it imports on `LEAN_PATH`: the tubes, the certificates and one library module (`EKPS.LinkV1`, `EKPW.LinkW1`, `APH.LinkV1`, `APH.LinkV2` or `APK.LinkV1`). While Lean compiles such a file it reads only the files that it imports and starts no other program. It takes about 25 seconds to load the imports and then about one second a tube. We did not compile files out of this folder again; the texts are the published ones.

## The files that come as texts

`texts.list` names 672 files: 501 of the root cell at the pole (`EKPL.P`, `EKPL.S`, `EKPL.Tab`; 6 MB packed) and 171 of nine small sets of the kind described above, whose tables were not kept.
