# Slabs of certified roots that have to be cut in two directions (input 3)

A program, grade A: it writes the same text byte for byte. 13,929 Lean files, the modules `MonoProd1.FPN.<name>`. As texts they have some 11 GB (829 KB a file, measured on 6,141 of them); this folder has 6 MB. The records they stand on, the first stages and the other slabs come out of the folder `first-stages-faces-and-covers`.

    bash make.sh MonoProd1.FPN.RCHg1018S10G0B1 OUT

writes `OUT/MonoProd1/FPN/RCHg1018S10G0B1.lean`. Python 3 is enough. The folder reads nothing from outside of it.

## What the files say

A name such as `RCHg1018S10G0B1` is made of the module with the first stage, `MonoProd1.RC.Hg.P1018.S10`, its sign `G0`, and a slab. A record is a certified root over a small box of two parameters; a slab is an interval of a third parameter s: from 0.1 to 0.15 (`B1`), from 0.15 to 0.2295 (`B2`), or a piece between 0.01 and 0.1 (`O1` to `O4`, `X1` to `X3`); a letter behind it only keeps the names apart. `data/settings.tsv` has the intervals; at inner ends they are longer than the round numbers by 10^-7, so that neighbours overlap.

Theorem `kill` has the form `RG.RestBoxKillAll (RCF2.EP.cellGPP c dP σ B0 chartK1 Rg)`: for all real masses and every end of a curve of solutions over them, if its normalized point lies over the record `dP` with sign `σ`, with the coordinates of the chart in the box `B0` and the point in the region `Rg`, and none of three special conditions holds, then `GBR9.Red9At` holds for it: positive masses and the other facts listed there lead to a contradiction, so there is no such end. The hypothesis `hLab` restricts it to ends whose label of signs, a number from 0 to 47, is one of 24 (`S24`: those with eps = 1).

The file cuts the slab in s (`t2L`). On every piece and for every label there is a reason, the entry of `routeL`: either a closed formula (`om_..`), or a condition on the roots for all values of a further parameter t, tested on the pieces of two more trees, `t3L` for small t and `t4L` for large t (`qT_..`, `qU_..`). The first 471 steps of that second program do not contain t; their values are stored once for each piece (`PBm`, `midOf`) and proved in `pA_..`.

## What the program does

* `program/first_stage.py` makes the first stage of the record again (the same file as in the other folder): balls for the values that the second programs read.
* `program/gen_crossings.py` halves the slab in s until every label is closed on every piece, by the formula (`data/k1npq_r5f_v2.json`) or by the conditions on the roots (`data/qtail_r5_v4h2.json`), for which it halves the intervals of t; then it prints the text. All of it in Taylor models of order 2 with whole numbers.

Lean computes every bound again; the program is not trusted.

## Files

* `program/write_one.py`: from the name to the call of the two programs. `program/tm2mir_v1.py`, `gk_tm2_v1.py`, `gk_aa_v1.py`, `tm2_slp_mirror_v3.py`, `packtm_v2.py`: arithmetic and packing. `program/fast.py`, `tm2_core.c`: optional, see below.
* `data/modules.tsv.xz`: module, module of the first stage, sign, setting, number of the record. `data/settings.tsv`: the 19 settings. `data/records/`: the 8,096 records that are used, 512 in a file. The other files in `data/` are the programs as lists of steps.

Comments were taken out of `gen_crossings.py` and of the helper modules, and fixed paths were replaced by paths beside the program; nothing else was changed.

## Time, and the compiled core

In plain Python a file takes between half a minute and some 20 minutes. A small C program does the same whole-number arithmetic about ten times faster:

    gcc -O2 -ffp-contract=off -o program/tm2_core program/tm2_core.c -lgmp

If `program/tm2_core` stands there, `make.sh` uses it; the bytes are the same. It needs the library GMP.

## What was compared

All 13,929 files were written by this program with the compiled core on a machine with AMD processors, and the SHA-256 of each was held against the published list: all are the same. One file was also written in plain Python, on another machine, with the same bytes. One file lies in `samples/`.

## Versions

Python 3.13.5, nothing beyond the standard library. Lean 4.35.0 and Mathlib as for the whole proof, options in `MAP.tsv`. While it compiles such a file, Lean reads nothing but the imported modules.

## Stored heads

The first comment of every file names makers and an earlier edition of the program; it is part of the published texts and stays.
