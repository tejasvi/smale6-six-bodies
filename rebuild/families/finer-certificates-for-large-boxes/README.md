# Finer certificates for the parts of a large box

These are texts, not a program: 59,790 Lean files, all modules whose names begin with `OLTD.` or `OLTC.`, each with its SHA-256 in the list of the Lean sources (in the heads of the `OLTC` files with `..d` and `..q` half a line that named a program was taken out, so these 17,575 texts have another sum). `texts.list` names them, `MAP.tsv` says what each kind of file states. They are used in input 3 (`HREST.RestCellAllFinalV1`), by the modules `HVRKM.CoreKill.*` below `CoreTopFinalV41`. Packed they take about 0.8 GB, some 13 KB a file.

## What a file says

The module `MixTMCensus<name>` holds certificates `MixTMCert<name>.c<k>`. A certificate says: over each point of a box in three positive real parameters there is a solution of six equations in six complex unknowns, inside a stated box around its centre (one radius for the real and one for the imaginary part of each unknown). It has two lifts, A and B, for the two signs of a square root. For such a lift the files prove

    theorem kill : RG.RestBoxKillAll (P1H1B.HG.CellH MixTMCert<name>.c<k>_data ..)

in the words of the files: no end of the kind in question over the whole certificate cell, for all labels (the predicate `RG.RestBoxKillAll` leaves out three special kinds of ends, `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `RG.EqCubesAt`; other files treat them). Here the certificate of the large box alone is too coarse for that. So the box is halved again and again, each part gets a finer certificate of its own, and on each part one or several *leaves* decide (in the words of the files: mass sign, light, sharp ratio, ray and ratio).

* `OLTD.<name>_c<k>A` (or `B`) is one lift in one file. It has three sections: `..AB` checks the certificate of the large box once (`ck`); `..AP00`, `..AP01`, .. hold the parts, for each the data of the finer certificate, the check that it is one and lies inside the large one, the leaves with their checks, and the statement for the part (`.._leaf`); the last section joins the parts (`kill`).
* `OLTC.*` is the same for 1,758 lifts whose text would be too long for one file, cut without a change: `..d` is the first section, `..q000`, `..q001`, .. are the parts, `OLTC.<name>_c<k>A` joins them.

Everything is checked by calculation in Lean's kernel, with `decide +kernel` or with `fast_decide`, which calls faster twins of the same checks (`SMJ.FastV1`).

## Where the numbers come from

They were searched. A program in floating point halves the box, computes a finer certificate for each part by Newton's method, and looks for a leaf that decides on it; the numbers of the leaves are then computed once more in exact integer arithmetic. The texts hold the numbers that passed; nothing about the search enters the proof. The writer changed many times while the work went on, and it reads the records of that search; a new search would give other numbers and prove the same statements. So the texts themselves are given here.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled with `--threads=1 -Dlinter.all=false -DElab.async=false`. In a random draw the check of a file took on average about one minute (`OLTD`) and about two minutes (`OLTC`) on one processor.
