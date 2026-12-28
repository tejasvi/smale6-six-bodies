# Records on boxes of two parameters

    bash make.sh PPAC.P000F7S00CkT0 OUT      writes OUT/PPAC/P000F7S00CkT0.lean
    bash make.sh ALL OUT                     writes all 458,869 files

`program/print_box.py` writes 458,869 of the 461,273 Lean files `PPAC.*` from the 2,807 tables in `data/`, one table a box. `make.sh` calls it and reads nothing outside this folder. The other 2,404 files, all of the leaves 080, 081 and 084, go out as texts (`texts.list`). `MAP.tsv` counts the kinds of files. The theorem that uses all of them is `P3BC.PAFinalV1`.

## What such a file says

The kernel computes a test on the numbers of this file and it answers yes, for instance `kcheckT (mkTAN (famG (grpOf r)) (leafD r)) = true` for every record `r` of a list. A record is a tube: numbers for a box of parameters, for the centre of a small box of unknowns that moves with the parameters, and for its size. If it passes its test then, for every value of the parameters in the box, the tube holds exactly one solution of a system of equations (theorem `kcheckT_exists_unique` in `TM2GK.KrawTEx`). `MAP.tsv` names the test of every kind of file.

## The tables

Plain text with whole numbers, packed with zstd (`--long=27`). The head of `program/print_box.py` names every line. A record is one line of 860 whole numbers in the order of the fields of the Lean structure.

## Where the numbers come from

They were searched in floating point, not derived, and rounded to whole numbers over 2^80. Nothing about the search enters the proof. The tables here were read back out of the Lean files of the proof. The program writes these files again from them, and all 458,869 come out byte for byte. Seven files stand in the tables as they are (`text`): four files `Leaf` of another form and three small helper files.

## Head comments

The comments `/-! .. -/` at the head of the files name the makers and the programs that first wrote them. They are stored in the compiled file, so they stay as they are.

## Versions, time, options

Python 3 (tried with 3.13 and 3.14, standard library only) and zstd. One file takes about half a second. Lean 4.35.0, Mathlib at commit 56a005855ea1, `-j 1 -DElab.async=false -D linter.unusedVariables=false`. Lean reads nothing but the imported files while it compiles these.

## What does not repeat to the byte

Nothing. A new search would give other numbers for the same boxes.
