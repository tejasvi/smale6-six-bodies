# Boxes with open classes

    bash make.sh PMSLAB.PW_d1_1o2_3o4Bx0V1 OUT      writes OUT/PMSLAB/PW_d1_1o2_3o4Bx0V1.lean
    bash make.sh ALL OUT                            writes all 9,548 files

`program/print_row.py` writes the Lean files `PMSLAB.<box>*` from the 197 tables in `data/`, one table a box. `make.sh` calls it and reads nothing outside this folder. `MAP.tsv` counts the kinds of files. The theorem that uses all of them is `RCCOV1L.NPBPM.AllV5`.

## What such a file says

The largest kind, 3,113 files, states the facts of one record, for instance `ZO LAY_n3d8s184 KT_PW CS HS RC119`: once layout, table and box are known to be good, record 119 has them. A record is a tube: numbers for a box of parameters, for the centre of a small box of unknowns that moves with the parameters, and for its size. If it passes its test then, for every value of the parameters in the box, the tube holds exactly one solution of a system of equations; the other facts say which unknowns are not zero there and give bounds for the size or the sign of some quantities. `MAP.tsv` names the statement of every other kind.

## The tables

Plain text, packed with zstd (`--long=27`). The head of `program/print_row.py` names every line. A record stands there in Lean's own form, with `#abc` for the hexadecimal number abc and `~5` for the literal 5.

## Where the numbers come from

They were searched in floating point, not derived, and rounded to whole numbers. Nothing about the search enters the proof. The tables here were read back out of the Lean files of the proof. The program writes these files again from them: all 9,548 come out byte for byte.

## Head comments

The comments `/-! .. -/` at the head of the files `RecV1` and `FV1` name their maker and the program that first wrote them. They are stored in the compiled file, so they stay as they are.

## Versions, time, options

Python 3 (tried with 3.13 and 3.14, standard library only) and zstd. One file takes about a second. Lean 4.35.0, Mathlib at commit 56a005855ea1, `-j 1 -DElab.async=false`. A box takes about 0.7 processor hours in Lean, and up to 20 GB of memory for the files `Ch`. Lean reads nothing but the imported files while it compiles these. The proofs in the files `Li`, `Ro` and `Fr` have the form `first | .. | ..`; Lean may store a warning there, with the path of the text.

## What does not repeat to the byte

Nothing. A new search would give other numbers for the same boxes.
