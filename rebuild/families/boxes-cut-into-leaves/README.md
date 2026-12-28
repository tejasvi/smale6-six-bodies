# Boxes cut into leaves

    bash make.sh NPXLC1.OAP.r1sE.C00092G.L0TW3V1 OUT      writes OUT/NPXLC1/OAP/r1sE/C00092G/L0TW3V1.lean
    bash make.sh ALL OUT                                  writes all 60,833 files

`program/print_set.py` writes the Lean files `NPXLC1.OAP.<set>.<box>.*` from the 579 tables in `data/`, one table a box, 50 sets of boxes. `make.sh` calls it and reads nothing outside this folder. `MAP.tsv` counts the kinds of files. The theorem that uses all of them is `RCCOV1L.NPBPM.AllV5`.

## What such a file says

The kernel computes a test on the numbers of this file and it answers yes, for instance `chunkBC LAY_n3d8s184 KT_W (pins LAY_n3d8s184 CS HS) R 57 1 = true`: record 57 of the list `R` passes. A record is a tube: numbers for a box of parameters, for the centre of a small box of unknowns that moves with the parameters, and for its size. If it passes its test then, for every value of the parameters in the box, the tube holds exactly one solution of a system of equations. Other tests of the package say that tubes are apart or that a tube of a leaf goes over into one of its box; `MAP.tsv` names the test of every kind of file.

## The tables

Plain text, packed with zstd (`--long=27`). The head of `program/print_set.py` names every line. A record stands there in Lean's own form, with `#abc` for the hexadecimal number abc and `~5` for the literal 5. The files of a box carry `W3`, `W4` or `W5` in their names, after the version of the table `NPBS3P.TabCornWP3V..` that they import; the program knows the three forms.

## Where the numbers come from

They were searched in floating point, not derived, and rounded to whole numbers. Nothing about the search enters the proof. The tables here were read back out of the Lean files of the proof. The program writes these files again from them: all 60,833 come out byte for byte.

## Head comments

The comments `/-! .. -/` at the head of the files name their maker and the program that first wrote them. They are stored in the compiled file, so they stay as they are.

## The other 75 files of the package

They are no output of this program. 39 stand in the library (`names/library.txt`); the other 36 go out as texts (`texts.list`), 9 MB, .3 MB packed.

## Versions, time, options

Python 3 (tried with 3.13 and 3.14, standard library only) and zstd. One file takes about a second, for the largest box some seconds. Lean 4.35.0, Mathlib at commit 56a005855ea1, `--threads=1 -DElab.async=false`, 1 GiB of stack. Lean reads nothing but the imported files while it compiles these.

## What does not repeat to the byte

Nothing. A new search would give other numbers for the same boxes.
