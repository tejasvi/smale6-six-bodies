# Leaves of the fold strips

This folder writes the Lean texts of 259,350 modules: the leaves with which the strips along the fold are covered.

* `RCF1W4c.....K..`, `RCF1W4q.....K..`, `RCF1W4m.....K..` (each with nine parts D, E, Y, S, PL, PR, PB, PT, C): eight leaves a set, models of order 2. `c` and `m` belong to the first chart of the strip, `q` to the second; `m` are mirror images of other leaves.
* `RCF3W4h.....L..` and its part D: one leaf, models of order 3, second chart.

A leaf is one box of the strip. The part D holds its numbers: the centre and the half-widths of the box, the polynomials of the model on it and the radii. The other parts let the kernel test these numbers one condition at a time, and the module without a letter puts the tests together to the theorem `ok`.

## Call

    bash make.sh MODULE OUT

A set of order 2 is written whole (ten modules), a leaf of order 3 with its part D (two modules). The folder needs nothing from outside. `program/make_one.py` finds the record, `program/order2` and `program/order3` write the text. The programs copy numbers out of the record, pack them for the kernel and write the statements; whether the numbers are right is decided by Lean alone.

## Data

`data/records/<piece>.jsonl.zst`: one JSON line a leaf, 3,991 files, 4.2 GB. The records were found by a search (a tiling of the strip, least squares fits along the curve, Newton steps); the search is not part of this folder. `data/pieces.tsv`: piece, the name of its record file that the texts print, lines, SHA-256 of the unpacked file. `data/leaves_order3.tsv.zst`: leaf of order 3, line of its record.

## Does it repeat to the byte

Order 2: yes, 190,110 files with the listed sums. Order 3: all but one line, a neutral head. The numbers are whole numbers and fractions, no floating point. Tested: all 259,350 files were written by this folder and compared by a second hand. Every one of the 190,110 files of order 2 has the published SHA-256 sum, every one of the 69,240 files of order 3 the sum that stands in `texts.new-sums.tsv.zst`; of order 3 a draw of 3,226 files, with the old head line put back, all have the published sums.

The neutral head: a text of order 3 stores one comment that names the file its record came from. Here it names the file in `data/records` and the line there; the listed texts name working files of the search. So the 69,240 files of order 3 have other sums than the list, as texts and compiled, and differ from the listed texts in this one line alone (18 files compared line by line; with the old line put back they have the listed sums). `texts.new-sums.tsv.zst` has the SHA-256 of all 69,240 texts as this folder writes them; the old sums stand in the list.

## Versions, time

Python 3 (standard library only; used with 3.13 and 3.14) and zstd. One processor: a set of ten modules 0.6 to 6 seconds, a leaf of order 3 about 5 seconds. Everything together about 60 processor-hours.

Lean 4.35.0, options `--threads=1 -DElab.async=false`. While it compiles, Lean reads no file and starts no program beside the imported modules.

## Texts in place of a program

2,070 modules, listed in `texts.list`: `RCF1W4y..` (sets for pairs of mirror boxes) and `RCF1W4c0000`, `RCF1W4c0001`; their record files are not in this folder. The first 1,990 take 44 MB packed together, some 22 KB a file.
