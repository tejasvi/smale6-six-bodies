# Certificates of four families, written from stored numbers

A program with its tables. It writes 15,881 Lean files of four families: 1,399 of `X2LT`, 2,850 of `R0SO` (both below input 3), 6,590 of `DomK1G` and 5,042 of `EscK1G` (both below input 33). 37 more names of `DomK1G` are in the library.

**It prints stored numbers.** It is not the search that found them, and nothing in a file is computed anew. The texts have 8.5 GB, 2.5 GB when they are packed as they are; the tables here have 1.2 GB. The reason is the way in which these files write their certificates: many coefficients are put side by side into one long integer, which stands in the text in decimal digits, and most of the coefficients are small. In decimal digits that cannot be seen, in binary digits it can.

    bash make.sh MODULE OUT                                 one file
    python3 -B program/texts.py -l NAMES OUT PROCESSES      a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

## What a file says

* `X2LT.KLT.*`, `X2LT.KLP.*`: strip lines of a pair tube, no end of a curve of solutions has its block in the stated set, in the sign class k (one of the three mixed ones) and with 19 m0 <= m4, apart from the kinds that other files treat (`RLF1.LeafCloseDXrG`).
* `R0SO.*`: leaves over whole sides of tubes: the same statement, but only for ends that have m0 + m4 >= 10000 (m1 + m2 + m3 + m5) as well (`LeafCloseDXrG`).
* `DomK1G.*`: one cell: every leaf of its tree is tested by the kernel, and a bound holds for all zeros in its tube.
* `EscK1G.*`: one cell: every leaf of its tree is tested by the kernel, and a given property holds for all zeros in its tube (`killedS`).

## The tables

`data/` has 76 blocks of neighbouring files, each in three parts (`program/streams.py` puts them together):

* `<block>_words.xz`: the texts, with `$` in place of a new long number, and `~` with two signs in place of a long number, a name or a small index that stood shortly before;
* `<block>_codes.xz`: four signs for each new number: whether it is written as it is or as the difference to the number at the same place of the last line of the same kind, how many binary zeros at its end are left out, and how many signs it takes;
* `<block>_signs.xz`: the numbers in binary, seven bits a sign.

`data/index.xz` says in which block a text stands. The program works with whole numbers only: the same texts on every machine.

Every one of the 15,881 files was written once from these tables alone and compared: all are right (15,633 have the sum of the published list, for the other 248 see below). Two files of every form and the largest of each family (143) were written again under Debian 13 with its own Python 3.13: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Neutral head

In 248 files of `DomK1G` some words of a stored head comment `/-! .. -/` that belong to our workshop were taken out, line by line, nothing else changed. `data/new_sums.tsv` holds for each of them the name, the SHA-256 of the published list and the SHA-256 of the text as this program writes it. Their compiled files differ from ours in this stored comment alone.

## Versions and time

Needs python3 (3.8 or later) and nothing else. One file takes one to three seconds, the largest (65 MB) sixteen; all files half an hour of one processor, with .4 GB of memory a process at most.

Lean 4.35.0. The option in the table was not looked up for these files. A file reads nothing while it is compiled and starts no program.
