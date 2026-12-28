# Boxes without a root

This folder writes 644,856 of the 701,572 files `CSFRB.*`, `S0EYR.*` and `S0EAB.*`; 43,955 are texts in the folder `boxes-without-a-root-rest-as-texts`, and 12,761 in `single-files-as-texts`. They are used by inputs 24 to 27 (module `NPCOWN1.FILL.StageNPCV13`).

## What the files say

* `S0EYR.*` and `S0EAB.*` are *parts*. The last theorem of such a file ends in `Ex (PtR ..) B0 U0`. By the definition of `CSFR.Ex` in the library: no point of `Q` over the base box `B0` has its root in the disc `U0`. `B0` gives the lower and upper ends of `s`, `A` and `T`, `U0` a centre and a radius; all of them are whole numbers in units of 2^-40.
* `CSFRB.<field>` is the top file of a *field*. Its theorem is `ok : HasBox (LeadCoreSU 1) (PinBoxQ ..) (UDiscQ ..)`. `HasBox C S U` is defined in the library as `∃ (n : ℕ) (F : Fin n → PieceC C), BoxRoot F S U`: some pieces serve the box `S` with the root disc `U`. The box has six fractions (the ends of `s`, `A`, `Tau`), the discs of `u2` and `u3` three each. The file joins the parts of its field: it imports them and uses their theorems `ex`.

Outside of a field nothing of it is named but the theorem `ok` of its top file (`test/named-outside-of-a-box.txt`: read out of the compiled files, no exception).

## Two ways, and the rest

| way in `MAP.tsv` | files | what it means |
|---|---|---|
| `program` | 192,169 | the text comes out byte for byte (17,917 top files, 55,099 of `S0EYR`, 119,153 of `S0EAB`) |
| `box` | 452,687 | the field is made anew: the name `CSFRB.<field>` and the statement of `ok` stay, the parts may be others, more or fewer (25,339 top files, 427,348 parts) |
| texts | 12,761 | not here: the folder `single-files-as-texts` (the program gave another cut, or no answer in time, or came near the time limit of its round, see below) |
| texts | 43,955 | not here: the folder `boxes-without-a-root-rest-as-texts` (1,847 fields and 42,108 parts that these programs cannot write) |

Why some fields do not repeat: the program searches for a cut of the box. Some rounds of that search ran against a time limit, so another machine finds another cut; others were closed by settings that are not recorded. Any cut is good that Lean accepts. Such a field is written by the newest version of the planner.

## How to call it

```
bash make.sh CSFRB.g_s1h_a20_t10_r2__s2_0_0_0 OUT      # all files of one field, a few seconds
bash make.sh S0EYR.g_s1h_a20_t10_r2__s2_0_0_0_p0 OUT   # the same field, asked for by one of its parts
python3 program/make.py --list                          # all fields and their rounds
```

One call writes all files of the field; a call for a file that stands in `OUT` already ends at once. For 249,982 of the 427,348 parts that are made anew by box the program cannot tell the field from the name of the part and says `no such field`: ask for the top file `CSFRB.<field>` that imports the part (the lists `imports.01` to `imports.16` of the release name it; `rebuild.py` asks this way by itself). Several calls may run side by side into one `OUT`.

It needs Python 3.8 or later without further packages, a C compiler (`cc`, or the variable `CC`) and the program `zstd`. Nothing is read outside this folder. Three small helpers are built from `program/helper/*.c` at the first call.

Seconds for one field on one processor: names `g_s..` 1 to 20, `b_RB..` 20 to 200, `b_LOW..` 10 to 200, fields with parts `S0EAB` 30 to 900, by box with the newest planner mostly 1 to 785 (up to four processors); of 100 fields drawn by lot six took more than 50 minutes, the longest 6,371 seconds, because the rounds that are tried first run up to their limits of time.

## What is in it

* `program/boxes`, `boxes1`, `boxes5`, `boxes6`: the writers of the parts `S0EYR`, four sets of modules (`5` and `6` for boxes at or beside a pole); `program/plan` and `program/cells`: the versions of the two planners that wrote the parts `S0EAB`, one folder a version; `program/convert`: the second step for `S0EAB`, from the text of the planner to the shorter form of the files, one program a version.
* `data/fields.tsv.zst`: one line a field: the box and the two discs as exact fractions, the round or rounds, the number of the field in its round, the version of the second step. The column `head` is only the number that stands behind the word *root* in the comment at the top of the file.
* `data/rounds.tsv`: writer, version, arguments and settings of each round.
* `names/`: the module names of each way.
* `test/`: what was tried, see below.

The search uses floating point to choose cuts and centres. Every number in a text is a whole number, and Lean checks each one.

Short names in the comments at the top of the files are names of writing programs and have no other meaning. They stay because Lean keeps such a comment inside the compiled file.

## What was tried

* Byte for byte: all 18,117 fields of this way were written anew in a bare Debian 13 and compared file by file. In 17,827 every file came out with our SHA-256, and these fields stay with the program. 108 more came out right, but needed more than half of the time limit of their round; in 93 some or all parts came out with another cut; in 44 only the word behind *root* in the first comment is another; 41 ran into the time limit, and 4 gave no text. The files of these 290 fields that this concerns, and 22 parts that no call writes, are given as texts, 12,761 files. The helpers were built without fused operations; Intel and AMD processors gave the same texts.
* By box: 78 fields drawn by lot (`test/draw-by-box.tsv`): the program closed 78 of them, each with the box and the discs of ours. With the order of the rounds that stands in `data/fields.tsv.zst` now, 100 further fields drawn by lot were searched again: all 100 gave data, each with the same statement at its top as ours. A field that it does not close would end with a message and write no file; before it writes, the program looks whether every imported part is there.
* By Lean: four whole fields made anew by box were compiled, every part and the top file (`test/whole-fields-by-lean.tsv`; for the top files with the two sums of `content-sums`). Lean accepted all 36 files; the axioms are the three below.

## Compiling

`lean -DElab.async=false -j 1 --root=<root of the texts> -o X.olean X.lean`, first the parts, then `CSFRB.<field>`. A few parts import others of the same field (`_r1`, `_b`); these come first. Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads only the files that it imports and starts no other program. A part takes from half a minute to some ten minutes and 7 to 12 GB of memory, a top file some ten seconds.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
