# Certificates and closings in the strips of the slice

41,622 Lean files (packages `TJZL1H`, `SLCN`, `SLC9`, input 3): 2.2 GB of text out of 45 MB of data. Three further modules of these packages (`SLCN.AlgV1`, `SLCN.DoorV1`, `SLCN.LeafV1`) stand in the common library.

**What the files say.** A chart of the masses has three parameters and six equations for six complex unknowns, written as a program in every file. A certificate belongs to a small box of the parameters: the solution as six power series of degree 5 in the parameters (`c0_X`), the inverse of the Jacobian along it as 36 power series of degree 3 (`c0_Y`), and radii. The kernel computes that the test `checkE` is true for these numbers (`c0_ok`). From this follows (`MixTMS.checkE_sound`, in the library) that at every point of the box the equations have exactly one solution within the radii.

* `TJZL1H.B<block>S<part>` (27,760): boxes near a cluster of solutions, cut into small parts; one certificate a file.
* `SLCN.C.<name>`, `SLC9.C.<name>` (9,683 and 1,070): the same kind of certificate for boxes that meet the strips of the slice.
* `SLCN.L.<name>`, `SLC9.L.<name>` (2,253 and 642): the closings: no end of a curve of solutions has its block in the set of solutions that a certificate holds over its box, for both signs, in the sign class k (one of the three mixed ones) and with 19 m0 <= m4, apart from the kinds that other files treat (`RLF1.LeafCloseDXrG`).
* `SLC9.T.<name>`, `SLC9.P.<name>` (107 each): a box that was cut into parts, put together again.

## How it is called

    bash make.sh TJZL1H.B0001S004 OUT

writes `OUT/TJZL1H/B0001S004.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes two to three seconds, most of it for the compiler. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:SLC9.C`.

**What is computed.** The numbers came out of a search in double precision, rounded to whole multiples of 2^-64. The start points of the search were not kept, and the last places of the series `X` depend on them. So the program computes the true series from the box and a rough start (12 bits a number) and corrects it by the stored differences. `Y` is computed from the `X` of the text by the same operations in the same order as it was made, and corrected in its last places. A certificate takes 1.1 KB of the tables in place of 56 KB of text.

* `program/strip_texts.py`: reads the tables and writes the text.
* `program/codec.c`: prediction and stored differences (an adaptive arithmetic coder).
* `program/series.c`: the two power series, in double precision with a fixed order of the operations.
* `program/numbers.c`, `program/fused_exact.h`: the inverse of a complex matrix in a fixed order of the operations.
* `data/certificates/<group>.xz`: two lines a file: a head (names, program, box, SHA-256) and the coded numbers.
* `data/charts.json`: the equations of the six charts as straight-line programs.
* `data/short.xz`: the 3,109 other texts as they are.
* `data/new_sums.tsv`: see the next section.

**Neutral head.** The head of a text (`/-! .. -/`, a comment that Lean stores) names the first maker and the writing program in short; these names mean nothing beyond that. In the 2,895 files `SLCN.L` and `SLC9.L` and in the 107 files `SLC9.T` a few words about the order of our work are taken out of the head, the number of lines stays the same. `data/new_sums.tsv` gives the SHA-256 of these texts as they come out here and beside it that of the text which was compiled; with the old head every one of them has that sum.

## The same bytes on every machine

`series.c` and `numbers.c` do every step in one fixed order with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), so nothing depends on the processor, on a library or on its version. Every certificate text is held against its recorded SHA-256 before it is written; if a compiler changes the order of the operations, the program says so and stops with code 3.

**Tested.** Every one of the 41,622 texts was made with this program on an AMD processor (Zen 4, Python 3.13.5) and has the listed SHA-256 (the 3,002 of the section above with their old head). The tables had been made, and each certificate text printed from them, on an Intel processor (Sapphire Rapids, Python 3.14.4).

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules.
