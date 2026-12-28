# Tubes beside two pole curves

4,903 Lean files (package `WCDT`, input 3): 6.99 GB of text out of 98 MB of data.

**What the files say.** In the charts of input 3 some coordinates of a root grow without bound beside two curves of the mass space (called 68 and D3 in the names). New charts, scaled at the curve, take away the pole. Round each curve lie pieces, one for each of nine steps along the curve and each side (R, T, L, and B for D3): 63 pieces. Over each piece 120 roots are followed.

* `WCDT.T<piece>.M<number>` (3,564 files, 82,186 certificates, nearly all of the bytes): up to 24 certificates in a file. The kernel computes that the test `leafB` is true for the numbers of a certificate. From this follows (`WCDT.TL.leaf_real`, in the library): at every real point of a small box of three parameters the six equations of the chart have a solution whose six coordinates lie in the six rectangles `r0 .. r5`.
* `WCDT.U<piece>.Dat` (63): the certificates of a piece sorted by its 120 roots. `.F<number>` (428): for every point of the piece a certificate holds this root, in the coordinates of input 3. `.Hul` (63), `.S<number>` (446), `.Le` (63): hulls of the boxes of each root, and tests over them in whole numbers. `.R<number>` (126): rough bounds for the roots of two of the kinds.
* `WCDT.U<piece>.Tile`, `.FinC` (63 each): the piece as one tile, in the form in which the rows of input 3 use it.
* `WCDT.L68n<number>`, `WCDT.L74n<number>` (18) and `WCDT.N..` (6): the tiles round a curve, joined: they take every point of the branch in a box outside the ordinary boxes.

## How it is called

    bash make.sh WCDT.T68s6R.M14 OUT

writes `OUT/WCDT/T68s6R/M14.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes two to three seconds, most of it for the compiler. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:WCDT.T68s6R`.

**What is computed.** A certificate holds the solution as six power series of degree 5 in the three parameters (`X`), the inverse of the Jacobian along it as 36 power series of degree 3 (`Y`), radii and the six rectangles. The numbers came out of a search in double precision, rounded to whole multiples of 2^-64. The start points of the search were not kept, and the last places of `X` depend on them. So the program computes the true series from the box and a rough start (12 bits a number) and corrects it by the stored differences, some 9 bits a number. `Y` is computed from the `X` of the text by the same operations in the same order as it was made: three quarters of its numbers come out as they are, the others need a few bits. The rectangles follow from `X` and the radii by whole-number arithmetic.

* `program/tube_texts.py`: reads the tables and writes the text.
* `program/codec.c`: prediction and stored differences (an adaptive arithmetic coder).
* `program/series.c`: the two power series, in double precision with a fixed order of the operations.
* `program/numbers.c`, `program/fused_exact.h`: the inverse of a complex matrix in a fixed order of the operations.
* `data/tubes/<piece>.xz`: two lines a file: a head (charts, boxes, the names and sums of the certificate files as they stand in the head of the text, SHA-256) and the coded numbers.
* `data/charts.json`: the equations of the 63 charts as straight-line programs.
* `data/short.xz`: the 1,339 other texts as they are.
* `data/new_sums.tsv`: see the next section.

**Neutral head.** The head of a text (`/-! .. -/`, a comment that Lean stores) names the certificate files it was made from. In 285 files (`names/tubes-with-a-neutral-head.xz`) a folder of our machines stood in front of these names; there it is replaced by `local/`, nothing else is changed. `data/new_sums.tsv` gives the SHA-256 of these texts as they come out here and beside it that of the text which was compiled; with the old head every one of them has that sum.

## The same bytes on every machine

`series.c` and `numbers.c` do every step in one fixed order with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), so nothing depends on the processor, on a library or on its version. Every text is held against its recorded SHA-256 before it is written; if a compiler changes the order of the operations, the program says so and stops with code 3.

**Tested.** Every one of the 4,903 texts was made with this program and has the listed SHA-256 (the 285 of the section above with their old head): when the tables were made on an AMD processor (Zen 4, Python 3.14.4), and all of them again on an Intel processor (Sapphire Rapids, Python 3.13.5; half a processor hour). 154 files of three pieces were made once more as a processor without the fused instruction makes them: the same bytes.

## Compiling

Option `-DElab.async=false` (it also stands in the files). Lean reads nothing but the imported modules. The head of a text names its first maker, the writing program and the certificate files in short; these names mean nothing beyond that.
