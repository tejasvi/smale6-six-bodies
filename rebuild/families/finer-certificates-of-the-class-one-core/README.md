# Finer certificates of the class one core

7,772 Lean files (package `C1F`, input 3): 2.7 GB of text out of 17 MB of data.

**What the files say.** A chart of the masses has three parameters and a system of equations for its unknowns, written as a program (`C65CORE.Q1P` and nine others, in the library). A certificate belongs to a small box of the parameters. The kernel computes that the test `checkG` is true for its numbers. From this follows (`FLW494.zero_on_box`, in the library): at every real point of the box the equations have a solution, and every unknown lies in its rectangle. Each file holds one to eight certificates on the parts of one box, 35,933 in all; for each the theorem `ok` says that the test is true. The files `CSC1P.TB..` read them.

A certificate consists of

* `pc`, `h`: middle and half width of the box, in units of 2^-64;
* `Xn`: the solution as a power series of degree 5 in the three parameters, for every unknown;
* `Yn`: the inverse of the Jacobian along it, power series of degree 3;
* `rR`, `rI`: radii; `HC`: for every unknown the middle of its rectangle and the two half widths.

## How it is called

    bash make.sh C1F.B_9472_b0_fdfdfd_s3_C OUT

writes `OUT/C1F/B_9472_b0_fdfdfd_s3_C.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes two to three seconds, most of it for the compiler. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:C1F.B_94`.

**What is computed.** The numbers came out of a search in double precision, rounded to whole multiples of 2^-64. The start points of the search were not kept, and the last places of the series `X` depend on them. So the program computes the true series from the box and a rough start (12 bits a number) and corrects it by the stored differences. `Y` is computed from the `X` of the text by the same operations in the same order as it was made: nine tenths of its numbers come out as they are, the others need a few bits. The rectangles follow from `X` and the radii by whole-number arithmetic. A certificate takes 450 bytes of the tables.

* `program/certificate_texts.py`: reads the tables and writes the text.
* `program/codec.c`: prediction and stored differences (an adaptive arithmetic coder).
* `program/series.c`: the two power series, in double precision with a fixed order of the operations.
* `program/numbers.c`, `program/fused_exact.h`: the inverse of a complex matrix in a fixed order of the operations.
* `data/certificates/<group>.xz`: two lines a file: a head (names, programs, boxes, SHA-256) and the coded numbers.
* `data/charts.json`: the equations of the ten charts as straight-line programs.

## The same bytes on every machine

`series.c` and `numbers.c` do every step in one fixed order with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), so nothing depends on the processor, on a library or on its version. Every text is held against its recorded SHA-256 before it is written; if a compiler changes the order of the operations, the program says so and stops with code 3.

**Tested.** Every one of the 7,772 texts was made with this program and has the published SHA-256: when the tables were made on an AMD processor (Zen 4, Python 3.14.4), and all of them again on an Intel processor (Sapphire Rapids, Python 3.13.5; a quarter of a processor hour). 254 of them were made once more with a build and a C library that use no fused instruction: the same bytes.

## Compiling

Lean reads nothing but the imported modules. The head of a text names its first maker, the writing program and the certificate files in short; these names mean nothing beyond that.
