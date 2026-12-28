# Certificates of the class one core

31,869 Lean files (the certificates of the packages `C65CORE`, `C65CA`, `C65CB`, `C65HOLE` and `C1FW`, input 3): 3.0 GB of text out of 35 MB of data. The other files of these packages are not written here; the finer certificates of the same core (`C1F`) have a folder of their own.

**What the files say.** A chart of the masses has three parameters and a system of equations for its 2, 7, 8, 9, 12, 16 or 22 unknowns, written as a program (26 of them, `C65CORE.Q1P`, `C65CORE.PM`, `C65HOLE.PAm1` and so on). A certificate belongs to a small box of the parameters. The kernel computes that the test `checkG` is true for its numbers (theorem `ok`). From this follows (`FLW494.zero_on_box`, in the library): at every real point of the box the equations have a solution, and every unknown lies in its rectangle. Nearly all files hold one certificate, those of `C1FW` up to eight; 32,958 in all.

A certificate consists of

* `pc`, `h`: middle and half width of the box, in units of 2^-64;
* `Xn`: the solution as a power series of degree 5 in the three parameters, for every unknown;
* `Yn`: the inverse of the Jacobian along it, power series of degree 3;
* `rR`, `rI`: radii; `HC`: for every unknown the middle of its rectangle and the two half widths.

## How it is called

    bash make.sh C65CA.L9401_b0_edfde_C OUT

writes `OUT/C65CA/L9401_b0_edfde_C.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes two to three seconds, most of it for the compiler. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:C65CA.L94`.

**What is computed.** The numbers came out of a search in double precision, rounded to whole multiples of 2^-64. The start points of the search were not kept, and the last places of the series `X` depend on them. So the program computes the true series from the box and a rough start (12 bits a number) and corrects it by the stored differences. `Y` is computed from the `X` of the text by the same operations in the same order as it was made, and corrected in its last places. The rectangles follow from `X` and the radii by whole-number arithmetic. A certificate takes 1,000 bytes of the tables.

* `program/core_certificates.py`: reads the tables and writes the text.
* `program/codec.c`: prediction and stored differences (an adaptive arithmetic coder).
* `program/series.c`: the two power series, in double precision with a fixed order of the operations.
* `program/numbers.c`, `program/fused_exact.h`: the inverse of a complex matrix in a fixed order of the operations.
* `data/index.xz`: the table of every module; `data/certificates/<table>.xz`: two lines a file, a head (names, programs, boxes, SHA-256) and the coded numbers.
* `data/charts.json`: the equations of the 26 charts as straight-line programs.

## The same bytes on every machine

`series.c` and `numbers.c` do every step in one fixed order with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), so nothing depends on the processor, on a library or on its version. Every text is held against its recorded SHA-256 before it is written; if a compiler changes the order of the operations, the program says so and stops with code 3.

**Tested.** Every one of the 31,869 texts was made with this program and has the published SHA-256: when the tables were made on an AMD processor (Zen 4, Python 3.14.4), and all of them again on an Intel processor (Sapphire Rapids, Python 3.13.5; a third of a processor hour). 114 of them were made once more as a processor without the fused instruction makes them: the same bytes.

## Compiling

Lean reads nothing but the imported modules. The head of a text names its first maker, the writing program and the certificate files in short; these names mean nothing beyond that.
