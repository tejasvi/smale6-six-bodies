# Certificates of a system of equations, many in a file

1,538 Lean files (`RCO17C.HX.E..`, input 3): 1.6 GB of text out of 46 MB of data. The twenty other files of the package `RCO17C` stand in the common library.

**What the files say.** A chart of the masses has three parameters and six equations for six complex unknowns, in 127 files 26 equations for 26 unknowns (solutions that come close to each other are followed together there); they are written as a program in every file. A certificate belongs to a small box of the parameters: the solution as power series of degree 5 in the parameters, one for each unknown (`c0_X`, `c1_X` ..), the inverse of the Jacobian along it as power series of degree 3 (`c0_Y` ..), and radii. The kernel computes for each certificate that the test `checkE` is true (`c0_ok`, `c1_ok` ..). From this follows (`MixTMS.checkE_sound`, in the library) that at every point of the box the equations have exactly one solution within the radii. The files hold 32,347 certificates in all, up to 25 each.

## How it is called

    bash make.sh RCO17C.HX.E.newc9_R_M_TM_c9p_x_c03_c000 OUT

writes `OUT/RCO17C/HX/E/newc9_R_M_TM_c9p_x_c03_c000.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes two to four seconds. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:RCO17C.HX.E.c5S10a`.

**What is computed.** The numbers came out of a search in double precision, rounded to whole multiples of 2^-64. The start points of the search were not kept, and the last places of the series `X` depend on them. So the program computes the true series from the box and a rough start (12 bits a number) and corrects it by the stored differences. `Y` is computed from the `X` of the text by the same operations in the same order as it was made, and corrected in its last places. A certificate takes 1.4 KB of the tables in place of 50 KB of text.

* `program/certificate_lists.py`: reads the tables and writes the text.
* `program/codec.c`: prediction and stored differences (an adaptive arithmetic coder).
* `program/series.c`: the two power series, in double precision with a fixed order of the operations.
* `program/numbers.c`, `program/fused_exact.h`: the inverse of a complex matrix in a fixed order of the operations.
* `data/index.xz`: the table of every module; `data/certificates/<table>.xz`: two lines a file, a head (names, program, boxes, SHA-256) and the coded numbers.
* `data/charts.json`: the equations of the eight charts as straight-line programs.

## The same bytes on every machine

`series.c` and `numbers.c` do every step in one fixed order with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), so nothing depends on the processor, on a library or on its version. Every text is held against its recorded SHA-256 before it is written; if a compiler changes the order of the operations, the program says so and stops with code 3.

**Tested.** Every one of the 1,538 texts was made with this program on an Intel processor (Sapphire Rapids, Python 3.13.5) and has the listed SHA-256. The tables had been made, and each text printed from them, on an AMD processor (Zen 4, Python 3.14.4).

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules. The head of a text names its first maker, the writing program and the certificate files in short; these names mean nothing beyond that.
