# Enclosures of the steps of a program on one record

This program prints 104,520 modules of input 3, byte for byte: the packages `CCWA.ccL..`, `CCWA.ccM..`, `CCWA.ccR..` (101,278 files) and
`F2WA.ccR01` to `F2WA.ccR04` (3,242). Each file belongs to one RECORD, `recP`: two parameters with their centres `pc` and half widths `h`, and for
each of six complex coordinates two polynomials of degree 2 in the two parameters (`P`: real parts, then imaginary parts) with radii `rR`, `rI`; all of
them whole numbers over 2^80. The record is cut into LEAVES: a part of the box (`cell<i>`) and a range of a third variable t between 0 and 235/1024.

## What a file says

There is a fixed list of steps (add, multiply, divide, square root ..) with complex numbers, `EBLab.TPMonoI.rootProg`. For the leaf number i,

* `hs2_<i>`, `hl<i>`: for 74 of these steps a centre and two half sides, whole numbers over 2^256;
* `cok<i>`: a fixed test (`SymTM.MonoS4.monoStage1B4`) says yes on this table; Lean's kernel computes it;
* `s1_<i>` (`T0LK.S1R.Stage1SoundT4R`): take any point of the leaf, any six coordinates whose real and imaginary parts lie within `rR`, `rI` of the
  record's polynomials there, the inputs i and -1/2 + i sqrt(3)/2 and two square roots of expressions in t and the latter (principal values), and any
  values of the remaining inputs in small balls around them. Then the result of each of the 74 steps lies in its rectangle, and the conditions of the
  steps (for instance: no division by 0) hold.

The files above use `s1_<i>` to exclude the record. An enclosure that is too small would not pass the kernel's test.

## What it does

    bash make.sh MODULE OUT          one file, one to three seconds and half a second a leaf (most files have 1 to 6 leaves)
    bash make.sh all OUT LANES       all files, 13 GB; some 35 processor hours

It needs gcc and GMP (Debian, Ubuntu: `gcc`, `libgmp-dev`) and Python 3.10 or newer, its standard library only.

* `program/enclose.c` computes the same enclosures as the test in Lean: polynomials of degree 4 in three variables with whole coefficients over 2^256
  and a bound for the rest. Whole numbers only, so nothing depends on the processor or the compiler.
* `program/print_texts.py` starts it, gives it a record and its leaves, and writes the text.
* `data/program.txt`: the steps, one a line, and which of them are wanted. `data/records_NN.xz`: the 63,239 records, 88 whole numbers a line.
  `data/files.tsv.xz`: a line for each file: module, name of the record's old file and its line (they stand in the head comment), sign of three of
  the coordinates, chart, three exponents for scales, the tree of the leaves, number of the record. In a tree `a:b:code` stands for the range a/1024 to
  b/1024 of t; `t` = the range in two halves, `b` = the box in four parts, `l` = a leaf.

The records come from a search that is not part of this folder, and so do the trees: a record was cut until the test passed on every leaf. The
theorems do not hang on that search.

Test of all files against a list `module TAB SHA-256`:

    gcc -O2 -o enclose program/enclose.c -lgmp
    python3 -I -B program/print_texts.py ./enclose data check LIST LANES

Compared: all 104,520 files were written by this program, and every one has the SHA-256 of the published list of the texts.

It reads no file outside this folder (`INPUTS.tsv`: none). As texts the family has some 1.5 GB packed, the tables here have 56 MB.

## Compiling the files

Lean 4.35.0 with `-DElab.async=false` and one thread. The files read no data file and start no program while they are compiled.
