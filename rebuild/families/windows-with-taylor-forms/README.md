# Windows with Taylor forms (package CORECLEB)

A program with its tables. It writes 78,482 Lean files, 33 GB, byte for byte; the tables take 61 MB. The files are used in input 3, below `HREST.ClosedAllV1`: the windows by the files `CORECLEB.D.L..`, and these by the package `CORECL`.

## What the files say

| files | number | what they say |
|---|---|---|
| `CORECLEB.W.<run>_<n>.<part>.All` | 78,099 | the statement `RestBoxKillAll` for one window, a box of parameters inside one cell, and there for the points over the certified root of the record of the file with a real positive ratio r_K = m4/m0, in the sign class `MonoGPn` and with a label in the list that the file names: for all masses, no end of a curve of solutions has its limit point there, because a contradiction follows from the facts that the proof has shown for such an end (`Red9At`). Three special kinds of ends are left out; other files treat them. The file holds its numbers, the tests on them that the kernel computes, and the theorem (`killN` and similar) |
| `CORECLEB.D.L<cell>` | 381 | for one cell: every point in question lies in a window whose statement `RestBoxKillAll` is proved |
| `CORECLEB.CLTZgV1`, `CORECLEB.CLTZgNegV1` | 2 | two statements that the other files share |

`<run>` is the name of the run that made the window, `<n>` its number there, `<part>` is `NONE` or the number of a part.

How a window is proved: a first calculation gives enclosures of 23 values over the window (`outsL`, tested by `s1_i`); from them a second one, a list of 565 steps (`gS`) and one of some 80 for each label (`gL`, `gB`), gives enclosures of all
the quantities of the final inequalities, and trees in one more variable T (`t3L`) show that these hold everywhere. The enclosures are Taylor forms: a polynomial of degree two in the parameters with an error, all in whole numbers in units of 2^-80.

## What the program does

`data/part_*.txt.xz` keep the texts in a short form (`program/windows.py`): what stands around the large definitions as it is; the enclosures of the first calculation, once for all windows that share them; the lists of steps once for all; and
for the constants of a window seven small numbers. The rest is computed out of what stands in the file itself:

1. the box of every leaf from the box of the window and its trees;
2. the constants 94 to 118 (`cs_i_j`): the middles of 25 values of the calculation, when these constants are nothing and the scales are one;
3. the enclosures `midS_i_j` (48 values) and `midL_i_j` (11 values for each label) by `program/taylor.c`, which rounds every step exactly as the checking program in Lean does it.

There is no floating-point number in the program, so the texts are the same on every machine. The searches that chose the windows and the trees, and the first calculation, are not in the folder. Nothing depends on them: Lean checks the
enclosures of the first calculation and every window, and the files `D` say that no window is missing.

## Use

    bash make.sh CORECLEB.W.BK256b01p06Z_00160.NONE.All OUT
    bash make.sh check OUT 64

`python3` (tried with 3.9 and 3.13, its syntax is that of 3.8; nothing beside its own library), `gcc` and the GMP library with its header (package libgmp-dev). The C program is compiled at the first call. One file takes half a second; all
33 GB took three minutes with 62 lanes. The program reads nothing outside this folder.

Result of `check`: texts right 78482, other sum 0.

## Heads

The comments at the head of the files name the programs that printed them; these short names have no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program.
