# Trees near the fold

A program that writes 186,329 Lean files of input 3, `P4BFD.FDA.…`, each byte for byte as it was compiled.

## What such files say

In one chart of the configuration space (`RCOV2.Chart`) an end of a curve of solutions has a complex number w (`w = sg * xi3`). Near the fold 1 - w^2 is small
against w. There the four real numbers r13, r23, Re w, Im w are cut into tiles, and every tile is treated once for each choice of signs. One such case is a
**unit**. It has ten real coordinates: the four numbers of the tile, the real and imaginary parts of two more quantities, and two that are not used.

A program P (a list of additions, multiplications, inverses and roots of complex numbers) computes from the ten coordinates and a list of constants KC a list of
results. `PhiG` has four clauses, one for each pair of signs; a clause is a list of tests on the signs of real and imaginary parts of results.

| file of the unit `<PROGRAM>T<NAME>` | what it holds |
|---|---|
| `.._base` | the constants KC and the statement `QK xs`: in every clause of `PhiG` at least one test holds for the results at the point xs |
| `.._c0`, `.._c1`, .. | kernel checks (`treeCheckN`) that `QK` holds on a part of the box: the box is halved until, for each clause, one test holds on the whole piece |
| the unit itself | puts the parts together: `tK_root : ∀ xs, InBox .. xs → QK xs` for the whole box |
| `.._scale` | `hat_raw`: with KC every result is the result with the constants of the chart (`KCraw`) times a power of two, so the signs are the same |
| `<PROGRAM>Excl_<NAME>V2` | `excl_v..`: no end that satisfies the equations of the chart (`AFactsGenZ`) and belongs to this case has its four numbers in the tile |

The last step goes through: each test that can hold contradicts one of the equations or inequalities that an end satisfies.

The programs `CVfull` and `CVkeep` treat larger tiles. A unit of them may hand boxes on: its statement `QO xs` says that xs lies in one of the boxes of the list `OB`
or that `QK` holds (for `CVfull` with one of up to 109 lists of constants, `QKA`). The programs `PAspac06L48` and `PAsm07c6L48` compute further results, and two of
their coordinates are first moved by a linear map (`A`, `b` in `.._base`).

| program | units | program | units |
|---|---|---|---|
| `COpp0dec` | 7,408 | `COmp0dec` | 7,428 |
| `COpp0decH` | 32 | `COmp0decH` | 12 |
| `PAspac06` | 505 | `PAsm07c6` | 526 |
| `PAspac06L48` | 33 | `PAsm07c6L48` | 12 |
| `CVfull` | 3,720 | `CVkeep` | 7,128 |

The programs themselves, `PhiG` and the proofs of what the tests mean are 138 further files (`P4BFD.FDA.<PROGRAM>ProgV1`, `..PhiGV1`, `..CnfF0V1` and others).
This program does not write them; they stand among the texts of the release.

## What the program does

`bash make.sh MODULE OUT` writes the text of MODULE to `OUT/<path>.lean`. It reads nothing outside of this folder.

The texts have 16.7 GB, the tables 11 MB: a box and its halves are written out in every theorem, as whole numbers of 155 digits, and the constants as one whole
number of up to 670,000 digits. `data/` keeps for each unit

- the box of the unit and its tree as one string: a letter for every halving, and for every leaf the number of the test that holds in each clause;
- the few constants that belong to the unit (all others are the same for the whole program);
- for the change of units one exponent for each result.

`program/write.py` computes the rest. Its first lines describe the tables.

## Versions and time

Python 3.9 or later, standard library only, whole numbers only: the bytes do not depend on the machine. One file takes .1 to
.8 seconds and at most .2 GB of memory, most of it for reading the tables; all files written in one go take 17 minutes of one processor.
All 186,329 files were written once more by this program and compared with the SHA-256 of the texts that were compiled: 186,329 of 186,329 equal.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -o OUT.olean FILE.lean` (the options stand in the file). A file reads the modules that it imports: library files and the files of
its own unit, in the order `.._base`, `.._c0` .., the unit, `.._scale`, `..Excl_..`.

## Stored heads

The head comment of a file (`/-! .. -/`) names the program that wrote it first, and the short name of its maker. It is part of the compiled file and stays as it is.
The 16 digits behind `sha16` belong to a table of that first program; nothing here depends on them.
