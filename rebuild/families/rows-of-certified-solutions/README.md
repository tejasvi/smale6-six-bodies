# Rows of certified solutions with their second test (eleven packages)

A program with its tables. It writes 28,043 Lean files, 12 GB, byte for byte; the tables take 148 MB. All files are used in input 3, below `HREST.ClosedAllV1`, only `SMLRO` in input 34.

## What the files say

Each file holds certified solutions, each with its theorem. The cell of a certified solution is a box of two parameters; the solution itself is given by twelve polynomials of degree two in them, with a radius for each of the six complex unknowns.
The theorem says for all masses: no end of a curve of solutions has its limit point over this certified solution at parameters in its cell, under the conditions of the table, because a contradiction follows from the facts that the proof has shown for such an end (`RestBoxKillAll`,
`Red9At`). Three special kinds of ends are left out; other files treat them. Everywhere the ratio r_K = m4/m0 is real and positive, and s, its square root, lies in the interval of the file; a point has a label, among its parts the number zeta'.
All theorems of the table but those of `SMLRO` and `E1CRP` speak only of points of the sign class "Mono": a premise asks for eps = eps3 = 1 and for the law of this class (`hMonoR`; in `CPZS` it stands inside `RowZ1`); in `EATFQ` the theorems for one pair of labels ask for the law alone (`hLawR`).

| files | number | certified solutions | conditions |
|---|---|---|---|
| `LK1EN.<name>` | 8,643 | 43,226, one to six a file | `killNe`: labels other than zeta' = 1; `killNeW`: the same for a smaller interval of s; `killDead` (2,689 of them): all labels, because no piece of the cell can hold a real mass ratio |
| `Z1KN.<name>` | 4,949 | one a file | `killK1`, `killK1W`: all labels; `killK1Z`, `killK1ZW`: zeta' = 1 |
| `HK3W.<name>` | 4,125 | one a file | `killCap`: parameters turned (sum and difference), labels other than zeta' = 1, m0 + m4 at most 10,000 times the sum of the other masses (`CapPt`); no piece of the cell can hold a real mass ratio |
| `EATFQ.<name>` | 3,155 | one a file | `killAll`, `killAllM` for each of eight pairs of labels, put together from a part with small m0 (`kill`) and a capped part (`killC`); from them `killNe`, `killNeW`: labels other than zeta' = 1 |
| `MONOE1.<name>` | 2,380 | 8,583, one to 23 a file | `killCap`: parameters turned, all labels, the same bound on m0 + m4; `killZ1` (304 of them): zeta' = 1 |
| `MONOE1X.<name>` | 1,663 | 10,717, one to 16 a file | `killCap`: the same for the labels other than zeta' = 1 |
| `CPZS.<name>` | 1,652 | 9,581, up to 16 a file | `killZ1`: zeta' = 1; from these `side`: a whole side with this label, for ends in the class `MonoG`, and `far`: the same for r_K >= 19 |
| `E1CRP.<name>` | 1,093 | 825 | only the first part: the enclosures (`hok1`, 825 files) and which leaves can hold a real mass ratio (`hdead`, 268 files); other files draw the conclusion |
| `Z1K5N.<name>` | 241 | 958, mostly four a file | `killK5`: parameters turned, labels other than zeta' = 1, by a comparison of sizes for each case of signs |
| `LK1EW.<name>` | 109 | 1,968, up to 20 a file | `killWin`, `killWinW`: labels other than zeta' = 1 and m0 + m4 at most a hundredth of the sum of the other masses |
| `SMLRO.<name>` | 33 | 393, twelve a file | `killOut` (input 34): the special kind of ends that all the others leave out (`Rc0cR1.MonoACond`), with m4 <= m0 (`MonoBoxKillAll`: only the other two kinds are left out here) |

How it is proved, file by file:

1. `dP` is the certified solution, `t1` a tree that cuts its box into leaves. `outsL` holds, for every leaf, enclosures of 16 values of a calculation of 70 steps; the kernel tests them (`s1_i`).
2. `keep` names the leaves on which the ratio m5/m1 can be real; the others are ruled out (`hdead`).
3. On every leaf that stays the final inequality is tested, in each package in its own way. In `LK1EN` and `Z1KN`: `L<j>` encloses three quantities A, B, K of the inequality, made of these values (`lo<j>`); in `LK1EN` it is then tested for eight
   cases of signs, each over the whole interval of s, with the cells of a table in s (`c<j>_abc`, module `LK1EF.Tab`); in `Z1KN` it is a comparison of sizes: `K<j>` holds the numbers of the test (`ko<j>`), among them rational bounds on cells of s.

## What the program does

`data/part_*.txt.xz` keep each text in a short form (`program/rows.py`): the certified solution, the trees and the words of the theorems as they are, and a sign in the place of what follows from them:

* `outsL` by `program/taylor.c`: Taylor forms, that is polynomials of degree two in the two parameters with an error, in whole numbers in units of 2^-80, rounded in every step exactly as the checking program in Lean does it; the steps stand in `program/steps.json`;
* `L<j>` and the help value g of `lo<j>`: quotients of such forms, with whole numbers and exact rounding;
* the eight cases of `LK1EN`: only the names of the cells of the table are kept;
* `K<j>` of `Z1KN`: quotients again, and roots of rational numbers rounded up to 41 binary places.

The numbers of the second tests of the other packages stand in the tables as they are. There is no floating-point number in the program, so the texts are the same on every machine. The searches that found the certified solutions, the trees and the
cells are not in the folder. Nothing depends on them: Lean checks every enclosure and every case.

## Use

    bash make.sh LK1EN.RPLGK00072 OUT
    bash make.sh check OUT 64

`python3` (tried with 3.9 and 3.13, its syntax is that of 3.8; nothing beside its own library), `gcc` and the GMP library with its header (package libgmp-dev). The C program is compiled at the first call. One file takes half a second; all
28,043 took 58 seconds with 62 processes. The program reads nothing outside this folder.

Result of `check`: texts right 28043, other sum 0.

## Heads

`data/new_sums.tsv` names 34 files whose comments were cleaned after the proof was compiled (the number of lines is the same, the code is untouched): module, SHA-256 of the text as it is written here, SHA-256 of the text as it was compiled.
All others have the sum of the compiled text. The comments at the head of the files name the programs that printed them, and the lists they read; these short names have no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program.
