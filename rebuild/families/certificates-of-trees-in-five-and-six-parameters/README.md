# Certificates of trees of boxes in five and six parameters, input 1

A program, grade A: it writes the texts byte for byte, with a neutral head. 1,831,427 files, 7.7 GB of text, out of 125 MB of tables: `H5P.._<box>_m<n>` (1,567,777) and `PWAL_..`, `PWBpL_..`, `PWBmL_..` (263,650).

    bash make.sh H5Pw1bB1g_1350a22b_m000 OUT      one file
    bash make.sh H5Pw1bB1g_1350a22b OUT           all files of one box; H5Pw1bB1g: all files of one part
    bash make.sh all OUT 64                       all files, with 64 processes
    bash make_many.sh NAMES OUT 64                the files that the file NAMES names (one name a line), with 64 processes
    bash make.sh sums OUT 64                      no texts, only OUT/sums.tsv with the SHA-256 of each

It needs python3 (3.8 or later) with its standard library and nothing else, and reads nothing outside of this folder. It works with whole numbers only, so every machine gives the same bytes. Every text is compared with its published SHA-256 (`data/sums.tsv.xz`); the end code is 3 when one differs.

## What a file says

A file has a box `R`, given by ten or twelve whole numbers in units of 2^-40: intervals for five or six real parameters. `T0` is a tree of cuts of this box, and for each box that is left at its ends `TR` has a small tree of cases. Lean's kernel computes, box after box, that `treeCheck` accepts the small tree (`okRange s c = true`, `okAt k = true` or `ok j = true`): at a cut it halves one of the intervals; at a test, a computation with Taylor polynomials in whole numbers has to show that the equations have no solution on the box; an end is allowed where nothing is open any more, or where the box lies in one of a few regions that other theorems treat.

The modules that join these files (`H5P..G<n>`, `H5P..T..`, texts in another folder) draw the conclusion `KillOKPol At Fib Reg R`: no point of the equations (`NSDFormPoint`) outside the regions `Reg` has its chart coordinates (`At`) and its fibre value (`Fib`) in the box; for `H5PupA` and `PW..` the statements of the same kind are `KillU0P`, `KillOKPWA` and `KillOKPWB`. The five parameters are s, t, psi and the real and imaginary part of the fibre value Y; always mu2 s^6 = 1.

| files | number | chart |
|---|---|---|
| `H5Pw0bB1..`, `H5Pw1bB1..`, `H5PwqbB1..` | 1,262,622 | 1 + mu2 u = t^3 e^(i psi) / 2 with s from 1/2 to 1; Y = 1/P, P, Q/P |
| `H5Pw0B1`, `H5Pw1B1`, `H5PqB..`, `H5PqaB3`, `H5PaB..` | 180,725 | mu2 u = t^3 e^(i psi) / 2 with s from 1/2 to 1; Y = 1/P, P, Q/P, a second scaling of Q/P, 1/(t P) |
| `H5Pw0F1`, `H5Pw1F1`, `H5PqF1`, `H5PqaF3`, `H5PaF..` | 95,638 | the same with s from 0 to 1/2, the masses far apart |
| `H5PupA0`, `H5PupA1`, `H5PupA2` | 28,792 | six parameters, the fibre value in a disc |
| `PWAL`, `PWBpL`, `PWBmL` | 263,650 | six parameters, three charts near a double point, where 4/5 < abs(Q/P) |

77,302 of the files (in `H5PqB1..`, `H5PqF1`, `H5PupA2`, `H5Pw1bB1g..`) have the later form: each test comes with a long mask that says how the computation is to be done, and the boxes at the ends of `T0` are given once more as one number `BN`, which the kernel compares.

## How the program works

* `data/trees.tsv.xz`: one line a file: name, number of its form, how many tests at most are left at an end of `T0`, how many boxes one step of the kernel takes (0 = one, or fixed in the form), the box, and the whole tree as one string of digits. The digits (base 16) in the order in which the tree is walked through: 0 to 4, a, and b cut an interval, first the lower half, then the upper; 5, n and n digits: a test with this mask; 9, k, l and k + 16 l digits: a test with a long mask; 6 nothing open; 7, n and n digits: a region.
* `program/trees.py`: cuts the tree into `T0` and `TR` (the largest parts with at most so many tests), packs them, computes the table of boxes and fills them into the form;
* `data/forms.json`: the 27 forms, the lines that are the same in many files;
* `data/index.tsv`: the tables are cut into blocks of 4,000 files, each a stream of its own; here stands where a block begins;
* `program/write_files.py`: the command above, `program/write_names.py`: the one for a list of names; `data/sums.tsv.xz`: module and SHA-256 of its text.

The search that found the trees is not part of this folder. Nothing hangs on it: the kernel runs every test again.

## Neutral head

The first lines of each text, a plain comment, were written anew for this release, as many lines as there were before (three, in 14,083 files four). From the next line on the texts are the ones that were compiled. Tested for all 1,831,427: the text that was compiled was read, its SHA-256 held against the published list, and everything below its head compared with what the program writes; every one is the same. The compiled files do not hold the comment.

## What was compared

`bash make.sh all` of this folder wrote all files, and the SHA-256 sums of the files on the disk are the ones of `data/sums.tsv.xz`; Python 3.13.5 and 3.14.4. A changed digit in a tree is seen (end code 3). `bash make_many.sh` with the names of all files wrote the same files.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Lean 4.35.0, options `--threads=1 -DElab.async=false`.
