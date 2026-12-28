# Closed tubes on curve I, finer parts and their links

This folder writes 14,806 Lean files of the packages `P55QY`, `P55QZ`, `P55XT` and `P55XU`. They are used in input 3, on curve I, below the module `CoreTopFinalV41`. The files continue those of the folder `closed-tubes-near-a-pole`, where the mathematics and the tables are explained; the program is the same. The package `P55XV` and some small packages come as texts (see the end of this page).

## What the files say

A **tube** is a small box in three real parameters together with an enclosure of eight unknowns, polynomials with a radius for the error (packages `P55L` and `P55N`). The files show that no curve of solutions with the signs of the core (D14 = i s D01, D24 D01 = - D14 D02, D34 D01 = - D14 D03) ends over a solution inside such a tube with 0 < |p| < 1 and positive real mass ratios, for either of the two signs that the coordinates leave open; other signs are treated elsewhere (theorems `TubeKill` and `TubeKillZ` of the package `Q12R`). Lean's kernel does all calculations.

| files | what one file holds |
|---|---|
| `P55QY` `P55QZ` | one smaller tube inside of a large one: its numbers, the tree of cuts of its box and the kernel test of every small box |
| `P55XT` `P55XU` | large tubes that are closed by smaller tubes inside, or as a whole by one test: Lean compares the numbers of the two records, checks that each smaller tube lies inside and that their boxes cover the large box. In some of `P55XU` the large tube is checked once more with wider radii first |

## How to call it

```
bash make.sh P55QY.LW9ap.K5599 OUT      # one file, a few seconds
python3 program/tubes.py --all OUT      # all files
python3 program/tubes.py --sums         # writes nothing, prints the SHA-256 of every text
```

The program reads nothing outside this folder (`INPUTS.tsv`: none). It needs Python 3.8 or later and no further packages; with `gmpy2` or `python-flint` it is several times faster. All files together take about four hours of one processor.

## What the program computes

The tables hold for each tube the box, the approximate solution at its centre to six digits, the radii, the tree of cuts, and one certificate, a few integers, for each small box; for the links the names of the records that are joined, the order of the parts and the tree of the cover. The program computes the rest exactly: the solution at the centre to more than sixty digits, the inverse of the Jacobian matrix, six steps of Newton's method for polynomials with integer coefficients, the small boxes, and the Lean text around them. A wrong line in a table cannot make a wrong theorem. Lean would refuse the file.

## Same bytes

All 14,806 files were written with this program, each from its line of the tables, and compared byte by byte with the text that has the published SHA-256 sum: 14,806 are the same. Afterwards one file in twenty, drawn by lot, was written once more out of the finished tables: all the same. Nothing in the texts depends on the machine, the time or the order, and the numbers are integers, so the kind of processor does not matter.

The head of each file names the program that wrote it first and its makers by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false -o K5599.olean K5599.lean`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. We did not compile files out of this folder again; the texts are the published ones.

## The files that come as texts

`texts.list` names 20,460 files: 18,967 of `P55XV` (joins of the same sort that hold only names), one library file `P55QZ.GP4`, and 1,492 of ten small packages that other programs wrote. In 122 of the 169 files of `Q012HE` a clock time and a short name were taken out of the head comment. Lean keeps such a head in the compiled file, so the compiled files of these 122 differ from the published ones in that comment. `TEXTS.tsv.zst` beside the pack gives the SHA-256 sum of every text as it stands there.
