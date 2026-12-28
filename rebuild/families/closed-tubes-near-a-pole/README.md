# Closed tubes near a pole

This folder writes 101,518 Lean files of the package family `P55`, with 353,946 tubes and 354,350 links. They are used in input 3, on curve I and in the cells at the pole, below the module `CoreTopFinalV41`.

## What the files say

Near the end of a curve of solutions two bodies come together. In coordinates that stay finite there, the equations have eight unknowns and three real parameters. A **tube** is a small box in the three parameters together with an enclosure of the eight unknowns, polynomials of degree 6 with a radius for the error. The tubes themselves are records in the packages `P55E`, `P55L` and `P55N`.

The files of this folder show that no curve of solutions with the signs of the core (D14 = i s D01, D24 D01 = - D14 D02, D34 D01 = - D14 D03) ends over a solution inside such a tube with 0 < |p| < 1 and positive real mass ratios, for either of the two signs that the coordinates leave open; other signs are treated elsewhere. This is the content of the theorems `TubeKill` and `TubeKillZ` of the package `Q12R`. The box is cut into smaller boxes, and on each of them the tests show that the numbers of such an end, above all its masses, do not fit together. Lean's kernel does all calculations.

| files | what one file holds |
|---|---|
| `P55W` `P55WU` `P55WX` `P55WY` `P55WZ` `P55WO` `P55WV` `P55WW` `P55G` `P55F` | up to four tubes, each with its numbers, its tree of cuts and the test of every small box |
| `P55H` `P55I` `P55P` | one large tube that is closed by smaller tubes inside: their numbers and tests, and that their boxes cover the large one |
| `P55QT2` `P55Qm` | one such smaller tube by itself |
| `P55QP` | tubes on which one mass has a pole, goes through zero or a wall of the region is reached, with tests made for that: `R<n>` the numbers, `R<n>L<j>` the tests of some small boxes, `R<n>Z` the whole tree |
| `P55X` | the links: the numbers tested here are the numbers of the tube record, therefore `TubeKill` or `TubeKillZ` holds for the tube |

## How to call it

```
bash make.sh P55WO.S723.K0 OUT          # one file, some seconds
python3 program/tubes.py --all OUT      # all files
python3 program/tubes.py --sums         # writes nothing, prints the SHA-256 of every text
python3 program/tubes.py --all OUT 3 64 # the share 3 of 64, to run many side by side
```

The program reads nothing outside this folder (`INPUTS.tsv`: none). It needs Python 3.8 or later and no further packages. If `gmpy2` or `python-flint` is installed, its long integers are used. One record takes 0.7 seconds without and 0.12 seconds with them; all files together take about twelve hours of one processor.

## What the program computes

`data/frames.json.xz` holds the lines that all files of one sort have in common. The other tables hold only what was found by a search: for each tube the box, the approximate solution at its centre to six digits, sixteen radii, the tree of cuts, and one certificate, a few integers, for each small box. From these the program computes the rest exactly: the solution at the centre to more than sixty digits, the inverse of the Jacobian matrix, six steps of Newton's method for polynomials with integer coefficients, the small boxes and their names, and the Lean text around them. `program/records.py` holds the equations and the arithmetic, `program/tubes.py` the texts with the tests, `program/links.py` the links.

A wrong line in a table cannot make a wrong theorem. Lean would refuse the file.

## Where the data come from

The boxes and the solutions were found by following each curve of solutions, the trees and the certificates by a search. The search programs are not in this folder; the proof does not need them. The tables were read out of the finished texts, and every text was written again from its line and compared.

## Same bytes

All 101,518 files were written with this program, each from its line of the tables, and compared byte by byte with the text that has the published SHA-256 sum: 101,518 are the same. Afterwards more than a third of them, from every package, and one file in twenty drawn by lot were written once more out of the finished tables: all the same. Nothing in the texts depends on the machine, the time or the order, and the numbers are integers, so the kind of processor does not matter.

The head of each file names the program that wrote it first and its makers by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean -DElab.async=false -o K0.olean K0.lean`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. Lean needs about four seconds for a tube, and about fifteen seconds for a large tube with four smaller ones inside. We did not compile files out of this folder again; the texts are the published ones.
