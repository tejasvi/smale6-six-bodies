# Seams of a fold between boxes

16,175 Lean files, 4.30 GB as texts: 13,250 of the package `C143MCH1W3` (the modules `C143MCH1W3.SM.*` but for 59 files `SM.DS<n>CC<n>..` that use another test) and 2,925 of the package `C143MCHS1` (modules `C143MCHS1.SM.*`; `names/` has the list, 67 shorter ones stand in another folder). The program writes them again byte for byte out of 43 MB of tables.

## What the files say

The system is the one of the other folders of input 20: six polynomial equations in six complex unknowns that depend on two masses `m2`, `m3` (`m1 = 1`). At a fold two solutions run together. They are written as `x + s v` and `x - s v` with `s^2 = w`; then `x`, `w` and `v` (one of the six numbers `v` is set to 1) form a simple solution of twelve equations, the even and the odd part in `s`, also at the fold itself, where `w = 0`. Such pairs are followed over boxes in the two masses by the files `C143MCH1W3.PC.*` and `C143MCHS1.PC.*`, which are not in this folder.

A seam is a pair of masses that belongs to two boxes. The files show there that the tubes over the two boxes hold the same solutions:

* `vwit_<name>` (`VWitOK`): every nondegenerate solution in the tube over the one box lies in one of two narrow enclosures;
* `vcheck_<name>` (`VCheckOK`): the solutions in two stored enclosures lie in the tube over the other box.

Both theorems have the hypothesis `DetJKill`: a nondegenerate zero at which the determinant of the derivatives is not zero is excluded (`KillPred`). The library proves it: `C143ONR.DetJAsmV2`, theorem `detJKill_V2`.

For this a file holds seven certificates a seam, in whole numbers with unit 2^-60, and the kernel tests them:

| name | what it is |
|---|---|
| `cp<k>` | the pair `x`, `w`, `v` at the seam, twelve radii, the inverse of the 12 x 12 derivatives |
| `sc<k>`, `rho<k>` | the root `s` of `w` and a radius for it |
| `Kp<k>`, `Km<k>` | the two solutions in chart 3, six radii, the inverse of the 6 x 6 derivatives |
| `Kpt<k>`, `Kmt<k>` | the same with narrow radii, nearly always in chart 0 (70 seams have none) |

There are 199,213 seams. For 197,446 of them all certificates come out of the program; for the other 1,767 one to three of the four enclosures stand in the table of the texts as they are.

## Data

* `data/seams.tsv.zst`: a line for every file, its seams divided by semicolons: the two masses, the place of the 1 in `v`, a rough start of the pair (five digits), its twelve radii, and the sizes that set the radii of the enclosures (the head of `program/seams.c` has the order).
* `data/texts.tar.zst`: the texts with signs in place of the certificates (`program/fill.py` says how).

`.idx` files say where the blocks of a `.zst` file begin, so that one text is found at once.

    bash make.sh MODULE OUT                                  one file
    bash make_many.sh NAMES OUT [N]                          all files that are named in the file NAMES (one module a line), on N processes
    python3 -I -B program/fill.py --all PREFIX OUT           all files whose module name begins with PREFIX, on one process

`make.sh` and `make_many.sh` compile `seams` once (gcc, FLINT 3, GMP) and write the 17 texts in `samples/` again as a test. `zstd` has to be there.

`seams` finds the pair by Newton's method from the rough start, then the two solutions, and rounds everything to the nearest whole number; radii are rounded up. It computes with 384 bits, so the digits do not depend on the start, on the processor or on the order of the operations.

## Versions and time

Made with gcc 15.2.0, FLINT 3.4.0, GMP 6.3.0 and Python 3.14. Four milliseconds a seam; all files together take twelve processor minutes with `make_many.sh`. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What was compared

The folder's own program wrote all 16,175 files, from an empty start; each has the SHA-256 of the list. They are the texts that were compiled, to the byte.
