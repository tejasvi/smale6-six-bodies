# Certificates over the discs of one chart

334,099 Lean files of the package `C143Cor2P`, 1.6 GB as texts, 0.93 GB packed. The program writes them again byte for byte out of 91 MB of tables.

## What the files say

The system is the one of the other folders of input 20: six polynomial equations in six complex unknowns that depend on two masses. Here one of the unknowns, `theta`, takes the place of the mass `m2`: `m2` is one of the six functions that are looked for. The package covers a zone of the `theta` plane for `m3` from 76/4096 to 95/4096, in 19 rows of width 1/4096 (`R76` to `R94`; about half of the discs belong to one quarter of a row). In each row the zone is covered by discs with radius a power of 1/2.

| file | number | what it holds |
|---|---|---|
| `R<K>.D<n>` | 65,296 | `cert`: middle and radius of the disc and of the interval of `m3`; six polynomials (degree 8 in the disc variable `w`, 3 in the variable `t3` of the interval) for the six functions; an approximate inverse of the Jacobian, 36 polynomials of degree 2; six radii |
| `..R` | 65,296 | six bounds `r0s` for the residual, tested by the kernel (`checkR0`) |
| `..J` | 65,296 | 36 bounds `mbs` for `1 - Y F'` on the ball of these radii (`checkMb`) |
| `..Dec` | 65,296 | from these: `checkDisc2 cert = true`. By a theorem of the package `C143Cor2` there is then, for every point of the disc and of the interval, exactly one solution within the radii of the polynomials |
| `..Ty` | 65,296 | what is needed of the disc afterwards: a derivative of `m2` by `theta` of order 1, 2 or 3 that keeps away from 0 (`typeOKr`), or `m2` stays outside of the band of the row (`typeE2`) |
| `..Cr`, `..CrS<n>` | 7,618 | for some discs a tree of boxes (`CritTree`): where the derivative of `m2` can be 0, `m2` is not real |
| `CritSplitV1` | 1 | how such a tree is put together from parts |

The two halves of the plane are mirror images: 31,966 of the discs are the complex conjugates of others, with radii of their own.

## Data

* `data/discs.tsv.zst`: a line for every disc: name, the comment line of its file, four degrees for the kernel's products, the six radii, the type. For a disc of the upper half then: a line for the program `disc` (degrees, place, radius, and twelve numbers of seven digits, a start for the solution in the middle), places where one more number has to be added, place and length of its differences. For a mirror image: the name of the other disc.
* `data/differences.bin.zst`: for each of the 33,330 discs of the upper half, how far the published 864 numbers are from those that `disc` computes, in units of their last binary digit (Rice code, the head of `differences` in `program/fill.py` says how). The first program had computed in double precision; the polynomials come from a fit to 805 points, the second derivatives of the inverse from divided differences with step 1/1000, so the last three to twelve decimal digits of the published numbers are rounding noise of that program. These digits are the 87 MB.
* `data/others.tar.zst`: the 7,619 texts `..Cr`, `..CrS<n>` and `CritSplitV1` as they are.

`.idx` files say where the blocks of a `.zst` file begin, so that one text is found at once.

    bash make.sh MODULE OUT                                  one file
    bash make_many.sh NAMES OUT [N]                          all files that are named in the file NAMES (one module a line), on N processes; the files of a disc are written together
    python3 -I -B program/fill.py --all PREFIX OUT           all files whose module name begins with PREFIX, on one process

`make.sh` and `make_many.sh` compile `disc` once (gcc, nothing else is needed) and write the 13 texts in `samples/` again as a test. `zstd` has to be there. The bounds in the files `..R` and `..J` are not stored: `fill.py` computes them from the certificate in whole numbers, with the rounding rules of the kernel's test.

## Versions and time

Made with gcc 15.2.0 and Python 3.14. `disc` computes in the 80-bit numbers of the x86 processors (`long double`), one operation after the other, so any processor of that kind gives the same digits; on another kind the test at the first call says that the bytes are not reached. A third of a second for a file, some five processor hours for all with `make_many.sh`. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What was compared

The folder's own program wrote all 334,099 files; each has the SHA-256 of the list, the 65,296 with a neutral head the one of `data/new_sums.tsv`.

## What does not repeat to the byte

The 65,296 files `R<K>.D<n>` have a neutral head: one word of a comment was taken out that means nothing outside, the code and the number of lines are the same. `data/new_sums.tsv` has for each of them its module, the SHA-256 of the text as the program writes it, and the SHA-256 of the text that was compiled first. The other 268,803 texts are those that were compiled, to the byte.
