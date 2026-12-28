# Tubes over the band boxes near infinity

67,349 Lean files of the package `C143CF`, 1.73 GB as texts, about 0.55 GB packed. The program writes them again byte for byte out of 46 MB of tables.

## What the files say

Six polynomial equations in six complex unknowns, one of which is the mass `m3`; the mass `m2` is a real parameter (`m1 = 1`), and a complex variable runs along the solutions. The package covers a band where the solutions leave every bounded set and three of them come close to each other while `m3` is small. There everything is scaled by powers of `K = m2^(1/8)`: `m3 = K^12 mu`, and the variable along the solutions is called `S`.

A box of the band is a slab of `K` and an interval of `m3`: `B10_H12_K1193` is the slab with middle `(2*1193 + 1)/2^12` and half width `1/2^12`. Over the slab the solutions are followed by tubes. A tube is one natural number of some 9,000 hexadecimal digits that packs

* its place: slab, disc in the complex variable, two radii, a contraction factor, scales of the unknowns;
* six polynomials in the two parameters which follow a solution (unit 2^-60);
* 36 polynomials: an approximate inverse of the derivative;
* bounds for the six equations and for the 36 entries of a matrix.

There are three kinds, with a system of their own each (`data/systems.txt`): 16, the disc lies in `S` and `mu` is an unknown (80,869 tubes); 17, the disc lies in `mu` and `S` is an unknown (6,249), near the points where two solutions meet; 19, the disc lies in the first unknown (216).

| files | number | what they hold |
|---|---|---|
| `MixF.<box>.L` | 287 | the list `ns` of tubes over a slab |
| `MixF.<box>.P<k>` | 13,764 | the kernel's tests of these tubes: head, six rows (`rowOK`), six columns (`colOK`) |
| `Mix.<box>.L`, `.P<k>`, `.T<k>`, `.F` | 13,109 | the box with its cover: a tree of quarters for each tube, whose leaves name the tube in which a solution goes on or say that `m3` is outside of the interval there (`treeOK`); together `mixQ` for all tubes |
| `Kill.<box>.L`, `.KA<k>`, `.KC<k>`, `.KD<k>`, `.K<k>`, `.KN`, `.F` | 40,189 | what is excluded: a zero of the six equations that comes from one of these tubes meets `KillPred` (`KillP`), directly or by way of further tubes (`nsA` in `L`) |

The texts show 93,104 tubes, 87,334 of them different.

## Data

* `data/pieces.tsv.zst`: the tubes, 128 to a line: number of the first, how many, a stream in hexadecimal digits. For each tube its place, a rough start for the solution over the middle, and how far the published numbers are from those that `pieces` computes, in units of their last binary digit. The numbers were first computed in double precision, and their last digits depend on the way by which a solution was reached; that is what the differences hold, about 430 bytes a tube in place of 4,500.
* `data/texts.tar.zst`: the texts with signs in place of the tubes (`program/fill.py` says how).
* `data/systems.txt`: the three systems of six equations: number of terms, then for each term the exponents of the six unknowns, of `K` and of the variable of the disc, and its coefficient.

`.idx` files say where the blocks of a `.zst` file begin, so that one text is found at once.

    bash make.sh MODULE OUT                                  one file
    bash make_many.sh NAMES OUT [N]                          all files that are named in the file NAMES (one module a line), on N processes
    python3 -I -B program/fill.py --all PREFIX OUT           all files whose module name begins with PREFIX, on one process

`make.sh` and `make_many.sh` compile `pieces` once (a C++17 compiler, nothing else is needed) and write the 23 texts in `samples/` again as a test. `zstd` has to be there.

`pieces` goes from the start to the solution over the middle by Newton's method, from there to 16 x 16 points on two circles around the box; a discrete Fourier transform gives the polynomials. This is double arithmetic in a fixed order, that of the first program (Python with numpy), and no function of a mathematical library is called but square root and fused product. The 42 bounds are then computed in whole numbers, with the rounding rules of the kernel's test (`exact.h`).

## Versions and time

Made with gcc 15.2.0 and Python 3.14, compared also as compiled for any x86-64 processor (without `-march`). Six to sixteen milliseconds a tube; all files together take one processor hour with `make_many.sh`. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What was compared

The folder's own program wrote all 67,349 files, from an empty start; each has the SHA-256 of the list, the 1,388 with a neutral head the one of `data/new_sums.tsv`.

## What does not repeat to the byte

1,388 texts have a neutral head: a few words of a comment were taken out that mean nothing outside, the code and the number of lines are the same. `data/new_sums.tsv` has for each of them its module, the SHA-256 of the text as the program writes it, and the SHA-256 of the text that was compiled first. The other 65,961 texts are those that were compiled, to the byte.

## Notices

`linear6.h` has the order of the operations of OpenBLAS, `floats.h` that of NumPy and of pocketfft. All three are free software under BSD licences; their notices stand at the beginning of the two files.
