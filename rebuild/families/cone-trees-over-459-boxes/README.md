# Trees of cones over 459 boxes

51,143 Lean files, all modules `H2E3O_...`. They are used in input 35, below the module `H2bP2FinalV1`: the 59 modules `HpL1W2E3H_<cell>_<nn>` above them take the theorem `noE3` of each box.

## What the files say

A box `[a, b] x [c, d]` for two of the bodies, `(x2, x3)`, is given. `H2E3O_<box>` proves `noE3`: for no point of this box is there a solution of the kind E3 (both numbers `W2` and `W3` run to infinity while their quotient tends to a number other than 0 and 1; the exact meaning stands in the definitions).

The box lies in the band `x2` in `[a, b]`, `x3 - x2` in `[c - b, d - a]`. A tree cuts this band into small parallelograms, and on each of them a fixed test answers yes: `checkCover` of `HpureHRParDefs_v1`, a calculation with Taylor models in whole numbers with the unit 2^-80. Lean's kernel does it (`by decide +kernel`). The tree of a box has between 201 and 885 leaves in the boxes that were counted. At most six leaves go into one file `H2E3O_<box>_s<nnn>`; the file `H2E3O_<box>` puts the pieces together.

Nothing in the numbers has to be believed: with a wrong number the kernel refuses the test.

## How the texts are made

`bash make.sh MODULE OUT` writes the text of `MODULE` to `OUT`, and with it all other files of the same box. `data/boxes.tsv` holds the 459 boxes as fractions; there is no other input. `program/cone_trees.py` finds the tree: floating point numbers guess the roots and inverses, and every guess is checked in whole numbers exactly as Lean will check it. `program/write_texts.py` writes the files.

Python 3 with numpy 2.5.3 (`python3` on the path has to be one that has numpy; tried with 3.13.5 and 3.14.4) and a C compiler (`cc`, or the one named in `CC`), one thread (`make.sh` sets it). One box takes 20 to 90 seconds.

The last digits also hang on the C library: `abs` and the square root of a complex number are computed with a fused step in glibc 2.43, with which the texts were made, and without it in 2.41 and older. `program/same_digits.c` gives the digits of 2.43 under every version; `make.sh` compiles it and lays it in front of Python. Without a compiler `make.sh` says that the sums may be others: under glibc 2.41 only the joining files stay the same.

The texts have the published sums on processors with AVX-512 (Intel and AMD were tried). On a processor without it OpenBLAS computes the inverses with other last digits, and other certificates come out: of 389 texts written there, 4 were the same.

With this program all 459 boxes were written again on machines with AVX-512, and each of the 51,143 texts has the published sum: once under Python 3.14.4 with glibc 2.43, and once more by another hand in a bare Debian 13 (Python 3.13.5, numpy 2.5.3, glibc 2.41, gcc 14.2). The boxes do not depend on each other, so any number of them may run side by side; all of them took five and a half hours of processor time.

## Compiling

With the library and, for `H2E3O_<box>`, the files of the box on `LEAN_PATH`: `lean --threads=1 -DElab.async=false -o X.olean X.lean`. A file with six leaves needs about 3.4 GB of memory.

The comment at the head of each `H2E3O_<box>` is stored in the compiled file and is therefore left as it is; it names the program that wrote the text.
