# Five polynomial identities with one leading monomial

1,245 Lean files `B1NL.V449T?..` (3.8 GB of text), written by a program of three small files out of 20 KB of tables. Nothing of the texts is stored: the certificates are computed.

## What the files say

They exclude zeros of the equations near one corner when the constant of the equations is large; the files use its inverse, a small positive number `c`. Seventeen polynomials in sixteen variables, `data/rows.json`, vanish at such a zero. The corner is approached along directions, for the logarithms of the sixteen variables, that depend on a real number `a`. Five certificates cover the intervals

| certificate | a from .. to | terms of the cofactors | files | seconds | memory |
|---|---|---|---|---|---|
| `V449TF` | 54/47 .. 16/13 | 3,019,718 | 220 | 60 | 1.1 GB |
| `V449TD` | 16/13 .. 4/3 | 2,429,108 | 178 | 48 | .8 GB |
| `V449TB` | 4/3 .. 10/7 | 2,117,696 | 158 | 43 | .8 GB |
| `V449TA` | 10/7 .. 14/9 | 3,004,110 | 226 | 69 | 1.2 GB |
| `V449TC` | 14/9 .. 5/3 | 6,044,397 | 463 | 172 | 2.8 GB |

Each of them is an identity: the sum over fourteen of these polynomials of cofactor times polynomial is a whole number times `r12^-4`, plus terms of higher weight for every `a` of the interval. At a zero the sum is 0. But for small `c`, with the logarithms near the cone between the two directions that belong to the ends of the interval, the terms of higher weight are together smaller than the first one; so there is no such zero. The files `B1NL.V449T?.Corner`, which stand in another folder as texts, draw this conclusion from the last theorem here, `certOK`, which says that all tests of the certificate hold.

For a certificate the files are: `Dat000 ..`, the cofactors as lists of at most 512 terms, a term being the number of the monomial and the coefficient (two numbers, its positive and its negative part); `Rows`, which puts the lists together; `Win000 ..`, where Lean's kernel computes that all products that are not heavier than the leading term cancel, window by window; `Tok000 ..`, that every term of a list has the two weights the list is said to have, a third degree not below a bound, and a number between the first and the last of the list; `Small`, the small tests; `Top`, all tests together.

## How the program works

1. `program/elimination.py` computes the certificate in chart variables. Each variable is a unit there, so six of them can be eliminated one after the other, dropping terms that are too heavy at both ends of the interval; four rows in one variable and four small ones remain, whose parts of weight 0 have the greatest common divisor `lam^2 - lam + 1`; a Bezout sum, a division with remainder and a system of linear equations over the rational numbers give the cofactors.
2. `program/certificate.py` turns them into cofactors of the equations of the Lean files (`data/chain.json` holds how the two systems belong together), over one common denominator.
3. `program/make_files.py` sorts them into lists, finds the windows and writes the texts.

All arithmetic is exact, there is no search and no floating point, and every choice is fixed. So the result is the same on every machine.

## Use

    bash make.sh B1NL.V449TB.Dat000 OUT      writes OUT/B1NL/V449TB/Dat000.lean
    bash make.sh all OUT 5                   writes all files, five certificates at the same time

One file costs the whole certificate it belongs to; who wants many takes `all`. `python3 program/make_files.py check SUMS OUT 5` writes all files, reads them back and holds the SHA-256 of each against a list (`module sum`).

## Needs

Python 3 with the package python-flint, no other library. Tried with Python 3.14.4 and with Python 3.13.5 on Debian 13, both with python-flint 0.9.0. All five certificates together: 6.5 minutes of one processor, a third of it for the texts themselves; the table above has the seconds and the memory of each.

## What was compared

All 1,245 texts were written by this folder to files, read back, and their SHA-256 compared with the list of the sources: every one is equal.

## What does not repeat to the byte

Nothing.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The program reads only this folder (`INPUTS.tsv`: none). Lean 4.35.0 with the Mathlib of this release; option of the command line `-DElab.async=false`.
