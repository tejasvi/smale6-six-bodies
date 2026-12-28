# Faces of the double edge

These are texts, not a program: 5,378 Lean files of the packages `K3E` and `K523E`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They are used in input 3.

They are small: the compiled files of both packages together take 0.1 GB packed.

## What the files say

One part of input 3 is called the double edge in the library. It is covered by tubes. A tube has two sides, `A` and `B`, given by a box in three real unknowns, and on a side one has to show that the two end equations have no zero.

`K3E.E12.<tube><side>` does this for 172 sides, at once for all masses with 19 m0 <= m4, whatever the size of the outer masses m0 + m4 (theorem `leaf`: `RLF1.LeafCloseDXrG Tm` for every `Tm`):

* `..D` holds the data of the side: its class, its box, and the six unknowns of the chart, read off from the digits of the tube (`TS`, `Sd`), together with the facts that all later files use (theorem `good`).
* `..P0`, `..P1`, .. hold the tests. The box is halved again and again; each piece that is left gets one theorem, and the kernel evaluates its test (`by decide +kernel`). There are several kinds of tests: a phase, sizes of the outer masses, or both end equations at once with a certificate of integers.
* The file without an ending puts the pieces together (`whole`) and gives the statement `leaf`.

One side has no file `..D` of its own: its data and tests stand in the closing file.

`K523E.<tube 1>_<tube 2>` has the same three kinds of files (`_D`, `_q<number>`, and one without an ending) for 27 sides where the cube root of 1 that belongs to the shape is 1 itself. These cover light outer masses only: 19 m0 <= m4 and m0 + m4 <= T1 (m1 + m2 + m3 + m5), with T1 = 1 on 16 sides and 3 on 11 (theorem `low`: `LS4SG.LeafLow`).

## Where the numbers come from

They were searched, not derived. A program in floating point halves the box of a side until each piece passes one of the tests, computes the certificate where one is needed, rounds it to integers and makes the exact test in the same integer arithmetic as Lean. A new search may give other pieces and other numbers and prove the same statements, so the texts themselves are given here.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
