# Boxes with one zero at test masses

These are 221 texts, not a program. `texts.list` holds their names, `MAP.tsv` the pattern. Each text has its SHA-256 in the list of the Lean sources; all of them were found and compared. Packed together they take 48 MB (110 MB plain).

## What such a file says

The equations are ten polynomial equations in ten complex unknowns with three real parameters. Along three curves of parameters (`K0252`, `K0259`, `K0261`) two zeros of the system come together; beside such a curve the parameters are written in other coordinates, one chart `p` and one chart `m` for every curve.

One file holds a very small box, half width 2^-20 in every coordinate, round one test value of the parameters, and one of the two zeros, `A` or `B`. The theorem `ok0` says that the test `chk` on the numbers of the file answers yes; the kernel computes it. It is the same test as in the 12,575 files `t<number>` of the same package, which the folder `boxes-with-one-zero-beside-a-double-curve` writes.

* `q<number>A`, `q<number>B`: test values in the inner part of the charts `p`. The files `EPBY.<curve>.S<number>` take narrow balls round the two zeros from them.
* `c<number>A`, `c<number>B`, `d<number>A`: test values in the charts `m`. The files `EPBF.<curve>c.RT<number>` use them.

## Why texts

The centres of these boxes were computed with 240 bits and the start values were not kept. A new run gives the same centre digit for digit, but other last digits in the approximate inverse of the derivative, so another text.

## What Lean reads while it compiles such a file

Only the imported modules.
