# Leaves of an end chart from their boxes

221,514 Lean files (`S0L1WN.P1..`, input 33): 4.3 GB of text out of 6 MB of data. The other 27,742 files of the package `S0L1WN` (neighbouring leaves held against each other, their rows, the joins) go out as texts.

**What the files say.** An end chart of the masses has three parameters `g`, `p`, `s` and ten equations for ten complex unknowns; they stand in the library as `S0L1WN.WNRows.rowsWN` and are written down once more in `program/leaf_texts.py`. A leaf is a box for `g` and `p` times a disc for `s`. Its file holds the solution as ten polynomials of degree 6 over the box (`zN`, whole multiples of 2^-32), the inverse of the Jacobian as 100 polynomials of degree 1 (`yN`, whole multiples of 2^-14), and ten pairs of radii. The kernel computes that the test `checkLeaf` is true. From this follows (`S0L1WN.TS.ex_of_leaf` and `S0L1WN.TS.subsingleton_of_leaf`, in the library): at every point of the box and of the disc the equations have a solution within the inner radii of the ten polynomials, and no second one within the outer radii.

## How it is called

    bash make.sh S0L1WN.P1.Q8A032c76 OUT

writes `OUT/S0L1WN/P1/Q8A032c76.lean`. It needs `python3` (3.9 or later) with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes about a second, most of it for the compiler. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:S0L1WN.P1.Q8A`; a leaf then takes 0.02 seconds.

**What is computed.** All large numbers of a leaf are functions of its box. The polynomials were made as least squares fits to the solution at 7 x 7 x 81 points of the box (Chebyshev nodes in `g` and `p`, circles in `s`). The program finds the same polynomials in another way: it computes the Taylor series of the solution (degree 8) and of the inverse (degree 4, for 647 large boxes 6 or 8) and adds to every coefficient the share that the higher terms have in the fit; these shares are rational numbers. Rounded, all 550 million numbers agree with the listed texts; some 4,900 of them lie so near to the middle between two whole numbers that the tables say which one stands in the text.

* `program/leaf_texts.py`: the equations, the fit, the tables and the text.
* `program/solution.c`: the two Taylor series, in plain double precision.
* `data/leaves/<table>.xz`: a line for every column: the names, the boxes, the radii, a rough solution where a new row of boxes begins, and the first 16 digits of the SHA-256 of every text; 27 bytes a leaf.
* `data/index.xz`: the table of every name; `data/frame.txt`: the text without its numbers.

## The same bytes on every machine

The program is right to some 10^-14 and uses its numbers rounded to 2^-32, so processor, compiler and order of the operations do not matter. Every text is held against its sum before it is written; if one differed, the program would say so and stop with code 3.

**Tested.** Every one of the 221,514 texts was made with this program twice and has the listed SHA-256: on an Intel processor (Sapphire Rapids, Python 3.13.5), compiled as in `make.sh`, that is without any instruction newer than SSE2; and on an AMD processor (Zen 4, Python 3.14.4), compiled with `-Ofast` for AVX-512, which changes the order of the operations.

## Compiling

Lean 4.35.0. A file reads nothing but its imported module. The head of a text names its first maker and the program that found the leaf; these names mean nothing beyond that.
