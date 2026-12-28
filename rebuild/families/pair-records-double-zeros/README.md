# Certificates for two zeros that meet (166,539 files, `NPMP1.SP.*`)

**What such a file says.** In a strip of the parameter space two zeros of a class system come together, so that no certificate for a
single zero can hold there. A file treats both at once: the unknowns are `A_j`, `B_j` with `z_j = A_j + B_j x`, where `x` runs through
the two roots of `x^2 + F1 x + F0`. Over one small box in the parameters `(w^6, q^3, t)` it proves (`theorem rec`, a
`NPMP1.PR3.RecPair3`) that there is exactly one such pair in a tube, that a sign excludes both zeros, that their `x` and `y` do not
vanish, and it gives a rectangle for every coordinate of both. All checks are `decide +kernel` on whole numbers.

**How the text is made.** `bash make.sh MODULE OUT` writes `OUT/<path>.lean`. A text has about 0.2 MB, nearly all of it numbers: the root at
the centre of the box, the inverse of the Jacobian matrix and its three derivatives, the Taylor polynomials of degree 3 of the twelve
unknowns and of half the difference of the two zeros, radii, rectangles. They all follow from the box and the root.
`program/fixed_point.py` computes them with whole numbers only (fixed point, 160 bits after the point); `data/cells/<cell>.xz` keeps the
root, the radii, the bounds, and for every other number how many units of its last place the number in the text lies away from the
computed one; `program/pair_record.py` puts both together and writes the text (`program/body.txt` is the frame).

**What repeats.** Every text comes out byte for byte on every machine: nothing is searched, no numerical library is used, and the few
steps with floating point numbers are single additions, products and quotients as the standard prescribes them. All 166,539 texts
were written from these tables and have the SHA-256 sums of the list.

**Where the numbers come from.** They were found once by a search (Newton steps and an approximate inverse in double precision, then
radii, a bound for the disc round half the difference, and signs, all tested with whole numbers). The search is not part of this folder: Lean tests
every number anew, so it does not matter how it was found. `program/encode_table.py` is the way from one record of the search to a line of a table.

**Data.** `data/rows7.json`: the seven polynomial rows of the class system as trees (constants at scale 2^80; the same as in
`GBC146C1.NPAK.Rows3FP`). `data/cells/`: 685 tables, 631 MB together (3.8 KB a file), one for each parent cell, the third part of the module name.
A table is an `.xz` file: one line of JSON (the box of the parent cell; for every record `[a, b, i, j, p, zero 1, zero 2]`; `odd`: the few numbers
that are no multiple of a last place, kept as they are), then one line of hexadecimal digits, two for a byte: 1,782 bytes with the width of each column in bytes, then the columns, lowest bytes
of all columns first, one byte a record; whole numbers x >= 0 stand as 2x, x < 0 as -2x - 1. The order of the columns is the function `layout`.

**Time and versions.** The program reads nothing outside this folder. 0.1 to 0.5 s for one file, most of it for opening the table (the largest holds 2,197 records). `python3 -I -B program/pair_record.py --all CELL OUT` writes all files of a parent cell
with 0.04 s each. `bash make_many.sh NAMES OUT` writes all files named in the list NAMES (one name a line) on all processors. Python 3.8 or later, standard library only; all texts were written with 3.14 and once more, on another system, with 3.13. Lean needs about 5 minutes and 11 GB of
memory for one file and reads nothing but the text and its imports; it starts no program.

**Names.** `NPMP1.SP.<slot>W<k>Q<q>T<t>.Q<a>x<b>S<i>_<j>P<p>`: parent cell from `w = k/128`, `q = <q>/1000`, `t = <t>/100`, divided into `a` times `b` boxes in `w` and `q`,
box `(i, j)`, pair number `p`.

**The head of the texts.** The comment at the head of each text names, in two short words, the first writer of the files and the author of the pair of rows it uses.
They have no other meaning. They stay because Lean stores this comment in the compiled file.
