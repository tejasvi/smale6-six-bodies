# Pairs of zeros in one tube

The files `PKW.LE3KP<group>B<number>`: 4,655 files with one to ten boxes each, 39,609 boxes in all, and 14 files of definitions beside them (`PKW.F_w1.*`, `PKW.U_ln.*`).

A box is a small cuboid of the three parameters (e, y, ka) of a chart of the masses. Over each of these boxes two zeros of twelve equations are held together, as ONE zero of 24 equations in 24 unknowns:
the middle of the two (12 numbers), the direction from one to the other (11, the first component is 1) and the square of half their distance in the first unknown (1).

| names | what it is |
| --- | --- |
| `PKW.LE3KP<group>B<number>` | for every box of the file the lists of its tube and one theorem `ok`: the kernel computes that the row test `rowRinF` (`PKLF.FastV3`) of these lists is true. The lists: `cenSt`, the 24 unknowns as polynomials in the three parameters (degree 5 or 6); `ySt`, an approximate inverse of the Jacobian, 24 x 24 polynomials of degree 2 or 3; `radN` and `rinN`, the bounds; `pcs`, the box |
| `PK2.FWE3KP<group>B<number>` (in another folder) | imports this file and draws the conclusions about the zeros from the test |
| `PKW.F_w1.*`, `PKW.U_ln.*` | 14 files written once for each of two other charts: the equations as lists of instructions and the facts about them that every box of the chart uses (`PKW.U_ln.L` and `PKW.U_ln.LR` stand in the library) |

All coefficients are whole numbers in the unit 2^-64; a polynomial stands in the text as two long numbers, one for the real and one for the imaginary parts, with a place of 96 bits for each coefficient.

## The program

`bash make.sh MODULE OUT` writes the text of one file. It needs Python 3 (its standard library is enough) and a C compiler. It reads nothing from outside this folder (`INPUTS.tsv`: none). A file with ten boxes takes about one second.

* `data/boxes/<group>.tsv.xz`: one line a box: number of the file, name of the box, degree, centre and half widths, `radN`, `rinN`, kind of the box (see below), start of Newton's method.
* `data/corrections/<group>/B<number>.xz`: whole numbers for the boxes whose start is not known (see below), 614 MB in all.
* `data/equations.json`: the 24 equations as a list of instructions.
* `data/fit.txt.xz`: the constant matrices of the least squares fits, as numbers in double precision, written in hexadecimal digits.
* `data/definitions`: the 12 files of the two other charts, word for word.
* `data/sums.tsv.xz`: the SHA-256 of every text. `make.sh` compares; if a text should come out differently, it says so and ends with code 3.
* `program/pair_tube.py`: Newton's method in double precision gives the zero and the inverse of the Jacobian at 512 or 729 points of the box, a least squares fit gives the polynomials.
* `program/numbers.c`: the equations, the linear systems, the inverses and the long products, every operation in a fixed order (that of OpenBLAS and numpy; notice in the head of the file).
* `program/make_file.py`: the text around the numbers.

## The last digits

The coefficients are rounded results in double precision, so the text depends on their last digits. The files were made with a matrix library on three kinds of processors, and the library adds up its sums in another order on each.
`numbers.c` does every step in the order of the kind that made the box. The table names the kind by the length of the pieces in which a long product is added up: 256 or 128 (processors with AVX-512), 192 (without).
So the texts come out byte for byte on every processor of AMD and Intel with a fused multiply-add, that is since about 2013, whatever its kind; other processors were not tried. Tested on AMD and on Intel processors, with Python 3.13 and 3.14, and with a C program built without any special instructions.

For 14,573 of the 39,609 boxes the start was not kept. Here they start from the constant terms in the text, rounded to nine digits; the results then differ from the text in the last places, and `data/corrections` holds the differences in the unit 2^-64
(kind 0 in the table). One more box is done in this way, because it is the only one of its file that comes from another kind of processor.

All 4,655 files with boxes were written again and compared: 4,651 are the same as the compiled texts, byte for byte. In the other four (`PKW.LE3KPf22pc2B0013`, `B0015`, `PKW.LE3KPf22s1B0109`, `B0110`) the second comment was made neutral (neutral head);
`data/new_sums.tsv` gives the SHA-256 of these four as they come out here and beside it the SHA-256 of the text that was compiled; with the old comment they have that sum. From these four files some boxes were taken out later, because they stand in another file as well; that file is imported.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
