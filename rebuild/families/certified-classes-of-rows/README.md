# Certified classes of the rows

17,497 modules `S0SP.<row>_R<root>.b<number>` of input 25. The program writes every one of them again, byte for byte.

A row is a rectangle in the two parameters A and Tau times a range of s in the slab of smallest s. For each root of the row
these modules hold the certified classes of its boxes. A record stands in a namespace of its own: `BX` the box, `RD` the tube
of the root (two complex unknowns), and for every class `C` its certificate (five complex unknowns: centre polynomials of
degree 6 in the three parameters, radii, an approximate inverse of degree 2 to 6, packed into one whole number), `c.._ok` the
contraction check, `K` and `k.._ok` the test that neither the fibre point of a lead point nor its partner lies in the class,
`E` its discs. Theorem `ent..` (`S0SV.EntOK`) says: at every lead point over the rectangle of the record whose pair (u2, u3)
lies in the wide root tube of the row, the discs of `E` hold solutions of total weight at least 1, and neither the fibre point
nor its partner. `good` collects these entries for the tree of the row. The kernel evaluates every check.

## The program

`bash make.sh S0SP.S0S_r11c31_1_r3_R2.b5 OUT` writes `OUT/S0SP/S0S_r11c31_1_r3_R2/b5.lean`;
`bash make_many.sh NAMES OUT` writes all modules named in the file NAMES. The folder reads nothing from outside.

The centre polynomials are the power series of the solution in the box, and the inverse is the series of the inverse of the
slopes. Both follow from the box and the constant terms:

- `program/tubes.cpp` computes them again, with `+ - * /` of doubles in a fixed order (the two systems of equations stand in
  `program/equations.inc`), so every machine gives the same numbers. Compile without `-ffast-math` and with
  `-ffp-contract=off`, as `make.sh` does. `program/tubes.py` is the same computation in plain Python, with the same numbers;
- `data/classes_<number>.tsv.xz` hold for every record the box, the constant terms, the radii, the small differences between
  the stored numbers and the computed ones (most are zero, the others a few units of the last place), and the few numbers of
  the exclusion test; `data/index.tsv` says in which table a module stands;
- `program/records.py` puts the text together (the head of this file explains every field), `program/codec.py` packs the whole
  numbers, `program/write_records.py` writes one module by its name.

Needed: Python 3.8 or later without packages; a C++17 compiler makes it faster.

## Tested

All 17,497 texts were written again with this program and these tables (Python 3.13, AMD processor), and every one has the
SHA-256 of the text that was compiled. The three samples come out the same with Python 3.14, and one of them also with
`TUBES=python`.

One to two seconds a file, about 15 seconds in plain Python; a text has .03 to 4.5 MB, all together 18.9 GB (5.2 GB packed);
the tables have .43 GB.

## Compiling

Lean 4.35.0. The files read no data file.
