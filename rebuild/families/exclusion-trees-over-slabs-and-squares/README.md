# Exclusion trees over slabs and squares

23,925 modules `S0EUM.s<slab>_<path>` of input 25. The program writes every one of them again, byte for byte.

A module treats one cell: a box of the parameters (s, A, T), namely a slab `s0 <= s <= s1` with its window in A and in T (39
slabs with their windows, `data/slabs.tsv`), times a square of the complex number `u2` that the path of the name finds by
quartering the first square. Theorem `ex` (`S0EU.ExS`) says: there is no lead point with (s, A, T) in that box and its root
`u2` in that square. A lead point (`S0EJ.PtR`) is here a point of the chart with the signs s = 1, d2 = 1, d3 = -1 and with
`m1 = s^2`, `m2 - m3 = A s^2 (1 - s^2)`, `t^3 = 1 - T s^2`, 0 < s. The proof is four trees, for small x, small y, the middle and the far part of the
variable; a node cuts the slab or the square of `u2`, or quarters the square of the variable, a leaf is one test that the
kernel evaluates in whole numbers.

## The program

`bash make.sh S0EUM.s33_1203312 OUT` writes `OUT/S0EUM/s33_1203312.lean`;
`bash make_many.sh NAMES OUT` writes all modules named in the file NAMES. The folder reads nothing from outside.

- `program/discs.py`: discs with whole numbers in the unit 2^-40, rounded outward, and the tests of the leaves;
- `program/holder.py`: the tests with the Hoelder bound;
- `program/tables.py`: the tables of a base box (first order in s and u2);
- `program/tree.py`: the search of the trees;
- `program/text.py`: the Lean text;
- `program/write_cell.py`: one module by its name.

`data/cells.tsv` gives for every module its edition (A to F, the six forms in which the files were made: which leaf
theorems, which size of a term) and the factor `f` of the small radius with which the search succeeded. Nothing else is
stored: the search itself is repeated.

Plain Python, no packages. Python 3.13 was used; `sum` of floats is rounded otherwise before 3.12, so an older Python can
give another (also valid) tree.

## Tested

All 23,925 texts were written again with this program, on two machines (AMD processors, Python 3.13), and every one has the
SHA-256 of the text that was compiled. Samples of every edition come out the same with Python 3.14 too.

About 15 seconds and 100 MB for a file on an idle processor (less than one second to some minutes), some 100 processor hours
for all; a text has .03 to 31 MB, all together 47 GB.

## Compiling

Lean 4.35.0. The files read no data file. They import the library `S0EU` (`LeafU`, `KrflU`, `LeafU2`, `LeafU4`, `LeafU5`).
