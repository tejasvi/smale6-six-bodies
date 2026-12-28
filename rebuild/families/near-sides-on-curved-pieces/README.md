# Near sides on curved pieces

This folder writes 203,676 Lean files, all modules whose names begin with `MF2NS`. They are used in input 3, below the theorem `SGL12.EdgeLeftV43`.

## What the files say

A *pair box* is a box in three real parameters `z`, `C`, `t`. Over it two solutions of the equations lie close together: they are the two roots of a square root and meet on a surface in the box. A pair box has two sides, `A` and `B`. For each of 122 sides there is one theorem, `MF2NS.<side>.side`: the whole side is closed, for all end masses `m0`, `m4` with `19 m0 <= m4`, but for the ends of the kinds `MonoAt`, `MonoACond` and `AnyIso`, which other files treat (the statement is `RLF1.LeafCloseDXrG`, defined in the library module `RLF1.ClassLeafV1`). For 32 sides near `t = 0` its name is `side_of_bottom`, and a thin slab at `t = 0` stays as a hypothesis; that slab is closed in other files.

A side is cut into halves along `z`, `C` or `t`, again and again, until one integer test closes each piece. The pieces follow the surface where the two solutions meet: `z = phi(C, t) + zeta` with a polynomial `phi` of degree four.

| file | number | content |
|---|---|---|
| `<side>.Phi` | 122 | the polynomials `phi` and the ends of their regions |
| `<side>.M<n>` | 203,432 | a subtree of the cuts: its pieces with their numbers, one theorem a piece, joined up to the root of the subtree |
| `<side>.Side` | 122 | the cuts above the subtrees and the theorem for the whole side |

A piece holds twelve quadratic forms with radii, one Newton step for both solutions at once, and what closes each of the two: a sign, or three to six windows for the labels of a cube root. Lean's kernel computes the tests (`by fastk`, `by decide +kernel`). Nothing in a file is taken on trust from this program.

## How to call it

```
bash make.sh MF2NS.C2P17C000000B.M003 OUT     # one file, one to a few seconds
PYTHON=/path/to/python3 bash make.sh MF2NS.C2P17C000000B.M003 OUT     # the same with another Python
```

It needs Python with numpy. To give the files byte for byte it needs the versions with which they were made, Python 3.14.4 and numpy 2.5.3 (see below). If a C compiler and the Python headers are there, a small helper with exact integer arithmetic is compiled first; it gives the same numbers two to three times faster. The files import the tube files `KGNS.T.<box>` and `PKNS.T.<box>` and library modules. Lean reads no other file and starts no program.

## Where the numbers come from

* `data/tubes`: for each pair box the digits of twelve polynomials in `z`, `C`, `t` with their radii, the same as in `KGNS.T.<box>`.
* `data/sides.json`: the surfaces, the root box of every region, the form of the closing file.
* `data/trees/<side>.tsv`: one line a file: number, root of the subtree, the subtree as one word, one letter and one digit, and in ten files one more import. The word is in reading order: `0`, `1`, `2` cut along `z`, `C`, `t`, lower half first; a letter is a piece and says which kind of test closes it (`program/shape.py`, `program/write_near.py`).
* `data/literals`: for 8,375 pieces of four sides of class 0 the directions of one test; they were searched once.

The trees were found by a search over many hours. The search is not in this folder; its result is the tree.

`program/twin` and `program/zero` are the arithmetic of the Lean tests in Python, step by step the same, with floating-point fits that only choose the numbers. `zero` is the part for the 32 sides of class 0 (`C0P...`).

## What repeats and what does not

Every file comes out byte for byte. Two things matter besides the versions:

* The floating-point fits depend on the vector instructions of the processor. The digit in the table says with which kind the file was made: `5` with AVX-512, `2` with AVX2 only. For `2` the program sets two environment variables itself. For `5` (198,980 files) the processor must have AVX-512; without it the program stops with "Illegal instruction" (code 132) and writes nothing. The files of kind `2` (4,452) come out with the published bytes there.
* The letter in the table names the library file over which the file was compiled in the end (`p`, `m`, `n`, `q`, `v`, see `library` in `program/write_near.py`). It changes one import line and the names of the tests, no number.

All 203,676 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same.

The versions count as well. With Python 3.14.4, numpy 2.5.3 (OpenBLAS 0.3.34) and the C library glibc 2.43 the files came out the same on AMD processors of two generations. Where the C library is built for processors with fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form), `hypot` and the length and the square root of a complex number end on another digit now and then than on ordinary systems, whatever its version; therefore `make.sh` compiles `program/same_digits.c` and lays it in front, and the bytes are the same with glibc 2.41 too (tried on the samples). With Python 3.13.5 and numpy 2.2.6 none of 42 files did: the fits round differently, and the numbers differ in their last digits. The program tests every piece with the exact integer arithmetic of the Lean test before it writes it, and it accepted all pieces of those 42 files too.

The first comment of each file names the programs that wrote it first by short names. These names have no other meaning. They stay because Lean keeps such a comment inside the compiled file.
