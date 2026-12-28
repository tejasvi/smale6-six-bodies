# Parts of a pole, in smooth numbers

This folder writes 148,576 Lean files: all modules whose names begin with `PSLN.`, `PLW4.` or `PLW6.`. They are used in input 3, below the theorem of `CoreTopFinalV41`.

## What the files say

Near the end of a curve of solutions the six masses form groups, and two "end equations" must hold. They depend on three real parameters (rho2, rho3, s) and on a zero of six further equations. Where 1/d12² of that zero vanishes (d12 is the distance of bodies 1 and 2) the coefficients grow without bound; such a zero is called a **pole** here. The files treat small boxes round such poles. For this every coefficient is written as a power of d12 times a number that stays bounded (a *smooth* number), and the ratio n = m5/m1 takes the place of d12.

The theorem `leaf` of a file (statement `LeafBV`) says: at every point over its part of the box, for each of the two choices of a sign, if the masses are real, then certain inequalities between the masses and the terms of the end equations hold, or the point itself lies in a closed set (`BothV`). The files above draw the closing statement `RG.RestBoxKillAll` from it: for all real masses, every end of a curve of solutions whose point lies there satisfies the condition `Red9At` that the last step of the proof wants, apart from three cases that other files treat.

There are 119 poles. The box of a pole is halved several times; each piece that is needed is a **part** and has one theorem `leaf` (3,912 parts). A part is cut further into small boxes, 1,026,450 in all, and on each of them Lean's kernel computes a test with rigorous enclosures (`by decide +kernel`).

| file | number | content |
|---|---|---|
| `<set>.<pole>_b` | 504 | the zero at the pole with wider radii, checked again |
| `<part>` | 3,912 | theorem `leaf` of the part; small parts stand in this one file |
| `<part>_e`, `<part>_d` | 2,750 | the numbers of a large part: a zero over its box and the nine numbers on which the test starts |
| `<part>Q01`, .. and `<part>_l1`, .. | 141,410 | the small boxes of a large part, up to 20 in a file |

`<part>` is `<set>.<pole>_p` and the path of halvings: `0d` = lower half along rho2, `1u` = upper half along rho3, `2` is s. A set (`PSLN.K7`, `PLW6`, ..) is only one list of parts that were made together.

## How to call it

```
bash make.sh PSLN.K24.RGPK12pn15_2_c1_b OUT                     # one file
bash make.sh --part PSLN.W2.RGPK12pn14_1_c2_p0u1d2u0d1d2u2u0u2u0u2u0u1d1d1u2u2u2u OUT 8     # all files of a part, 8 processes
bash make.sh --list                                             # all names
python3 program/search.py RGPK12pn21_1_c2 0u2u2u0u2u1d0u2u1d0u  # how a tree of small boxes is found
```

It needs Python 3.12 or later with `mpmath` and `numpy`, and a C++ compiler (`g++` or `clang++`); it reads nothing outside this folder. Every text is compared with the published one when it is written (`data/sums.txt`, the first 16 digits of each SHA-256 in the order of `--list`): if it differs, the program says so and ends with code 3. `program/fast_products.cpp` is compiled into a temporary folder at each call (a few seconds); `FAST_LIBRARY=<file>` takes a library that is compiled already. Older versions of Python add floating-point numbers in another way, so a last digit may differ there.

Without a compiler the program runs too, much slower (on a busy server about 55 seconds before the first small box and 4 to 9 seconds for each, in place of about 2 and 0.1 to 0.6), with the same results.

All files together take about 75 processor hours on a server with two threads on each core. A file with small boxes needs only its own boxes, so every file can be written alone in seconds.

## Where the data come from

- `data/poles.jsonl`: for each pole the box, an approximate zero at its centre and radii.
- `data/equations.json`: the six equations as a list of steps, the same list as `progR` and `outR` in the Lean file `MixHoTM/RowsPM1.lean`.
- `data/smooth_program.json`: the 226 steps that compute the smooth numbers, and how each coefficient is put together from them.
- `data/parts.tsv`, `data/bases.tsv`: for each part the form of the text, how it is cut into files, and the **tree** of its small boxes: `0`, `1`, `2` = halve along this axis, first the lower half, then the upper one; `.` = a small box.

The trees were found by a search: a box that does not pass is halved along the axis on which the failing number depends most (`program/search.py`). Tried on eight parts of form 9 (the forms are explained below), it finds exactly the trees of the table. The older forms came from the same search with simpler rules for the axis; their trees are larger. The search is not needed here, the trees are in the table. Lean checks every small box again, and a wrong tree or number would be refused.

`program/`: `make.py` (start here), `texts.py` (the Lean texts), `leaf.py` (one small box), `labels.py` (the test of one limit position), `pole.py` (the zero over a part), and below them the arithmetic: `taylor.py`, `straight_line.py`, `inverse.py`, `halving.py`, `record.py`, `programs.py`, `enclosure.py`, `rectangles.py`, `rationals.py`, `fast.py`.

## Same bytes

`make.sh` wrote all 148,576 files, and each was compared with the published SHA-256 sum of the Lean text: all of them are the same. The versions were Python 3.14.4, numpy 2.5.3, mpmath 1.3.0, on Linux with glibc 2.43. In a plain Debian 13 (Python 3.13.5, glibc 2.41, g++ 14.2, the same numpy and mpmath) 220 files drawn by lot from all kinds were the same too.

**Processors.** The last binary digit of a few numbers comes from a power `x ** 3` in ordinary floating point. `numpy` has its own function for that on processors with AVX-512, and its last digit is not always that of `pow` in the C library; 2,935 of the parts were made on such processors, 977 on others (the mark in `data/parts.tsv`). This program always calls `pow`, whatever processor it runs on. In 11,411 of the 1,026,450 small boxes a number of the text hangs on the difference: for these `data/last_digits.tsv` names the numbers x (13,140 in all) at which x ** 3 is moved by one unit in the last place. So every processor gives the same bytes (x86-64 and Linux with glibc; other processors and other C libraries were not tried). The program checks every number exactly before it writes it, with the conditions that Lean checks; a text with another last digit would prove the same, only its sum would be another one, and the program would tell you.

The texts come in six forms, because the program was improved while the files were made; the number stands in the head of each file. 2: plain numerals. 4 and 5: numerals that the kernel reads faster, 5 without one kind of test. 7: parts over a slanted box, where rho2 and rho3 move together. 8 and 9: half planes in place of rectangles for the factors of the denominators; 9 has the trees of the better search. Five parts (form 3 in the table) carry the number 4, but were made without two kinds of tests.

The heads name the program that wrote a file first (`c127hU1lo2 pol/psm_text_v5.py` and similar; one also names the program whose form it follows). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean -j 1 -DElab.async=false -Dlinter.all=false --root=OUT -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`: first the base file, then `_e` or `_d`, then the files with small boxes, then the file of the part. While Lean compiles such a file it reads only the files that it imports and starts no other program. Half of the files with small boxes took less than 34 seconds, 95 of 100 less than 80 seconds, the longest 21 minutes; all of them together some 1,570 hours on one processor. A file needs about 3 GB of memory.
