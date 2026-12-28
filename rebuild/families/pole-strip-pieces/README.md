# Pieces of the strips at the pole of the pair

**What the program does.** `bash make.sh MODULE OUT` writes the Lean text of one piece. A piece is a small box in three parameters of the pair, `sig`, `C` and `t` (the ratios are `ρ2 = sig^-12` and `ρ3 = C sig^-12`), with `t` near 0. Its two files are

* the tube (`C1PY.T.NAME`, `C1PD1.SXT.NAME`): for every parameter in the box the 13 rows of the pair system have a solution inside an explicit box around explicit polynomials, and it is the only one inside this box (theorem `tube`; theorem `loc` gives a smaller box);
* the leaf (`C1PY.L.NAME`, `C1PD1.SX.NAME`): on the part of the box that the piece stands for (`ob`), the root of the pair that the selector `Lp` does **not** select is closed; in the pieces for both roots, both are. The statement is `RLF1.LeafCloseDXrG T S k`: `S` are the blocks that belong to the zeros of the stored tube at the parameters in `ob` and to that root (`TOGPK.T2Z.tubeSetZOnP`), `k` is the class of the tube. Its window (`DBE.DEWinHr T 19`) asks `T (m1 + m2 + m3 + m5) <= m0 + m4` and `19 m0 <= m4`. `C1PD1.SX` has `T = 10 ^ 4`; it is closed by the second end equation. `C1PY.L` has `T = 0`, so the first condition falls away: from a start value of the outer mass on by the second end equation, and below it by the size of the first one.

`make.sh C1PY.L.NAME OUT` writes the tube too; `make.sh C1PY.T.NAME OUT` writes the tube alone. The same holds for `C1PD1.SX` and `C1PD1.SXT`.

**The program checks itself.** After writing it compares every text with the published sum (`data/sums.tsv.xz`). It ends with code 0 when each text is the published one, and with code 3 and one sentence when it is not.

**How.** From the box and a stored larger tube the program finds the roots at the nodes of the box, fits the centre polynomials, takes approximate inverses and radii (floating point), and rounds all of it to integers. The exact test of the rows is made in C with integers (`row_test.c`). The data of the leaf (discs, reciprocals, outputs with their radii, the last inequality) are then computed with exact integers, the operations that Lean repeats in its kernel. A box that does not close stops the program with a message.

**Where its data come from.** `data/pieces.tsv.xz`: one line a piece, 17,855 lines: name, stored tube, class, the box as six fractions, the box in the form of the covering, the selector (two integers, or `-`), the discs of the inner variable, the kind of the leaf, the kind of the last digits. `data/kits/`: the 133 stored tubes that the pieces cut (centre polynomials, radii, box, chart rows). The boxes were found by a covering search; its result is this table, the search itself is not needed. The program reads nothing from outside this folder (`INPUTS.tsv`: none).

**Repeats to the byte.** All 35,710 texts of this folder come from the program (grade A), on every processor, without any setting. The texts were written with a matrix library whose last digits depend on the processor; each line of the table names the kind of its digits:

| kind | the texts were written on | pieces |
|---|---|---|
| a | AMD processors with AVX-512 | 13,895 |
| b | Intel processors with AVX-512 | 2,573 |
| c | processors without AVX-512 | 1,387 |

`fixed_order.py` and `numbers.c` do every step whose last digits would depend on the processor or on the version of a library in the order of its kind: sums in pieces, products with one rounding, small linear systems, lengths and roots of complex numbers. The constant matrices of the fit stand in `data/fit.xz` for each kind. The fit inside the leaf (11 million numbers) is computed in an order of its own; 459 of its numbers round the other way, and `data/fit_changes.tsv.xz` names them.
COMPARED with the texts of the proof: ALL 35,710 TEXTS WERE WRITTEN AGAIN TWICE, with Python 3.14.4 and with Python 3.13.5 (AMD processors), AND ALL ARE EQUAL. Besides: all 17,855 tubes once more with numpy held to the instructions of an old processor (no AVX2); by lot 278 texts on an Intel processor in a bare Debian 13, 306 with numpy 2.2.6 and 306 with numpy held to an old processor: all equal.

**Versions.** Python 3.12 or later, numpy and a C compiler (`cc`, or `CC=...`). Tried: Python 3.13.5 (Debian 13, C library 2.41, gcc 14.2) and Python 3.14.4 (C library 2.43), with numpy 2.5.3; numpy 2.2.6 gave the same texts. The two C files are compiled once for each user, in a folder of their own below `${TMPDIR:-/tmp}`.

**Time and memory.** A tube takes less than a second, a leaf 2 to 35 seconds, depending on the piece and on the load of the machine; one processor, 0.2 GB of memory.

**Foreign code.** `numbers.c` follows the order of the operations of OpenBLAS and NumPy (both BSD-3-Clause), two functions in `fixed_order.py` and `complex_sum.py` follow the steps of CPython (PSF-2.0, text in `program/LICENSE_PSF-2.0.txt`); the notices stand in the heads of these files. Everything else was written for these texts.

**What Lean reads while it compiles such a file.** Nothing but the imports: the leaf imports its tube, the stored tube (`C1PK.TubeCluT2.NAME`) and library files. Options of the command line: `--threads=1 -DElab.async=false`.

**Heads.** The stored head comments name the maker and the program file of that day; they are part of the compiled file and stay as they are.

508 more pieces were written with older forms of the head; they go out as texts, in the folder `joins-and-covers-of-the-pole-strips`.
