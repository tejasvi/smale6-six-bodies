# Small boxes of one chart: tubes, trees and checks

This folder writes 232,238 Lean files: all modules whose names begin with `EKP3QB`, `EKP3QN` or `EKP3QK`. They are used in input 33 (`D3ASM1.LastThmR23`), by the modules `EKLA1.KO_*`.

## What the files say

Four bodies have the masses `1 ≤ m1 ≤ m2 ≤ m3`. Divided by their sum, `m2`, `1` and `m1` are `t^3`, `t^2 A^2` and `t^2 B^2`, and `m3` is the rest; `A, B, t` are the three parameters of a chart. In it twelve complex numbers of size about 1 satisfy twelve polynomial equations (`program/rows_kprime.py`).

An earlier cover (`EKL7.T2a1.B*`) has boxes in `A, B, t` with one solution over each. For 946 of these boxes a file here proves, in the words of Lean,

    theorem kill : ∀ y ∈ Reg psi2 abt2 T, InReg Hs_A1 y.1 → Z10 y.1 y.2 → LeafK y

that is: at every zero `y` (the three masses `m1, m2, m3` and ten complex numbers) inside the tube `T` of the box whose masses lie in the region `Hs_A1` (`1 ≤ m1 ≤ m2 ≤ m3 ≤ 264`), the statement `LeafK y` (`A1K.K71T2.LeafK`) holds. `LeafK` is an alternative of five conditions; from each of them follows `KillAt3`, an obstruction against such a limit of central configurations (theorem `A1K.K71T2.killAt3_of_leafK`). The box is cut into a tree of cubes, and for every cube Lean's kernel computes one exact test. Where cubes stay open, smaller boxes with finer tubes of their own do the rest, nested up to many levels.

| modules | number | content |
|---|---|---|
| `EKP3QB.<box>` | 49,540 | the tube of a smaller box: the solution as polynomials of degree 8 with radii, an approximate inverse, the kernel check, and the theorems that there is exactly one solution inside the radii; in most files the polynomials of the 25 numbers that the tests use, too |
| `EKP3QN.<box>` | 49,540 | `kill` over this smaller box: the inner nodes of its tree, the cells that still smaller boxes do, the theorem |
| `EKP3QN.<box>S<k>` | 130,492 | kernel checks of some pieces of the tree of one box |
| `EKP3QN.<box>D`, `EKP3QK.<BOX>D` | 1,706 | older form: polynomials and tree of one box in a file of their own |
| `EKP3QN.<lot>Rs` | 3 | a list of small rectangles that the files of one lot leave out |
| `EKP3QK.<BOX>`, `EKP3QK.<BOX>S<k>` | 957 | `kill` over a box of the earlier cover, and its checks |

`KT2aq000pmmn0006C0012` is number 12 of the lot `000pmmn0006`: a label of six signs, and the number of the box of the earlier cover.

The files import each other, the library, the boxes of the earlier cover (`EKL7.T2a1.B*`), and in 14 places 243 files `EKP3QP.*`: parts of a few checks that were split once more. These stand elsewhere in this release.

The text of the files changed while the family was made (another order of the parts, a faster kernel check, larger or smaller check files). Most files carry the number of their form in the head; `program/layout.py` knows the forms 8 to 24.

## How to call it

    bash make.sh EKP3QN.KT2aq000pmmn0006C0012 OUT     one file, a few seconds
    bash make.sh --lot 000pmmn0006 OUT                one lot (461 files)
    bash make.sh --all OUT                            all files, some 61 GB of text
    bash make.sh --sums                               module and SHA-256 of its text for all files, writes no text
    bash make.sh --names                              the names of all modules

Calls may run side by side into the same `OUT`, also for the same module: a file gets its name only when it is whole.

It is written for Python 3.8 or later (tested with 3.13 and 3.14) with `numpy`, and needs a C compiler (`cc`): three small C files of `program/` are compiled at the first call. Nothing outside of this folder is read. All texts together took some 35 processor hours with `fastforms.c`.

`program/fastforms.c` is not needed. Compiled as a Python module (`cc -O2 -shared -fPIC -I<folder of Python.h> -o program/fastforms.so program/fastforms.c`, on macOS with `-undefined dynamic_lookup`) it makes the search for the leaves some four times faster, with the same whole numbers.

## What is stored and what is computed

1. `data/certs-*.xz`: a certificate (the tube of one small box) has 9,720 numbers. `tube.c` computes them again from the place of the box and a rough start value, by Newton steps and a least squares fit; the table holds only the rounding noise by which the accepted certificate differs, some 8 KB a box.
2. `outputs.c` computes the polynomials with their errors from the certificate, in whole numbers. For 1,278 boxes some of them differ in the last digits, because search and writer had run on different machines; `data/boxes.xz` holds these corrections.
3. `data/boxes.xz` also holds the shape of every tree: where it is cut and which kind of test decides a cube. `leaves.py` and `search.py` find the numbers of every test again. They are whole numbers; floating point only proposes them.
4. `data/marks-*.xz`: the accepted proposals came from a numerical library, whose last digits depend on the processor. `cnum.py` and `matrix.c` make them in one fixed order of single operations; this table holds the few last digits that differ. 4,349 of the 7,088,446 trees of this kind (the case trees inside the tests) come out with another shape; they stand in `data/boxes.xz` as they are.
5. `data/texts.xz`: the 1,247 files of the first days that an earlier search wrote (768 `EKP3QN.<box>`, 465 `EKP3QK.<BOX>`, 14 check files), as they are.
6. `layout.py` writes the text.

`data/index.json.xz` says where the records of every lot lie. All files of `data/` are xz files. The others consist of many streams, one for each lot, each text, or each block of up to 64 boxes, so that one record can be read alone; `xz -t` tests them, and a damaged stream stops the program. In `certs-*` and `marks-*` a stream holds packed numbers with a short head of lengths, written with seven bits in a byte and the highest bit always 1, so that no letters arise by chance; `tables.py` and `marks.py` read them.

A wrong number anywhere would be refused by Lean's kernel, because every check is computed there again.

## What repeats

All 232,238 texts were written with these programs and tables and compared with the published SHA-256 sums: 232,238 of 232,238 are equal.

Every step uses whole numbers, or single operations `+ - * /`, square root and one fused multiply-add on IEEE doubles, in a fixed order. `numpy` only holds arrays and does such operations on them; no matrix routine, `hypot`, sine or logarithm of a library is ever called (tested: with all of them made to raise an error the texts come out the same). So the texts do not depend on the processor, the C library or the versions. The folder alone, in an empty place and without `fastforms.c`, wrote the same texts on an AMD processor with Python 3.13 and `numpy` 2.2 (1,809 files out of 73 lots, every kind of the table above) and on an Intel processor with Python 3.14 and `numpy` 2.5 (1,988 files out of 42 lots). One lot was also written with `numpy` and its library set to the routines for older processors: equal. On a bare Debian 13 (gcc 14.2, Python 3.13, `numpy` 2.5), without network, 435 files drawn by lot from all kinds came out equal, 1 to 8 seconds for most of them.

No file reads or starts anything while Lean compiles it.

The heads of the files name short words for the programs and makers of that time; they have no further meaning.

## Code after foreign sources

`program/hypot.py` follows the GNU C Library (LGPL-2.1-or-later). The functions `div` and `root` in `program/cnum.py` follow CPython (PSF-2.0). Both files say what was taken and what was changed, and the texts of the licences stand beside them. Everything else in `program/` was written for this proof.
