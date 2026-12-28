# Cells along a flattened surface

This folder writes 11,164 Lean files: 5,582 modules `Gam2Sq1.SVC.<family>B<number>` and the same number of partners `Gam2Sq1.SVL.<family>L<number>`. One module holds ten cells (the last one of a family can hold fewer). They are used in input 33, through the files of the folder `gluing-of-cells-along-a-surface-as-texts`.

## What the files say

The parameters are three masses `m1 <= m2 <= m3`, `m2` nearly equal to `m3`. Close to the surface S(1;2,3), `m1 (m2 + m3)^2 = (m2 m3)^(3/2)`, some solutions of the equations of the problem change very fast. The cells use three parameters in which this surface is flat:

* `v = 1/2 - 1/(s + 1)` with `s = (m3/m2)^(1/2)`,
* `ta = q(v) - (1 - t)` with `t = (m1/m2)^(1/2) + (m1/m3)^(1/2)` and the polynomial `q(v) = v^2 (1572857/2^18 - v^2 (11253/2^9 - v^2 11139/2^7))`; the surface is `ta = 0` up to 1.1e-8,
* `k = 1/m3`.

A cell is a box in `(v, ta, k)`. Over the box one solution of the chart equations (eleven complex unknowns) is followed. The text of a cell gives polynomials for the centre of a tube around it, a radius for every unknown and an approximate inverse matrix, all as integers over a power of two, and proves

* `tube` (in the namespace `PK2.<cell>`): over every point of the box the tube holds exactly one solution of the chart equations; `loc`: it lies in a smaller tube inside; `okc` (in `Gam2Sq1.SVC.<cell>`) puts these facts together for the box with centre `c` and half widths `h`,
* `held` (`Gam2Sq1.SV.HeldS`): at every zero of the system `Z10` in the region of the cell the inequality `MWBFK.TriHK` is true. It is the inequality by which later theorems exclude such a zero.

All tests are computed in Lean's kernel (`by decide +kernel`), so no number of the text has to be believed: a wrong one would make Lean refuse the file. The file `SVL` holds the long numbers and the integer test of the tubes, the file `SVC` the theorems.

Families: `SV7.`, `SV8.`, `SV9.` are three solutions over `m3` from 53 to 264, `SVDA` is the third of them over `m3` from 6 to 18. The letters `A C F U` only tell in which list a cell stands.

## How to call it

```
bash make.sh Gam2Sq1.SVC.SV8UB0010 OUT       # the texts of this module and of its partner
python3 program/cells.py --list              # the names of all modules
python3 program/cells.py --sums SV8U.10      # writes nothing, prints the SHA-256 of both texts
```

One module takes about 12 seconds of one processor and less than 1 GB of memory. It needs Python 3 with numpy, `xz` tables are read by Python itself, and a C compiler (`cc`, `gcc` or `clang`) for small programs in `program/kit/kit_fast`: `pk2k_v1.c` and `pk2k_v2.c` do exact integer arithmetic, `digits.c` the steps in double precision (see below); they are compiled into a temporary folder. If the folder named in `CELLS_FAST` holds `pk2k_v1.so`, `pk2k_v2.so` and `digits.so` already, they are taken from there.

The folder needs no file from outside (`INPUTS.tsv`: none). Lean reads and starts nothing else while it compiles these files.

## Where the data come from

`data/<family>.jsonl.xz` has one line for each cell: centre and half widths of the box as fractions, the solution near the centre in double precision, one number that only the search used, and the degrees of the polynomials. The boxes were found by a search that halves a box until its certificate passes; that search is not needed here and not part of this folder. The writer follows the solution to 729 or 1,331 points of the box by Newton's method, fits the polynomials, rounds them to integers, tests the certificate in exact arithmetic with the same rules as Lean, and prints the texts. A cell whose certificate fails by the rounding of double precision is left out and its number stays free; such cells were computed once more with better start values and stand in the other folder.

## Same bytes

The last digits of the solutions depend on the routines that numpy's linear algebra chooses for the processor. The modules were computed on 133 machines of three kinds; `data/digits.tsv` holds one letter for every module:

| letter | made on | modules |
|---|---|---|
| `a` | newer AMD processors, AVX-512 | 3,667 |
| `b` | Intel processors, AVX-512 | 997 |
| `d` | processors without AVX-512 (AVX2) | 918 |

`digits.c` does every step whose last digit depends on this (values and derivatives of the equations, Newton's method, linear systems, inverses, long sums) in the fixed order of the kind; `data/fit.xz` has the constant matrices of the fits, one row for every kind. Third powers of numbers are rounded once in the program; where the routine of the time gave the next number above or below, `data/cubes.tsv.xz` says so with one sign (11 or 13 signs a cell). So the published bytes come out on every processor of the kind x86-64, without a setting. It has to be compiled with `-ffp-contract=off`, as `cells.py` does, which then tries it before it writes anything. Without a compiler, or when a compiler does not keep the order, the call ends with code 3 and one sentence.

In `digits.c` the order of the operations is that of OpenBLAS and `numpy` (BSD licence); the notices stand in its head.

All 5,582 modules (11,164 files) were written anew with these programs and tables and compared with the published SHA-256 sums of the Lean texts: every one is the same (AMD processor, Debian 13 with glibc 2.41, Python 3.14.4, numpy 2.5.3). 1,457 modules out of all families and letters were written a second time as an older processor would do it (numpy without AVX2 and AVX-512, `digits.c` without fused instructions), and 143, again out of all families and letters, on an Intel processor, once with Python 3.14.4 and numpy 2.5.3 and once with Python 3.13.5 and numpy 2.2.6: all the same.
