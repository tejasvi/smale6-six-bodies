# Tubes over pairs of solutions

This folder writes the 38,247 Lean files whose names begin with `HpH2TV`. They belong to input 35 (theorem `H2bP2FinalV1`).

## What the files say

The six-body equations are reduced to seven equations `F7` in seven complex unknowns with two real parameters `x2`, `x3`. A solution is followed over a small rectangle of the parameters. Close to some curves it nearly meets one of the solutions in which all bodies lie on a line (32 choices of signs, known in closed form). A **tube** here is a set that is cut out of small boxes around such a solution, over the whole rectangle, together with a thin set around its collinear partner. The files prove for 93,334 rectangles that the tube is *valid* (`ValidTubeIS4`): it is closed; at each parameter point only finitely many solutions lie in it; around each of them the tube is open, so that no solution can leave it through its wall while the parameters move in the rectangle; and every solution in it satisfies the condition `KillPredRealWInScope`: its unknowns `W2`, `W3` are `x2`, `x3` or `-x2`, `-x3` (all bodies on a line); or `W2` and `W3` are both real; or of the two masses `M2`, `M3` that belong to it one is not real or is negative, or `2 x2 < M3 (x3 - x2)`; or no configuration of the range that is treated (`KiteSol.InScope`) belongs to it. So a solution in the tube that belongs to the problem has real `W2` and `W3`.

A certificate is a tree of tiles. On a tile Lean checks a Krawczyk test with integers at scale 2^80 (Taylor polynomials of the solution, an approximate inverse of the matrix of derivatives) and one of the marks *near*, *far* or *cross*. Then it checks that neighbouring tiles fit.

Up to 50 certificates are packed into one group `HpH2TV.<letter><number>`:

| file | number | content |
|---|---|---|
| `D<n>` | 26,342 | the tiles, up to 200 in a file |
| `L` | 1,877 | the list of all tiles of each tube |
| `KP<n>`, `K` | 4,397 and 1,877 | the seams of small parts of the trees; a large group is cut into `KP` files with at most 80 (in the groups `D` 60) of them, and `K` only imports these |
| `Trees` | 1,877 | the trees, their seams and the theorem `cert_ok` |
| `Tubes` | 1,877 | the theorem `tube_ok` of each tube |

## How to call it

```
bash make.sh HpH2TV.A0276.D000 OUT       # all files of the group A0276
LANES=8 bash make.sh HpH2TV.G0028.L OUT  # the same with eight searches side by side
```

It needs Python 3 with numpy and python-flint (`pip install numpy==2.5.3 python-flint==0.9.0`; we tried it with Python 3.13 and 3.14), the program `zstd`, and a C compiler (see "Same bytes"). Nothing is read outside this folder. A group of the letters A and B takes about a minute of one processor, the others between one minute and an hour, on a busy machine the largest up to an hour and a quarter.

## The data

* `data/certificates.tsv.zst`, one line a certificate: group, name, number of the solution, number of the collinear solution, its five signs, the rectangle (`x2` from, to, `x3` from, to), the point where the start values are given, the file of start values, and for some certificates a point on the crossing curve from which the search starts ("-": none). The order of the lines is the order inside a group.
* `data/starts.tar.zst`: 48 files with the 368 solutions at one parameter point each (numpy arrays).
* `data/split.tsv`: the groups whose file `K` is cut, with the size of the cut.

`program/colpair_tree_v12.py` searches one tree. It goes from the start value to the centre of the rectangle, makes a tile, tests it exactly as Lean does, and halves the rectangle when the test fails. The versions 1 to 11 beside it are its parts; `same_numbers.py` does the small systems, inverses, least squares fits and products of matrices. `emit_pair_pack_ng_v2.py` and `emit_tube_ns_v2.py` print it, `group_emit_v1.py` and `splitK_v1.py` pack the groups.

## Same bytes

The numbers in the tiles come from double-precision arithmetic, and all their digits stand in the texts. Two things there depend on the machine.

First, the library for matrices adds up its sums in one order on processors with AVX-512 and in another one on processors without. Our files were made with numpy 2.5.3 and its own OpenBLAS in the order for AVX-512. `program/fixed_linear_v5.c` (linear systems, inverses, products) and `program/fixed_fit.c` (least squares fits, the weights of a tile) do the same steps in this order, one operation after the other, whatever the processor is; `make.sh` compiles them at each call into a temporary folder, and `program/same_numbers.py` puts them in the place of numpy's functions. What numpy still does (sums and products of single numbers) is the same on every x86-64 processor with AVX2 and a fused multiply-add, that is since about 2013; older ones were not tried.

Second, our files were made with Python 3.14 and glibc 2.43. Older C libraries round the function `hypot`, and with it the absolute value of a complex number, in another way in one number of ten. `make.sh` notices this, compiles the small file `program/same_digits.c` and lays it in front of the library.

Without a working C compiler `make.sh` takes numpy's own functions. The texts are then the same on a processor with AVX-512 and glibc 2.43 or later; elsewhere last digits can differ, `make.sh` says so and ends with code 3. In 13 groups that we tried in this way on the code for older processors only the packed numbers in the `D` files were others; the names, the theorems and all other files were the same, and Lean checks every number again.

All 38,247 files were written with this program in settings without AVX-512, and each was compared with the published list of SHA-256 sums: every one is the same. The system was a plain Debian 13 (its own Python 3.13.5, glibc 2.41 and gcc 14.2; numpy 2.5.3 and python-flint 0.9.0 from the public wheels). 4,858 of the files were written on an AMD processor that has no AVX-512 (Zen 3), the others on newer AMD processors with numpy's code for AVX-512 switched off. 20 groups, one of each letter (369 files), were written on an Intel processor with AVX-512 as well, with the same result.

Nothing in the texts depends on the time, the order or the number of processes.

## Compiling

`lean --threads=1 -DElab.async=false -o D000.olean D000.lean` with the imported files on `LEAN_PATH`; the order is `D`, `L`, `KP`, `K`, `Trees`, `Tubes`. While Lean compiles such a file it reads only its imports and starts no other program. In the runs that we timed a `D` file took about 25 minutes of one processor on average.
