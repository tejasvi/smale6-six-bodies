# Certificates of two solutions at t = 0, closed in parts: searched again, written again

This folder writes 5,526 Lean files: the modules `TPKL..`, `TPKM..`, `TPKP..`, `TPKQ..` and `DHTP..`. They are used in input 3. `MAP.tsv` says what each kind of file states.

## What a file says

A certificate of two solutions is a box in three real parameters with an enclosure, in whole numbers, of two classes of solutions that lie close together over it. The files `TPK.` treat 257 such certificates at t = 0; `TPKM`, `TPKQ`, `TPKP` and `TPKL` are four runs over different rows, the names inside are alike. In twelve certificates at t = 0 small boxes at a corner point were left open by the general method; the files `DHTP` close them.

| names | number | content |
|---|---|---|
| `A<n>`, `B<n>` | 257 | the certificate as a whole: its parts put together |
| `A<n>c`, `B<n>c` | 257 | the polynomials of the certificate in whole numbers, and the check that they belong to it |
| `A<n>p<k>`, some with `b` behind the name | 509 | one part of the box: the tree of its smaller boxes put together, on both sides (`b`: the numbers and checks that the leaves share) |
| `A<n>p<k>g<i>`, `A<n>p<k>h<i>` | 1,952 | some leaves of that tree with their own small certificates (`g`), or parts of the checks for them (`h`) |
| `DHTP.TP<n>`, `TP<n>_<i>`, `TP<n>_<i>_<k>`, some with `b` or `x` behind the name | 305 | one such box, or a piece of it: the tree of smaller boxes put together (`b`, `x`: the numbers and checks that the leaves share) |
| the same names with `g<k>` or `h<k>` behind them | 2,230 | some leaves of the tree with their own small certificates (`g`), or parts of the checks for them (`h`) |
| `DHTP.N<n>`, `N<n>K` | 16 | the certificate as a whole: corner boxes and the rest put together (`K`: one hypothesis is left, which the file without `K` fulfils) |

The statement for a box is `HCLR.SO6`: at every point of the box whose solution lies in the enclosure given by the printed polynomials, the block of this solution is closed on the given side. Put together the boxes give `InKW` for the set of the certificate: `InKW p S` says that the set `S` and its sign partner lie in `HDFIN.KW p`, the set of the blocks at which every end of the class `p` with `r_K` in [1/20, 1] is excluded. The theorem for the certificate has one premise, `hEq`: the ends of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove that.

## How to call it

```
bash make.sh TPKM.A0086p0h01 OUT    # one text: seconds; up to some minutes when it holds large trees or many records
bash make.sh all OUT                 # every text; all OUT 0 8 .. all OUT 7 8 share the work
```

It needs Python 3.8 or later without further packages, `zstd`, bash, gcc and g++ (with the library quadmath that belongs to them) and an x86 processor with AVX2 and FMA. No other folder is read.

## What the program does

Two kinds of lines make up nine tenths of the volume of the texts, and only they are computed again (`program/pair_parts.py`).

* **Trees.** On many boxes of a part the two solutions are treated one by one: for each of them a tree of smaller boxes is wanted, on whose leaves a rule on masses or sizes, or a program box, decides. A search program (C++, `program/engine`) covers the box from the whole numbers of the box and of the enclosure, which stand in the text of the part, and prints one row; `program/kt_libG.py` turns it into Lean definitions and checks. 3,102 trees are computed so, 8 of them with a second setting, because the cheaper of two trees was taken then.
* **Records.** On other boxes a new certificate is made for the two solutions together: 2052 whole numbers from Newton's method, an approximate inverse of the matrix of derivatives and its three derivatives. The line `theorem i<record>` of a text names the parent of a record and its box; `program/engine/records.cpp` computes the numbers from them, without any search, and `program/records.py` prints them. 26,906 records are computed so, some of them of a simpler kind (affine polynomials without a new certificate).

Everything else, the cuts of a part into boxes, the trees over the new certificates and the statements, stands in `data/frames` as it stands in the texts (99 MB packed, blocks of texts; `data/blocks.tsv` says in which block a part lies). The lines `@@ ..` and `@R ..` and a single `@` there mark the places of what is computed. `data/certificates.tsv` holds position and half widths of the ten certificates whose own files belong to another folder (`W0AB.T0K..`).

`make.sh` never writes a text with another checksum: the first 16 digits of every SHA-256 stand in the frames.

## What the digits depend on

Both programs compute in ordinary double precision. Another version of the compiler would fuse other products, and a C library built without fused operations (the usual case; ours was built with them) gives other last digits in a few functions; then a search may cut at another place. So the search, and the function for a new certificate that both programs call, are not compiled by `make.sh`: `program/engine/search.s.zst` and `kpcore.s.zst` hold the assembler text that g++ 15.2.0 made of `program/engine/src`, and `fixed_digits.c` the library functions in question, in four files beside it: `hypot`, `cabs`, `csqrt` and the product and quotient of complex numbers, written for this release from published formulas, `exp2` from Arm's Optimized Routines (MIT) and `cbrt` from the GNU C Library (LGPL-2.1-or-later); origin, licence and changes stand in their heads. `whole_numbers.c`, written for this release, does the arithmetic of long whole numbers. In `records.cpp` every fused step is written out, so any compiler will do. The two programs are built at their first use into `OUT/.engine`, or into the folder that `PAIR_ENGINE` names.

## How far this was tested

All 5,526 texts were written by `make.sh all` of this folder and the written files have the SHA-256 of the list. The two programs were those that the folder itself had built in a plain Debian 13 system without network (gcc 14.2); the run was on AMD processors (Debian 13, Python 3.13).

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. `TPK.` was compiled with `--threads=1 -DElab.async=false`; for `DHTP` the option field of the map has a question mark, because the command line of the run is not certain. The texts set the option `Elab.async false` themselves.
