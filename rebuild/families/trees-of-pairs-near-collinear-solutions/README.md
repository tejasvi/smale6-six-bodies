# Trees of pairs near collinear solutions

This folder writes 14,622 Lean files byte for byte. All of them are used in input 35.

* `HX97P`: all 11,274 modules but for `HX97P.BU02c.L`, which stands in the folder of the library. 10,853 of them (the trees `BU..`, `MN..`, `MS..`) are used below the theorem of the module
  `HAL1.FaceALFinalV1`, 421 (the trees `CWA1c`, `CWA2c`) below that of `GBC127B1.HpPkg1FinalV2`.
* 15 small packages, of each only the files of leaves `<tree>.D<k>`, 3,348 in all, which hold nearly all of their numbers: `C9e1QC`, `CLU9907C`, `Cp2h3Col`, `Cp2h4Col`, `HAMFCS`, `HAMFR7P`, `HpAL2R1P`, `HpG354TW`,
  `P2G12COL`, `P2G19COL`, `P2OMCOL`, `P2OMKT`, `S3PC`, `SPPT1CP`, `T8ACol`. Their other files are short; they go out as texts, in other folders.

## What the files say

The equations of a central configuration of four bodies are seven equations for seven complex numbers, with two real parameters (x2, x3). For all parameters the collinear configurations
give zeros that are known by a formula. In the boxes of parameters treated here an ordinary zero comes close to such an explicit zero, or crosses it. A tree of pairs follows both over the
whole box: the box is halved in x2 or in x3, again and again, until one test holds on each small box (a leaf). The ordinary zero lies in the tubes of the leaves, the explicit one in a
very thin tube of its own.

`HX97P` has 30 trees, with these files:

| file | number | content |
|---|---|---|
| `D<k>` | 5,444 | up to 100 leaves, each packed into one whole number: its box, a polynomial of order 3 for the ordinary zero, an approximate inverse of the derivative, two radii with seven scales, and polynomials of order 2 for the explicit zero. The kernel computes that the test `leafOk` holds for each (theorem `ok`) |
| `L` | 29 | the list of all leaves of the tree, and that all their tests hold (theorem `hS`) |
| `K<k>` | 5,771 | small parts of the tree; the kernel computes `ptreeOk`: the leaves fill the part, and along every cut both sides fit together |
| `Tree` | 30 | the rest of the tree up to its top, and the theorem `cert_ok`: the whole certificate (`checkPairCert`) holds on the box, whose four ends stand in the theorem, in units of 2^-80 |

The files `D<k>` of the small packages are of the same kind, with up to 200 leaves. Some hold several lists under the names of other modules: they were put together out of smaller files. In nine
packages there are boxes in which both zeros cross; such a leaf has 29 numbers more, and its test is `leafOkX`. All files together hold 801,138 leaves.

## How to call it

```
bash make.sh HX97P.MN9.D005 OUT          # one file: OUT/HX97P/MN9/D005.lean
bash make.sh --part HX97P.MN9 OUT        # all files of one tree
bash make.sh --part S3PC OUT             # all files of leaves of one small package
bash make.sh --list                      # all names
```

Plain Python 3 is enough, no numpy and no other package; nothing outside this folder is read. A file takes one to four seconds. Python 3.13 or newer has a product fused with a sum (`math.fma`), which
is needed all the time; with an older Python, or where the C library is found to round it wrongly (some very old processors), exact fractions take its place: the result is the same, but it takes
about twelve times as long.

## The tables

* `data/pairs/<tree>.xz`, for a small package `data/pairs/<package>.xz`: for each leaf its box (as a step from the box before), the last digits of the zero at its centre, the two radii, and the scales where they change. The zero itself is found
  again by Newton's method from the leaf before. Polynomials and inverse are not kept, because they are a function of the box and the zero; `program/pair_leaf.py` computes them.
* `data/texts/<tree>.tar.xz`: the other files of `HX97P` as they are.

In most trees the imaginary parts of two unknowns are very small, and the text, in units of 2^-80, has cut their last bits, up to 26 of them. A few numbers of the inverse hang on these bits: they are
differences in which everything else cancels. The bits were found again from those numbers, for 448,077 leaves, and the tables hold them. In
41,510 leaves single numbers still come out otherwise, 25 a leaf on average; the tables hold what has to be added to them. The numbers that follow the 521 in the 13,643 leaves where the zeros cross are kept as they are.

The zeros, radii and scales were found by a search. The search is not needed here and is not part of this folder: Lean checks every leaf again, and wrong numbers would be refused.

## The same bytes on every machine

The numbers were first made with numpy, and their last digits depended on the processor: 1,037 of the files of leaves were made without AVX-512, 7,755 with it. Here every step of the matrix library is written out in single operations in double precision
(`program/small_inverse.py`: inverse and product of small matrices; `program/fit.py`: least squares on 25 fixed points), in both ways. The table says for each file which way it needs. So every
machine with ordinary double precision gives the same digits.

We made all 14,622 files with this folder and compared their SHA-256 with the published list: all are the same. That took some two and a half hours of one processor. Samples of every kind were made with
Python 3.10, 3.13 and 3.14, and on Debian 13 with nothing but its own Python: the same again.

## Compiling

`lean --threads=1 -DElab.async=false -o <file>.olean <file>.lean` with the files that a text imports on `LEAN_PATH`: first `D`, then `L`, then `K` and `Tree`. Lean 4.35.0. While Lean compiles such a file it reads only
the files that it imports and starts no other program.

## What does not repeat to the byte

Nothing known.
