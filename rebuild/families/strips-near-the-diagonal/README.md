# Strips near the diagonal

A program with one table. It writes 261,071 Lean files `HRPar_<strip>_<part>`, the same bytes as the files of the proof.

## What the files say

The system `F7` has seven polynomial equations in seven complex unknowns and two real parameters `x2 < x3`. The proof needs a bound that holds for all complex solutions over a whole piece of parameters. The ways in which solutions could go to infinity are sorted into seven types (one of them stands for its mirror form too). Each type has limit equations, and each of the seven predicates `NoT8A`, `NoT8B`, `NoDP7`, `NoE5`, `NoE1`, `NoE2`, `NoE3` says that at one pair `x2, x3` these limit equations have no solution. If all seven hold at every pair of a rectangle whose `x2` interval lies below its `x3` interval, then one constant bounds all complex solutions over the rectangle (`hpure_hR_of_all7`).

A strip is a parallelogram: `x2 = x` with `x0 <= x <= x1`, `x3 = x + t` with `t0 <= t <= t1`, the four numbers whole multiples of 2^-80, `t0 > 0`. Near the diagonal `x2 = x3` such strips need far fewer boxes than rectangles in `x2, x3`.

* `HRPar_<strip>_<type>_s<k>`, type `t8a t8b dp7 e5 e1 e2 e3`: one or more trees `tr_<i>`, each a cover of a part of the strip by boxes, and the theorem `tr_<i>_ok`: the boxes of the tree fill that part, and on every box the test for this type holds. The test is a calculation in whole numbers (polynomials of degree 2, for `e3` of degree 3, in the two parameters with error bounds); Lean's kernel does it (`decide +kernel`).
* `HRPar_<strip>_Band`: puts the trees of each type together to one tree for the whole strip (`<type>_ok`), and with all seven types gives the certificate of the strip (`cert_ok : checkParBandHR cert = true`). `HRPar_<strip>_Band6`: the same for six types, without `e5` (`checkParBandHR6`).
* From `cert_ok` the theorem `checkParBandHR_all7` gives all seven predicates at every point `(x, x + t)` of the strip. That step is not in these files; it stands in `HpureHRParSound_v1`.

32,384 strips; 1,634 of them have the trees of some types only.

## The table

`data/strips.tsv`, one line a strip: name; `x0 x1 t0 t1` times 2^80; the types; the form of the text; three numbers that steer the cutting (how a box that touches `x2 = 0` is cut, greatest depth, greatest number of cuts); the form of a constant matrix (`H` or `S`, see below); the files. The boxes themselves and all other numbers are found by the program.

Forms, only the wording differs: `A` seven types and the certificate; `N` as `A` with `noncomputable def`; `M` as `A` with `noncomputable def` for the trees and `def` for their leaves; `C` as `A` with at most four leaves of `e3` in one file, not six; `B` six types, `Band6`; `S` some types, no certificate; `T` as `S` with one more empty line.

## The program

`program/strips.py`. For a box it finds floating point witnesses (inverses, square and cube roots, for `e3` the five roots of an equation of degree five, each as a polynomial in the two parameters), rounds them to multiples of 2^-80 and does the same test in whole numbers that Lean does. A box that fails is halved. The witnesses prove themselves: a wrong one is refused by Lean.

    bash make.sh HRPar_AM1b12c0r01aaas0_Band out
    bash make.sh --all out 24
    bash make.sh --names

One strip takes a tenth of a second to a few seconds; all 32,384 take some two processor hours (eleven minutes with 24 processes) and 3.3 GB. Nothing outside this folder is read (`INPUTS.tsv`: none). To compile the files Lean needs `HpureHRParDefs_v1`, for `Band6` also `ZSHR6V1`; it reads no data file and starts no other program.

## Same bytes

Needed: Linux on an x86-64 processor with AVX2 and FMA (AVX-512 is not needed), Python 3 with numpy 2.5.3, a C compiler. Nothing has to be set for numpy's library. Two things decide the last digits, and the folder takes care of both:

* a constant matrix for `e3`, the pseudo-inverse of a 16 x 10 matrix, with which a polynomial is laid through 16 points. numpy computes it with other last digits on processors with AVX-512 than on processors without, and the strips were made on both kinds: 31,002 are marked `H`, 1,382 `S`. Both forms of the matrix stand in the program and the table says which one a strip wants. The other results of numpy (products with this matrix, the five roots) have the same digits on both kinds;
* `hypot` of the C library: the files were made with glibc 2.43, older ones round some results the other way. `program/same_digits.c` gives the digits of glibc 2.43 for the three functions in question (written for this release from published formulas, no foreign code); `make.sh` compiles it (one second, with `cc`, `gcc`, `clang` or Lean's own `leanc`) and lays it in front.

If one of them cannot be had, `make.sh` says so in one sentence and writes nothing.

Tested: every one of the 261,071 files has the SHA-256 of the list, made by this folder's `make.sh --all` with Python 3.13.5 and numpy 2.5.3 on Debian 13 (glibc 2.41) and an AMD processor with AVX-512 (Zen 4), nine minutes with 40 processes. With numpy's routines for processors without AVX-512 (its library set to them, its own AVX-512 parts switched off) all strips marked `S` and every tenth of the others, 4,483 strips with 37,081 files: the same bytes. On an Intel processor (Sapphire Rapids) 952 strips, 8,802 files, among them all strips of the rare forms, both ways: the same bytes. Without `same_digits.c` only 13 of these 952 strips come out the same.
