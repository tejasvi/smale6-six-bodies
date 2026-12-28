# Pairs of roots near a double root

This folder writes 68,207 Lean files (input 3) for 7,301 pairs of roots: modules `HCRF.*`, `HCSB.*` and `TPS?.*`. The other
282 files of these families are named in `texts.list` and go out as texts. A pair is a certificate for two roots that come close
together over a box in three parameters: polynomials with error bounds for a, b and H such that the two roots are a + b h' and
a - b h', with h'^2 = H. The data of the certificates stand in the modules `FLW494.K.*` (at a fold) and `W0AB.T0K.*` (at t = 0).

The last theorem of a pair is

    theorem kp0 (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) : RTHD1.InKW p (HDP1.certSet .. T (FLW494.Reg0 C L))

(at t = 0 for every region `Rg` in place of `FLW494.Reg0 C L`). In words: take the blocks that belong to the two roots of the
certificate at the points of its box that lie in the box `T` and in the region. All of them, and their partners with the other
sign, lie in the closed set `HDFIN.KW p` of the class `p` (`.two` or `.three`): the blocks at which every end of the class with
r_K in [1/20, 1] is excluded, the ends with equal cubes left aside. `hEq` says that no end with equal cubes is left either; other files
prove it.

## How the proof is made

The box is cut into pieces, for each sign (`S`, `N`) on its own. A piece is closed in one of three ways:

* both roots together (kind G): the box is cut further until a leaf excludes the masses for both roots, or a new, sharper
  certificate is found inside the old enclosures, or a tree in h' does it;
* two single roots (kind T): where the roots are far enough apart, h' is a polynomial, and each root has a tree of its own;
* where r and the mass of body 5 are both small (kind D): one leaf for both roots.

Pairs with a long box are first cut into parts, each with polynomials of its own that come from polynomials of degree 6 (or 5)
over the whole box. Every check is a theorem that Lean's kernel computes (`by decide +kernel`); the rest joins them.

## How this folder makes a file

`data/records/<group>.jsonl.zst` has one record a pair: the certificate, the parts with their polynomials, the pieces of the
box, for a piece with two single roots the numbers of the fit, all as whole numbers; and for every piece the setting of the
search. What is not stored are the trees and the new certificates, nearly all of the text. `program/pairs.py` runs the search
engine (`program/engines/`, C++) again for every piece with its setting and hands the results to the print program
(`program/print/`) that was used for the pair.

## How to call it

```
bash make.sh HCRF.A0100 OUT                    # all files of the pair that the module belongs to
PROCESSES=16 bash make.sh TPSB.C0024 OUT       # sixteen searches at a time (default 4)
bash make_many.sh NAMES OUT 64                 # many files at once: NAMES holds one module a line, every pair is written once
python3 -I program/pairs.py --check all 64     # every pair, 64 at a time, in a temporary place, compared with texts.sha256.tsv.zst
```

A pair takes from a second to some minutes of one core; the largest one (6.1 GB of text) takes two hours of one core and
35 GB for memory and temporary files together. The folder needs Python 3.12 or later without further packages, `gcc` and `g++`,
`zstd`, and a processor with AVX2 and FMA. The engines are built at the first call, in a folder for temporary files (`PAIRS_BIN`
names another one). Nothing is read outside this folder.

Python 3.10 and 3.11 are not enough: from 3.12 on, `sum` adds floating-point numbers with a correction, and the print programs
cut the files by such sums of weights. Of ten pairs drawn by lot, seven came out otherwise under 3.10 and 3.11 (`make.sh` says
so: "not the published ones", code 3); under 3.12 and 3.13 all ten came out right.

The temporary files of a pair take up to 6 GB, for the largest pairs more; `TMPDIR` names another folder for them. `make_many.sh`
and `--check` run several pairs at a time, each with its own temporary files. When the folder for temporary files is full, the pair
ends with `IndexError: list index out of range` and writes no text.

A line of NAMES that is no module of this folder is named on the error output ("no module that this folder writes: ...");
the other lines of `make_many.sh` are written as usual, and the call ends with code 3.

## What repeats

The search counts steps, not time. But the last digit of a floating-point number can decide where it cuts, and that digit depends on
the compiler and on the C library: with the C library of another system one certificate in four came out different. So
`program/engines/asm/` holds the output of the compiler that was used (GCC 15.2, `-march=x86-64-v3`; the sources are in `src/`), and
`fixed_digits.c` brings hypot, complex product, quotient and square root, cube root and 2^x with the digits of the C library
that was used (glibc 2.43). Two of its parts come from other projects, with their notices in the head: `exp2_arm.c` (Arm, MIT
licence) and `cube_root_glibc.c` (GNU C Library, LGPL 2.1 or later); the others were written for this release. `COMPILE=1` makes
`program/engines/build.sh` compile the sources with your own compiler instead; some certificates then come out different, and
`make.sh` says so.

Tested: every one of the 68,207 files was written by this folder in a bare Debian 13 (g++ 14.2, C library 2.41, Python 3.13), a system with
another compiler and another C library than the first runs, and every one has the listed sum.

The texts have the SHA-256 of the texts that were compiled (`texts.sha256.tsv.zst`: module, sum); their head comments name the
maker.

## Record

* `base`: name of the pair; `print`: print program and options; `g`, `t`: settings of the pieces of kind G and of the single roots,
  in the order of `S` (their meaning: `pair_setting` and `PASS` in `program/pairs.py`).
* `R.n` name of the certificate, `cls` class (1: `.two`, 2: `.three`), `kit` chart and number formats, `cell` region (six numbers
  over 2^80; zeros at t = 0), `pc`, `h` centre and half widths of its box, `cert` its polynomials.
* `R.p6`, `R.parts`: polynomials of degree 6 over the whole box, and the parts: own centre `pc2`, half widths `h2`, place `c`, `w`,
  `e` and box `lo`, `hi` in the old one, polynomials `cp`.
* `R.S`: the pieces for each part and sign: number, box `lo`, `hi` over 2^80, kind `k`; for kind T the fit `t` (line `lre`, `lim`,
  direction `dr`, `di`, bounds `m0`, `rho`, polynomials `cp` of both roots).
* `R.tail`: another last step (`program/print/tail_step.py`); `R.tags`, `R.doc`: heavy modules that were printed once more under
  another letter, and the comment line that stayed.
