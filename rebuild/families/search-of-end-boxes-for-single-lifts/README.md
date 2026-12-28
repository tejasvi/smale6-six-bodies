# End boxes for single lifts, found again by their search

This folder writes the 21,516 Lean modules `CLU5S.E.<stem>.d<i>` of input 3. As texts they are about 46 GB, 12 GB packed; here they are a search program and the numbers that it starts from.

## What such a file says

On some rows of the fold, five roots lie so close together that they are treated in one certificate. A single one of them (a "lift") can be split off when its position is known well enough. The data module `CLU5S.D.<stem>` holds for the datum `d<i>` a box in the three parameters (`d<i>_pc`, `d<i>_h`) and six polynomials with radii (`d<i>_p`). The set `CLU5S.tubS` consists of all blocks over this box whose six unknowns lie within the radii of the polynomials and solve the equations of the chart.

The module `CLU5S.E.<stem>.d<i>` proves the theorem

```
kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : InKW p (CLU5S.tubS ..)
```

`InKW p S` says that the set `S` and its image under the change of sign lie in `HDFIN.KW p`: the blocks at which every end of the class `p` of masses with `m4 / m0` between 1/20 and 1, apart from the case of equal cubes, is excluded. The premise `hEq` is that case; it is closed elsewhere. The proof has two sides (`bS`, `bN`). On each side a region in three coordinates is covered by tilted boxes, and each box is closed by one of a few tests. The covering was found by a search in floating point numbers; Lean checks it with exact enclosures. Nothing that the search says has to be believed.

These modules are used by `CLU5H`, `CLU5P`, `CLU5W`, `CLU5G`.

## How to call it

```
bash make.sh CLU5S.E.R733M77W.d0 OUT      # one file; most take 1 to 15 seconds, the longest some minutes
bash make.sh --list                       # the 21,516 names
```

It needs gcc and g++ with OpenMP (any version that knows AVX-512; tried: 14.2 and 15.2), Python 3.8 or later without further packages, and `zstd`, on an x86-64 processor with AVX2, for the files marked 4 with AVX-512. `make.sh` puts the search program together once, in the folder for temporary files. It reads nothing from outside this folder (`INPUTS.tsv`: none).

## Files

* `program/search/search.cpp` with its included files: the search. One line of input is one side of one datum; the result is one row of tokens a side.
* `program/search/search_v3.s.zst`, `search_v4.s.zst`: the same program as assembly text; `fixed_digits.c`: seven functions of the C library and of the compiler's own library with fixed last digits. It reads `same_digits.c` (hypot, cabs, csqrt) and `complex_steps.c` (product and quotient of complex numbers), written for this release, `exp2_arm.c` (exp2, by Arm Limited, MIT license) and `cube_root_glibc.c` (cbrt, from the GNU C Library, LGPL-2.1-or-later); the notices stand in the files.
* `program/lines.py`: the two input lines of a datum out of the text of its data module.
* `program/text/write_text.py` with three helpers: the rows as Lean text.
* `data/tubes/`: the texts of the data modules `CLU5S.D.*` (776 stems; two of them stand in numbered parts). They are modules of the proof themselves.
* `data/classes.txt`: row of the fold and class of masses (1: two equal masses in the core, 2: the other class).
* `data/charts.txt`: the charts that the search knows.
* `data/names.zst`: name of the module, and 4 or 3: whether our file was found on a processor with AVX-512 (4) or without it (3).

## Same bytes

The search computes in double precision, and its last digits depend on the compiler, on the C library and on the instructions of the processor; another last digit may cut a box in another way. So `make.sh` does not compile `search.cpp`: it assembles `search_v4.s.zst` or `search_v3.s.zst`, the assembly text that g++ 15.2.0 made of `search.cpp` for processors with and without AVX-512, and it links `fixed_digits.c`, which holds the seven functions whose last digit is not the same in all libraries. Then the reader's compiler and libraries change nothing, and with the version named in `data/names.zst` the result is our file, byte for byte. All 21,516 files were written by this folder and compared with the published list of SHA-256 sums of the Lean texts for the shorter closing text: every one is the same. This was done under Debian 13 (C library 2.41) on AMD processors with AVX-512, each file with its version 4 or 3 out of `data/names.zst`, so that number is right for every file. On a processor without AVX-512 the files marked 4 may come out with other boxes; the theorem is the same: Lean accepted all three such files that were tried, written on an AMD processor without AVX-512, and the finished files directly above them hold unchanged (3 of 3).

The heads of the files name the program that wrote them first. This short name has no other meaning; it stays because Lean keeps such a head inside the compiled file.

## Versions

The assembly texts: g++ 15.2.0 with `-O2 -march=x86-64-v4` or `-march=x86-64-v3`, `-DNDR=384 -std=c++17 -fopenmp`, C library 2.43; the options of the search stand in `make.sh`. Lean 4.35.0, Mathlib at commit 56a005855ea1; compiled with `--threads=1 -DElab.async=false`. What Lean reads while it compiles such a file: only its imports. A file takes between half a minute and ten minutes and up to 20 GB of memory.
