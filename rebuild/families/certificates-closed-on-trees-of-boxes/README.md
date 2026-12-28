# Certificates closed on trees of boxes: searched again, written again

This folder writes 11,106 Lean files, all modules `RTKC..` but those of the library, those of the folder `checks-of-certificates-by-a-size-test` (`RTKC.AG`, `ND`, `NS`) and those of the folder `tilted-box-certificates` (`RTKC.KT`, most of `KG`). They are used in input 3.

## What a file says

A certificate is a box in three real parameters together with an enclosure, in whole numbers, of one class of solutions of the equations over that box. For some certificates two classes of solutions that lie close together are enclosed at once. The certificates stand in another package (`FLW494.KS`, and `FLW494.K` for two solutions); a file of this folder imports some of them and proves one theorem, `kw<i>` or `kp<i>`, for each: `InKW p S` for the set `S` of the certificate. `InKW p S` says that `S` and its sign partner lie in `HDFIN.KW p`, the set of the blocks at which every end of the class `p` with `r_K` in [1/20, 1] is excluded. The theorem has one premise, `hEq`: the ends of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove that.

The proof has two sides, `S` for the certificate and `N` for its sign partner. Each is a tree of smaller boxes; on every leaf a rule on masses or sizes decides, checked in whole numbers by Lean's kernel. For one solution a part of the box has its own record (centre, slopes and radii of an enclosure of the solution, as whole numbers); for two solutions both are tested on every box. `MAP.tsv` lists the kinds of files.

## How to call it

```
bash make.sh RTKC.C4.P0525_m_L190.M2 OUT    # one text; some seconds for each of its certificates
bash make.sh all OUT                         # every text whose certificates are there; all OUT 0 8 .. all OUT 7 8 share the work
```

It needs Python 3.8 or later without further packages, `zstd`, bash, gcc and g++. THE TEXTS OF THE CERTIFICATES HAVE TO BE THERE FIRST: `OUT/FLW494/KS/<name>/M<k>.lean` and `OUT/FLW494/K/..`, 21,185 files that the folder `root-certificates-in-three-parameters` writes (`INPUTS.tsv`, names in `names/certificates.txt.zst`); the program says the name of a missing one. For the samples they are in `data/sources`. 96 files need none: `RTKC.SJ`, `RTKC.ExnD` and two of `RTKC.KG` stand whole in the table.

## What the program does

1. It reads the numbers of a certificate out of its text and computes the polynomials of the unknowns by whole-number arithmetic (`program/certificates.py`, the same functions as in the folder `checks-of-certificates-by-a-size-test`).
2. A search program covers each side with boxes and prints one row (C++, `program/engines`: five editions of one program; `program/node_texts.py` holds their settings). It is built at its first use, some 25 seconds, into `OUT/.engines`, or into the folder that `NODE_ENGINES` names.
3. `program/writer` prints the rows as Lean definitions and theorems. The rest of a text (names, imports, closing theorems) stands in `data/frames`, packed blocks of texts in which a line `@@ <certificate> <class> <label> <search> <boxes a theorem>` (`@@2 ..` for two solutions, with the box of the cell) marks the place of the polynomials and trees; `data/blocks.tsv` names the first text of each block.

`make.sh` never writes a text with another checksum: the first 16 digits of every SHA-256 stand in the frames.

## What the digits depend on

The searches are ordinary double precision with fused operations; every x86 processor with AVX2 (since about 2013) runs them with the same results. Another version of the compiler would fuse other products, and a C library built without fused operations (the usual case; ours was built with them) gives other last digits in a few functions. So the programs are not compiled from their sources by `make.sh`: `program/engines/asm.tar.xz` holds the assembler text that g++ 15.2.0 (package g++-15 15.2.0-16ubuntu1 of Ubuntu 26.04) made of `program/engines/<name>` with the options in `program/engines.tsv`, and `program/engines/fixed_digits.c` holds the library functions in question, in four files beside it: `hypot`, `cabs`, `csqrt` and the product and quotient of complex numbers, written for this release from published formulas, `exp2` from Arm's Optimized Routines (MIT) and `cbrt` from the GNU C Library (LGPL-2.1-or-later); origin, licence and changes stand in their heads. The reader's gcc only assembles and links. The sources stand there for reading. Built from them with g++ 15.2.0, code and data of the five programs are those of the programs that made our files.

## How far this was tested

Every one of the 11,106 texts was written by `make.sh` of this folder, one call a file, and has the SHA-256 of the list. The search programs were those that the folder itself had built in a plain Debian 13 system without network (gcc 14.2), as a reader would; the run was on AMD processors (Debian 13, Python 3.13).

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The option field of the map has a question mark where the command line of the run is not certain; the texts set `Elab.async false` themselves. While Lean compiles such a file it reads no data file and starts no program.
