# Exclusions over certificates of the far region

This folder writes the 49,056 Lean files whose names begin with `FARK.C.`; they belong to input 3. As texts they are 2.8 GB, here they are one small program and a table of 0.9 MB. The files read the certificates `FARZC`, which the folder `certificates-far-region` writes.

## What a file says

In the far region every solution of the equations is followed over small boxes of three real parameters; for each box a certificate in a module `FARZC.<cell>M<n>` encloses the six unknowns in polynomials of degree 8 with radii. A file of this folder excludes the solutions of up to 16 such certificates of one cell. For each of them it holds

| name in the file | what it is |
|---|---|
| `p<i>` | six pairs of polynomials of degree 4 (packed into one natural number each) with two radii: shorter enclosures of the same solution |
| `k<i>` | the test `killG .. = true`, evaluated by Lean's kernel: the polynomials `p<i>` contain those of the certificate, and on every part of the box, cut as the tree in the statement says, one of ten size tests holds. For trees with more than 24 parts the same in pieces (`q<i>_<j>`, `w<i>`) |

What the test means is proved once for all in the general modules of `FARK` (`certF_killG` in `FARK.KillG`). Take any solution that the certificate follows, or its partner of the other sign. If the ratio of its last mass to its first is a positive real number, then the last mass is in size at most 0.2528 times the sum of the sizes of the four masses of the block, and the energy of the block lies below its Hoelder bound (`HDP1.KL2.OK2`, `F2HD.SizeOKb`, `F2HD.HoldLt`). The 55 general modules are not written here; they go out as texts.

## How to call it

```
bash make.sh FARK.C.Bq579a1a01_c1L_pZ22000c0 OUT      # one file; OUT/FARZC/.. has to hold the certificates that it reads
bash make.sh @names.txt OUT                           # all files of a list
bash make.sh --all OUT 3 64                           # the share 3 of the 64 shares 0 to 63, to run many calls side by side
bash make.sh --sums OUT                               # writes nothing, prints the SHA-256 of every text
```

It needs Python 3.8 or later without further packages, and `zstd`. A file takes a few hundredths of a second, all together half an hour of one processor. If the text of a certificate is missing, the program names it and stops. For the two files in `samples/` the certificates that they read lie there too, so these two can be written without anything else.

## What the program computes

Everything but the table follows from the certificates by exact whole-number arithmetic: the polynomials of `p<i>` are the coefficients of the certificate's polynomials up to degree 4, in units of 2^-64, and the radius is the radius of the certificate plus the sizes of all higher coefficients. No floating-point number occurs, so the texts do not depend on the machine.

`data/rows.tsv.zst` has one line for each file: its name, the cell, and for each solution the certificate, the kind of equations, the chart, and the tree of cuts with the number of the test on each part (the head of `program/write.py` explains the letters). The trees were found by a search that tries the ten tests and halves the box where none holds; 282,201 of the 362,840 boxes need no cut. That search is not in this folder; Lean's kernel tests every tree.

## Same bytes

All 49,056 files were written with this program, out of certificates that the folder `certificates-far-region` had written, and compared with the published list of SHA-256 sums of the Lean texts: 49,056 are the same.

The head of each file names the program that wrote it first and its maker by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false -o X.olean X.lean`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
