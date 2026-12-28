# Records with expansions, where two bodies are close

This folder writes 40,248 Lean files, byte for byte: the files of the packages `NPTS1`, `NPTS2`, `NPTS3` and `NPTS3P`, except 63 that stand in the library. They are used in inputs 24 to 27. `MAP.tsv` says which kinds of files these are and what a file of each kind states.

## What the files say

Two of the bodies are close together. After scaling the parameters are the direction and the size of the small distance and the ratio of the masses; some boxes reach down to the distance zero. The configuration belongs to a pair `(u2, u3)` of complex numbers, a root of two equations with four solutions, two of which are called near (`N1`, `N2`) and two far (`Fp`, `Fm`). Once the root is chosen, seven more unknown complex numbers solve seven equations, and the library knows that these have at most 120 solutions. The files of one box prove: **no configuration has its parameters in the box and its pair of numbers on this root**.

* `B000`, `B001`, .. (in `NPTS3P` `B0` to `B5`) hold the **records**, ten or twenty a file, 277,038 in all. A record encloses one of the 120 solutions over the box: a polynomial of order three in the three parameters, an approximate inverse of the derivative of the equations and its slopes, and 14 radii, all as whole numbers. The kernel computes with whole numbers (`decide +kernel`) that the enclosure holds exactly one solution, that this solution lies in a stated rectangle, and that the expressions named in the test are positive on it; one of them (`KILL`) cannot be positive for a configuration.
* `Piece` shows that the 120 records of a box lie apart, so they hold all solutions, and joins them: `piece : PieceC ..`.
* `Keys`, `KeysT`, `KeysI` hold the scaled equations that the records of one group of boxes use, `UD`, `UB` and `UBM` the tubes of the root over a box or a tile, `T2YV1` a lemma for one more expression of the last kind.

## How to call it

```
bash make.sh NPTS3P.PR7HN1W102.P2106.B4 OUT           # one file
bash make.sh --all OUT 16                             # all files, 16 processes
bash make.sh --names                                  # the names of all files
python3 program/write.py OUT --package NPTS1 8        # a whole package, 8 processes
python3 program/write.py --check SUMS.tsv 64          # writes nothing, compares SHA-256 sums (module TAB sum)
```

One file takes half a second; within a long list a file with records takes some hundredths of a second. All files together are 27 GB.

It needs Python 3.11 or later with numpy, and a C compiler (`cc`, or its name in `CC`) for one small file; or a library compiled before, its path in `SERIES_LIB`. It reads nothing outside this folder.

## What stands in the tables

A text consists of a frame and of the numbers of its records. The frame is the text with a mark in the place of every number of a record; long lines that occur in many files stand once in `data/lines.xz`. For each record the tables keep the root at the centre of its box (14 double numbers), the 14 radii, 14 small numbers (the half-widths of its rectangle minus the plain formula `half_widths` in `program/forms.py`), and 14 more bounds.

`data/<package>.xz` is a chain of blocks of up to 1,500 files; `data/index.json` names for each block its first module, its place, the sizes of its seven parts and the number of its files. Each part is an xz stream of its own (`xz -dc` opens the whole file): names, forms and lengths; frames; roots; radii; small numbers; bounds; corrections (none was needed here). The numbers are stored as planes of bytes, see `block` in `program/write.py`.

**Everything else in a record is computed** from the equations of its chart (the list `FL` in the frame, or by the name `kfR` in `data/equations.json.xz`), from its box and from the root (`program/branch.py`): the slopes, the Taylor coefficients by Newton's method on truncated polynomials, the inverse matrix, and its slopes by centred differences; the arithmetic itself is in `program/series.c` (with `fused_exact.h`). `program/forms.py` puts the numbers into the frame in the written form of the file. The files that hold no record are frames without marks: they are stored as they are.

## Same bytes

The numbers were found in double precision, with the matrix routines of a numerical library whose last digits depend on the kind of processor. A letter in the tables says which kind a record was made with: `S`, with AVX-512 (192,142 records), or `H`, with AVX2 only (84,896 records); 145 files hold records of both. `program/series.c` writes out the steps of both kinds one by one, with fused products only where the library had them, so **every processor gives the same bytes**. numpy is used only for exact steps on whole tables (rounding, shifting, sorting into place).

**Checked.** All files were written out of this folder alone and compared with their SHA-256 sums: 40,248 of 40,248 are the same. 13,117 of them were written once more with `series.c` compiled for a processor without fused products (that step in software): all the same.

The tables themselves were taken out of the texts: every text was taken apart, put together again out of its row, and compared byte for byte before its row was kept. The first makers' programs searched the roots by following them from known solutions; this folder does not repeat the search, it keeps its result.

## What does not repeat to the byte

`NPTS1.T2YV1` has a head comment without a working note that stood there; Lean keeps such a head, so its compiled file has other bytes too. `data/new_sums.tsv` has the SHA-256 of the text of this folder and of the text as it was compiled. All other texts have the sum of the list of the Lean sources.

The heads of the files name the programs that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Versions

Tried with Python 3.14.4 and numpy 2.5.3; the program needs Python 3.11 or later. Lean 4.35.0, Mathlib at commit 56a005855ea1.
