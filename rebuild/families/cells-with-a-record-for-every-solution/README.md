# Cells over three parameters with a record for every solution

This folder writes 1,219,002 Lean files, byte for byte: all files whose names begin with `NPRL`, except `NPRLF..` (other folders) and 469 files that stand in the library. They are used in inputs 24 to 27. `MAP.tsv` and the lists in `names/` say which files these are and of which kind.

## What the files say

A configuration in this part of the space of masses and shapes (a point `p` of the chart `LeadCoreS` or `LeadCoreSU`: masses `m1`, `m2`, `m3` of one group with sum 1, a number `t > 0`, and signs) belongs to three real parameters, two mass numbers `w`, `q` and one of `T`, `t` or `s`, and to a pair `(u2, u3)` of complex numbers. The pair solves two equations (`eqA`, `eqB`) that have four solutions for given masses: two near ones (`N1`, `N2`) and two far ones (`Fp`, `Fm`). We call them the four roots. Once a root is chosen, seven more unknown complex numbers solve seven equations, and the library knows that these have at most 120 solutions. The files of one cell prove a `PieceC`: **no configuration has its parameters in the cell and its pair `(u2, u3)` in the given set around that root**. The letters `PM`, `MP`, `MM` in the names are the signs of two of the masses.

* `UD` holds a tube around the root over the cell, in which the root is unique.
* `L0`, `L1`, .. (light form), `B0`, `B1`, .. (lists of whole numbers) and `R0`, `R1`, .. (packed decimal numbers) hold the **records**, up to 60 a file, 16,387,938 in all. A record encloses one of the 120 solutions over a box of parameters: a polynomial of the parameters (order three, in `R` order one), an approximate inverse of the derivative of the equations and its slopes, and 14 radii. The kernel computes with whole numbers (`decide +kernel`) that the enclosure holds exactly one solution, and that the expressions named in the test are positive on it; one of them (`kill`) cannot be positive for a configuration.
* `LU` holds the boxes and the expressions for the root that the light files of a cell share.
* `Piece` shows that the records of a cell lie apart, so they hold all solutions, and joins them: `piece : PieceC ..`.
* The remaining files are the owners and routes: which cells cover a leaf of the partition of the whole region (`own`, `route : RouteG ..`; names with `RT`, `RR`, `RO` or `B0001L000001`), and parts of the largest pieces (`NPRLMPF1P`).

The files read nothing but their imports while Lean compiles them. This folder needs no other folder (`INPUTS.tsv`: none).

## How to call it

```
bash make.sh NPRLMM2.TMN1.B0344r.L0 OUT                                    # one file
python3 program/write.py OUT --package NPRLC5Q 8                            # a whole package, 8 processes
python3 program/write.py OUT --list NAMES.txt 8                             # the modules named in a file
python3 program/write.py --check SUMS.tsv 64                                # writes nothing, compares SHA-256 sums (module TAB sum)
```

A file with records takes one to two seconds alone and four hundredths of a second within a long list, a file without records a few thousandths of a second; all files take some nine processor hours.

## What stands in the tables

A text consists of a frame and of the numbers of its records. The frame is the text with a mark in the place of every number of a record; long lines that occur in many files stand once in `data/lines.xz`. For each record the tables keep the root at the centre of its box (14 double numbers), the 14 radii, 14 small numbers (the half-widths of its rectangle minus the plain formula `half_widths` in `program/forms.py`), for the list form 14 more bounds, and a short list of corrections, mostly empty.

`data/<package>.xz` is a chain of blocks of up to 1,500 files, `data/index.json` names for each block its first module, its place, the sizes of its seven parts and the number of its files. Each part is an xz stream of its own (`xz -dc` opens the whole file): names, forms and lengths; frames; roots; radii; small numbers; bounds; corrections. The numbers are stored as planes of bytes, see `block` in `program/write.py`.

**Everything else in a record is computed** from the equations of its chart (`data/equations.json.xz`, or the list `FL` in the frame itself), from its box and from the root (`program/branch.py`): the slopes, the Taylor coefficients by Newton's method on truncated polynomials, the inverse matrix, and its slopes by centred differences; the arithmetic itself is in `program/series.c` (with `fused_exact.h`). `program/forms.py` puts the numbers into the frame in the written form of the file.

Corrections are needed where a part of the root is so small that its last bits are lost in the text: 19,607 files have some, 10.6 million numbers in all.

## Same bytes

The numbers are found in double precision, and our files were made with the matrix routines of a numerical library whose last digits depend on the kind of processor. Each file carries a letter: `S`, made on processors with AVX-512 (468,665 files), or `H`, made on processors with AVX2 only (282,380 files); the others hold no records. `program/series.c` writes out the steps of both kinds one by one, with fused products only where the library had them, so **every processor gives the same bytes**. numpy is used only for exact steps on whole tables (rounding, shifting, sorting into place).

**Checked.** All files were written out of this folder alone and compared with their SHA-256 sums (`write.py --check`, 118 processes, six and a half minutes, nine processor hours): 1,219,471 of 1,219,471 are the same, the 469 files of the library with them. 19,203 files drawn from all packages were written once more with `series.c` compiled for a processor without fused products (that step in software): all the same. An earlier program with numpy's own matrix routines gave the same 1,219,471 files.

The tables themselves were taken out of the texts: every text was taken apart, put together again out of its row, and compared byte for byte before its row was kept. The first makers' programs searched the roots by following them from known solutions; this folder does not repeat the search, it keeps its result.

The heads of the files name the programs that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file. 386 files have a comment line, or two, in another wording (neutral head), nothing else changed: 38 in the head that Lean keeps (`names/changed-heads.xz`; 78 more stand in the library), 270 in a plain comment that Lean does not keep. `data/new_sums.tsv` gives for each the sum of the text of this folder and of the text as first written.

## Versions

Python 3.14.4 and numpy 2.5.3 on AMD processors with AVX-512 (Zen 4), glibc 2.41. The program needs Python 3.11 or later, numpy and a C compiler (`cc`, or its name in `CC`; or a compiled library, see `library` in `program/branch.py`). Nothing is read outside of this folder.
