# Boxes with all sheets of solutions as trees of tiles

This folder writes 84,292 Lean files, all modules of three packages: `HXLC_..` (70,933), `HXLH_..` (6,703) and `HXLD_..` (6,656). They belong to 6,665 boxes and are used in input 35.

## What the files say

A box is a rectangle `a2 <= x2 <= b2`, `a3 <= x3 <= b3` in two real parameters. Over it a system of polynomial equations in seven complex unknowns has 368 solutions. A solution that is followed over the whole box is called a sheet; two sheets that are mirror images of each other are treated together (a paired sheet). For every sheet the box is halved again and again until each piece, a tile, passes one test.

| file | number | content |
|---|---|---|
| `HXLC_<box>_S000`, `S001`, .. | 64,268 | 32 or 64 tiles each. `t<k>` holds the numbers of a tile: its middle and half widths, a cubic centre for the seven unknowns, an approximate inverse and a radius. `t<k>_ok : checkTileHybR3 t<k> = true` is a test in two halves. First: for every parameter value of the tile the tube round the centre contains exactly one solution. Second, by the kind of the sheet (`killKind`): this solution violates a sign or size that a kite must have, or it is a solution in closed form (all bodies on a line, or a real kite), or it is its own mirror image. `t<k>_nz : checkD0D1Nz t<k> = true` (paired sheets only) says that the two quantities `d0` and `d1` are not zero on the tube, so that the mirror image can be treated along with it |
| `HXLC_<box>_Tree` | 6,665 | for every sheet the tree of its tiles, with three theorems: the tiles fill the box, all of them have passed the test, and the tubes of neighbours fit together along their common edges. `all_reg_ok` and `all_sym_ok` say this for the lists `regSheets` (single sheets) and `symSheets` (paired sheets) |
| `HXLH_<box>` | 6,703 | the box is cut into 2, 4 or 8 strips; for each strip seven tests, each a tree of small pieces (`cert_ok`); the common bound for all solutions in the `HXLD` file follows from them. The file of the box `r5k03` is cut into 47 further files `_c00` .. `_c46`, in which every small piece has a theorem of its own |
| `HXLD_<box>` | 6,656 | `cell_hR`: a common bound for all solutions over the box. `cell_of_seam`: if at one point of the box every solution lies in one of the tubes, then for every kite solution over the box that is in scope and has the cap condition (`KiteSol.InScope`, `CapHolds`) the unknowns `W2` and `W3` are real |

All numbers are integers over 2^80 and every test is computed by Lean's kernel (`by decide +kernel`). So nothing here has to be believed: a wrong number would make Lean refuse the file.

In 3,632 of the boxes some sheets are left out on purpose, because other files treat them (pairs of solutions that come close to each other). Their roots stand in column 11 of the table of the boxes, and the `HXLD` file names the tubes that take their place.

## How to call it

```
bash make.sh HXLC_cAk00aaa_Tree OUT        # all HXLC files of the box cAk00aaa
bash make.sh HXLC_cAk00aaa_Tree OUT 32     # the same with 32 processes (usual: 8)
bash make.sh HXLH_cAk00aaa OUT
bash make.sh HXLD_cAk00aaa OUT
```

It needs Python 3 with `numpy` 2.5.3 and `python-flint`, and a C compiler `cc` (see below); `HXLD` needs only Python. The `HXLC` files of a usual box (200 to 300 tiles, 4 to 9 files) take 15 to 30 seconds of one processor; the 58 largest boxes (more than 5,000 tiles, up to 590 files) take up to an hour of processor time, so give them more processes. An `HXLH` file takes .2 seconds, `r5k03` some minutes. If the file of the wanted module is there already, nothing is done.

## Where the numbers come from

* `data/boxes.tsv`: one line a box: name, `a2`, `b2`, `a3`, `b3`, greatest depth of a tree, greatest number of tiles of a sheet, tiles in a file, form of the tree file, kernel (see below), roots of the sheets that are left out.
* `data/seeds.jsonl`: the solutions at the centres of 64 cells of a grid. `data/fibres.jsonl`: the solutions at 93 further parameter points. The program takes the nearest of these points and follows its solutions on a path through complex parameters to the centre of the box; eight solutions have a closed form.
* Then every sheet is cut into tiles, and the numbers of a tile are computed in double precision; where that is not good enough, with 60 digits.
* The tree file has two forms with the same statements. In the second one every step of the edge test is a theorem of its own for sheets with more than 16 tiles.
* `data/strips.tsv`: for `HXLH` the number of strips, the kernel, the greatest depth and size of a test.
* `data/last/HXLD.xz`: the `HXLD` files are 26 different texts with places for names and numbers, and a table of what stands in these places.

## Which processor and which C library

The texts come out byte for byte only if two things agree with the first run, and with numpy 2.5.3 (with numpy 2.2.6 four of four files tried had other last digits).

(1) The linear algebra library OpenBLAS (inside numpy) has to use the same kernel. The tables say which one, and the program sets it before numpy is loaded:

| word | setting | first run on |
|---|---|---|
| `avx2` | `OPENBLAS_CORETYPE=Haswell`, `OPENBLAS_L2_SIZE=512` | processors without AVX-512 |
| `zen4` | `OPENBLAS_CORETYPE=SkylakeX`, `OPENBLAS_L2_SIZE=1024` | AMD processors with AVX-512 |

(2) The absolute value and the square root of a complex number end on another digit now and then, depending on how the C library was built. The first run had glibc 2.43 built for processors with fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form); ordinary systems give the other digit, whatever the version of the library. So `make.sh` compiles the small file `program/same_digits_v2.c`, which was written for this release from published formulas, and lays it in front of Python (`LD_PRELOAD`); with it every system gives the digits of the first run.

So the 2,569 boxes with the word `zen4` come out byte for byte only on a processor with AVX-512, from AMD or Intel, the other 4,096 on any processor with AVX2 and fused multiply-add. If a condition is missing (no AVX-512 for a box with the word `zen4`, no C compiler, another numpy), the program writes the files all the same, says so in one sentence and ends with code 3: the last digits then differ from the published sums. Sixteen boxes with the word `zen4` were tried on a processor without AVX-512: the same files, the same theorems with the same statements, other last digits in the numbers of the tiles. Lean decides about the numbers: it accepted all four such files that were tried (three `HXLC`, one `HXLH`), and the finished files directly above them hold unchanged (5 of 5 tried).

Tested on an AMD and an Intel processor with AVX-512 and on an AMD processor without it, with glibc 2.43, Python 3.14.4, numpy 2.5.3 and python-flint 0.9.0, and on a plain Debian 13 (glibc 2.41, Python 3.13.5, numpy 2.5.3) with the C file in front.

## Neutral head

In one stored comment at the top of the `HXLH` and `HXLD` files (and one more in `HXLD`) an inner word was taken out; the number of lines stays. With the old line every text has the SHA-256 of the list of the Lean sources (all 13,311 were written and compared). `data/new_sums.tsv` gives for each of them the published SHA-256 and the one of the text as this folder writes it. The compiled files differ from the first ones only in this comment. The `HXLC` files, `HXLH_r5k03` and its 47 pieces are unchanged.

## Compared

All 84,292 files were written with this program and compared: every one has the published SHA-256, the `HXLH` and `HXLD` files with the old comment put back (see above). All 6,665 boxes were written on AMD processors, 1,284 of them on two or more machines; 100 of these were also written on an Intel processor.

## What the program reads from outside

Nothing: `make.sh` reads only this folder (`INPUTS.tsv`: none).

## What Lean reads while it compiles such a file

Only the imported modules: the kits `HpureTM5R3_v2`, `HpureHRParDefs_v1`, `HpureHRParSound_v1`, `HpureFaceABridge_v2` and what they import (library), the other files of the same box, and for some `HXLD` files the modules of the extra tubes that they name.
