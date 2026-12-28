# Cells in the corner charts: one certified solution over a small box

70,413 Lean files `E3SQKP.TB_<chart><list>_<number>` (128 of them named `TD_..` or `TE_..`: thin cells at a face or an edge of a chart), written again byte for byte: every text has the SHA-256 of the list of the Lean sources. They stand in input 33, below the theorem `D3ASM1.LastThmR23`; the joined lists `T012JL.*` and the modules `Z1CELLS1.W.*` use them.

## What a file says

The equations of the relative equilibria are written in a scaled chart near a corner of the mass space: 11 or 12 polynomial equations in as many complex unknowns, with three real parameters. A *cell* is a box of the three parameters. A file holds the certificate of one cell:

* `pcs` the box, `cenSt` the centres of the unknowns as polynomials in the parameters (degree 6 or 8), `ySt` an approximate inverse of the Jacobian (polynomials of degree 3, ten times 4), `radN` and `rinN` outer and inner radii, all as integers;
* `check_row_rin` one test in integer arithmetic for the whole box at once (a parametric Krawczyk test), evaluated by the kernel;
* `tube` the conclusion: for all parameters of the box the equations have a solution in the discs around the centres, and only one;
* `loc` this solution lies in the smaller discs `rinN`.

Near a place where two or three solutions meet, they cannot be told apart by one disc each. There a file holds two or three solutions as ONE solution of a larger system (22 or 24 unknowns, 33 or 36 unknowns): the coefficients of the polynomial whose roots they are (`names/two.xz`, `names/three.xz`).

## How a text is made

    bash make.sh E3SQKP.TB_S1R1Rzw5ax_0000 OUT

`data/cells-00.jsonl.xz` to `cells-63.jsonl.xz` (cut by a checksum of the name) have one line a cell: name, chart, file of the equations, centre and half widths of the box, the start state in full double precision, the degrees of the certificate (`u`), the setting of the linear algebra (`s`), the form of the text (`f`). `program/make_cell.py` then runs four steps:

1. `numbers/` computes the certificate: the solution is followed from the start state to a set of nodes of the box, the centres are fitted to these values, the inverse of the Jacobian is approximated, everything is rounded to integers, and radii are taken with which the exact integer test passes (the test runs in C and has the same integers as the Lean functions). The field equations are the files in `equations/`.
2. `text/emit_lean1_v2dc_z.py` prints the parts data, K, R, T of the cell; `make_cell.py` puts them into one file.
3. `text/light_inplace_v3.py` (form 1 and 2) changes the proof of `check_row_rin` to a faster check on the same numbers; names and statements stay.
4. `text/tree_inplace_v1.py` (form 2) does the same with registers in a tree, for the large systems.

The same program writes the chart modules `E3SQKP.ChartSQ<chart>V1` (they are in the library).

Needed: python3 with numpy, a C compiler (once, for `numbers/pk2k_v3.c`; the shell script names the options, `-ffp-contract=off` matters), a processor with AVX2, and with AVX-512 for the same bytes in the settings `a` and `b`. Measured, one processor: 2 seconds and 0.2 GB for a file with one solution, 8 seconds and 2 GB for three solutions with 36 unknowns, 21 seconds and 4 GB for the largest certificates.

The folder needs no other files of the release: `make.sh` reads only what lies in it (`INPUTS.tsv` says `none`).

## What has to be the same for the same bytes

A start state fixes the solution, but the last digits of a certificate depend on the code path of the linear algebra library. The files were first made on three kinds of processors; the column `s` names the setting that gives the same digits on one machine:

| s | environment | files |
|---|---|---|
| a | `OPENBLAS_CORETYPE=SkylakeX` | 16,962 |
| b | `OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048` | 3,514 |
| d | `OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512`, numpy without AVX-512 | 49,937 |

`make_cell.py` sets them itself. All 70,413 files were made with it on one AMD processor (Zen 4), Python 3.14.4, numpy 2.5.3 with its own OpenBLAS, glibc 2.41, gcc 15.2, and compared with the list: all equal; samples of every kind also on a second one (Zen 5, glibc 2.43). With another version of numpy, or without AVX-512, the last digits can differ. The files of the setting `a` come out with other last digits, without a message, on Intel processors (tried on one: 11 of 11) and on processors whose second cache is not 1024 KB (tried with 512 KB: 5 of 5); the settings `b` and `d` gave the published bytes there too (10 of 10). `rebuild.py` compares every written file with its published sum and names those that differ. On a processor without AVX-512 the program leaves the routines for the files of the settings `a` and `b` to the processor, says so and ends with code 3; the text is written all the same (tried on a Zen 3). The text is then another certificate of the same cell with the same names and the same form of the theorems; Lean accepted all six such texts that were tried, and the finished files directly above them hold unchanged (8 of 8 tried, one of `Z1CELLS1.W.*` among them); a file that reads its numbers has to be checked again over it.

## Lean

Lean 4.35.0, options `--threads=1 -DElab.async=false`. A file reads nothing and starts nothing while it compiles. Memory 6 GB for one solution, 14 to 18 GB for two, 34 to 39 GB for three. Its imports are the chart, the kit of the test (`PK2.*`, `PKC.*`, `PKL.*`, `PKLF.*`, `PKLK.*`, `RegMhR1T.FastT1`) and `MixTMKitLok192V1`, all in the library.
