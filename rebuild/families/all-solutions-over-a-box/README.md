# All solutions over a box: cells with the signs plus and minus

This folder writes 222,303 Lean files: the modules whose names begin with `NPAPM1.`, `NPAPMC1.`, `NPAPMC1C.`, `NPAPMCT.`, `NPAPMCL.` and `NPPC1.c5x.`, except 19 that belong to the library. They are used in the inputs 24 to 27, below the module `G1NPA.TOP.UAV1`.

## What the files say

The core equations with the sign labels (1, -1) are seven polynomial equations in seven complex unknowns. They depend on three real parameters `w`, `q`, `t`, and over a point of the parameters they have at most 120 solutions, counted with multiplicity. A **cell** is a box in `(w, q, t)`, one of two slots (`N1`, `N2`), and a tube around a pair of numbers `(u2, u3)`. For each cell there is one theorem `piece`, of type `RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)` (defined in the module `RGK1.D3E2GenV1`): **no point of the core equations over the box has its pair in the tube.**

The proof lists 120 solutions over the box. Each lies in stated rectangles for every parameter point of the box, and a strict sign over the whole box excludes it. The 120 lie apart from each other (two that meet are counted twice), so there is no further solution.

| file | content |
|---|---|
| `<cell>.UD` | the tube of the pair, and the proof that the equation of the pair has at most one zero in it |
| `<cell>.B0` to `B5` | older form: 20 solutions a file, each with its record and its tests |
| `<cell>.LU`, `L0` to `L4` | light form: the parameter boxes, then 24 solutions a file, one test on packed integers each |
| `<cell>.R<i>`, `R<i>H` | solution number `i` where the short record fails: its record out of a certificate over the whole box |
| `<cell>.W2..` | two solutions that meet inside the box, taken together as one entry of weight two |
| `<cell>.Piece` | everything put together: `piece` |
| `NPAPMC1C.<cell>_..`, `NPAPMC1C.W2_<cell>_..` | the certificates over the whole box and what follows from them |
| `NPAPMC1C.Ch<kind>..` | the equations of one kind of solution as a program with its derivative, shared by all cells |
| `NPAPMCT.<cell>.*`, `NPAPMCL.L<cell>..` | the same for cells in which one kind of solution is written with inverted unknowns |
| `NPPC1.c5x.<cell>.*` | the same for cells beside one curve on which two solutions meet |
| `NPAPM1.<group>.<cell>.*` | the same, older form, for cells farther from the corner of the parameters: `UD`, `B0` to `B5`, `Piece` |

## How to call it

```
bash make.sh NPAPMC1.K57i1_N2_t00_w8q1_2_0_c3.Piece OUT       # all files of this cell
python3 program/make_cell.py MODULE OUT --jobs 4 --keep       # the same; keeps the records in OUT/.work-<number>
bash make_many.sh NAMES OUT 64                                # every module named in the file NAMES, one a line, 64 cells at a time
```

**For many files take `make_many.sh`:** each call of `make.sh` computes a whole cell, `make_many.sh` computes each cell once. Files that are there already stay as they are, so a run that was cut goes on where it stopped; a finished file is renamed into place. Without the third word it takes one cell a processor, as far as the free memory goes. All 19,289 cells together take about 300 to 700 processor hours.

The program also writes 3,315 files that are not in the list of the release, and nothing uses them: for the 200 cells of the form `li` the older form of the same cell (eight files each), and beside each of the 1,407 certificates `.._PR<i>` and of the 308 certificates `W2_..` a file with the ending `H`. Ten files of the library come out as well, with the same text as there.

It needs Python 3.12 or later with numpy 2.5.3, bash, awk, and a C compiler for x86-64. Five small helpers in C are compiled at each call: three with exact integer arithmetic, and `same_digits.c` and `same_linear.c` (see below). Where there is no compiler, the variable `CELL_LIB` may name a folder that holds them compiled, each as `<name>.so`. Nothing is read outside this folder, no file of another family is needed (`INPUTS.tsv`: none). A cell takes one to two minutes of one processor, less time with `--jobs`, and up to about 300 MB of memory a process.

## Where the numbers come from

`data/cells.tsv` holds one line a cell: form, processor kind, box, slot, table of start values, in the form `w6` the pairs of weight two, and the first part of the module names. `data/start-a` and `data/start-b` hold the 120 solutions at grid points of `(w, q, t)`; they were found once by following known solutions along paths. `data/start-c` holds them at one point for each of eight regions; the cells that name such a table start from it directly. `data/gen_NR_PM_K.json` holds the equations and the sign conditions as expression trees.

For one cell the program follows the 120 solutions from the nearest grid point to the centre of the box, fits a centre of degree three in the three parameters, takes an approximate inverse, rounds both to integers in units of 2^-80 and runs in integers the same test that Lean makes. A solution whose record fails gets a certificate over the whole box; where two solutions come close to each other, one certificate for both. Lean checks every number again: a wrong number would be refused.

The forms: `b` with three signs for the cells `NPAPM1`: the writer (`c` centre of degree three, `s` shifted centre, `m` squared test for the distance of solutions, `u` tube of order four, `x` and `y` the same with a ratio test), `N` or `I` (one kind of solution with inverted unknowns), and how far the proofs were rewritten in a faster form (`0` to `3`); `a3`, `a4`, `a5` older form; `ai` older form with inverted unknowns, `li` its light form; `l1`, `l2` light form; `c1`, `c2`, `c3`, `c5` light form with certificates (`c5` also for two close solutions); `w6` with entries of weight two.

## Same bytes

Every one of the 222,303 files was made again with this program and compared: each has the published SHA-256. This was done on AMD processors with AVX-512, 54,958 of the files on a plain Debian 13 as a reader has it (its own Python 3.13.5, gcc 14.2 and glibc 2.41, numpy 2.5.3 from the public wheel, nothing else), the others with Python 3.14.4 and the C library with which the texts were made (see below).

The way for other processors was added after that and tried with 496 cells: two of every form on every kind of processor, once on an AMD processor without AVX-512 and once on an Intel processor with AVX-512, and 260 more by lot. Every file that they wrote (8,006 comparisons) has the published SHA-256.

The last digits of floating-point results in numpy and OpenBLAS depend on the processor, on the size of its second cache, on the Python and on the C library. So each cell carries the kind of processor on which it was first written: `512` (AMD with AVX-512), `512i` (Intel with AVX-512) or `256` (AVX2 only), and the program brings back the digits of that kind on any x86-64 processor with AVX2 and fused multiply-add:

- On a processor with AVX-512 it sets the switches of OpenBLAS and numpy; `make_cell.py` names them.
- On a processor without AVX-512, and on an Intel processor for the certificates of kind `512`, the programs run inside `same_linear.py`: numpy's linear algebra, its products of matrices and its powers of arrays are replaced by fixed steps in plain C (`same_linear.c`; the order of its steps is that of OpenBLAS, licence in `program/LICENSE_OpenBLAS.txt`), and the constant matrices of the certificates come out of `data/fit_matrices.txt.xz`. The last digits of the start values (`data/start_digits.txt.xz`) and one angle for each pair of close solutions (`data/angles.txt`) were recorded on processors with AVX-512; the program puts them in.
- The texts were made with glibc 2.43 as built for x86-64-v3 processors (Ubuntu 26.04, architecture amd64v3). The usual builds for all x86-64 processors, of this version and of older ones, give other last digits for the absolute value and the square root of a complex number. `same_digits.c` (written for this release out of published formulas) gives the digits of the first and is laid in front of every step (`LD_PRELOAD`); the program stops when it has no effect. Before Python 3.14 `sum()` adds complex numbers without a correction; `csum` in `npa_utube_v1.py` adds them as Python 3.14 does.

The version of numpy has to be 2.5.3, with its own OpenBLAS.

Should a processor give other digits all the same: the program makes the same exact tests as Lean, and Lean accepts such files too. Three whole cells by lot (35 files, 19 of them with other digits) were tried: every name and every statement was the same, only numbers inside the data definitions differed, and the compiled `UD` and `Piece` were the same byte for byte.

Three files (`B0` of the cells named in `AXIOM_LINES` in `make_cell.py`) stand in the published list with lines `#print axioms` at their end, from a second check of these files. The program writes these lines too. Lean stores nothing of them: with and without them the compiled file is the same.

## Stored heads

The first comment of a file names the program that wrote it (`npa_light_v3`, `emit_xu4lc_v1` and similar) and, before it, a short name of the maker of that program. These short names have no other meaning. They stay in the texts, and in the lines of the programs that write these comments, because Lean keeps such a comment inside the compiled file: with other words the compiled file would not have the published sum.

## Compiling

`lean -j 1 -DElab.async=false -Dweak.linter.all=false -o NAME.olean NAME.lean`, with the files that it imports on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. Order inside a cell: `LU`, the `L` files, the certificates, the `R` files, `UD`, the `W2` files, `Piece`; in the older form `UD`, the `B` files, `Piece`. Lean 4.35.0, Mathlib at commit 56a005855ea1.
