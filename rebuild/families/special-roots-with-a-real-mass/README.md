# Special roots with a real mass, found again by their search (input 3)

`bash make.sh MODULE OUT` writes the Lean text of one module to `OUT/<its path>.lean`, byte for byte the file of the proof. `bash make_many.sh NAMES OUT LANES` does it for many at once (`NAMES`: a file with module names, or the word `all`). The folder writes 9,377 modules `EFXC.*` and `WXC.*`, the certificates of 452 roots. As texts they take 12.3 GB, 2.5 GB packed; here they are a search program, a printer and 1.4 MB of tables.

## What such a file says

On the fold, a certified root is a box in three real parameters with six polynomials and radii; it stands in a data module `FLW494.KX.<stem>.M<k>` as certificate `c<i>`. Its set `FLW494.certSetX true ..` consists of the blocks that this certificate covers. At a special root the mass of one body can be real inside the box or on its face, so a test that only shows a mass not to be real cannot close it alone.

The module `<P>.<set>.<stem>.M<k>c<i>` (`P` = `EFXC` or `WXC`) proves

```
kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ..) : InKW p (FLW494.certSetX true .. T Rg)
```

`InKW p S` says that the set `S` and its image under the change of sign lie in `HDFIN.KW p`: the blocks at which every end of the class `p` of masses with `m4 / m0` between 1/20 and 1, apart from the case of equal cubes, is excluded. The premise `hEq` is that case; it is closed elsewhere. The statement holds for every box `T` and every region `Rg`.

The other modules of a root are the parts of this proof: `..p0` the polynomials with their radii, `..l<n>` (sets X2, X3, A1, A2, B1, C1) the boxes above a cut in one coordinate, `..s<n>` the tilted boxes, on two sides S and N. Every part is a list of small theorems of the form `test = true`, each evaluated by the kernel. The boxes were found by a search in floating point numbers; Lean checks them with exact enclosures. Nothing that the search says has to be believed.

## How a text is made

1. `data/lines.txt.xz` holds one line for each root: its name and 450 numbers (the box, the class of masses, the six polynomials as whole numbers). `data/roots.tsv` holds its settings.
2. The search (`program/search`, C++) covers side S and side N with tilted boxes. For 346 roots it covers a layer below the cut, 2^-6, 2^-7 or 2^-8 of the box; the boxes above the cut stand in `data/light.tsv.xz`. For the other 106 (sets XT2A to XT2F) it covers the whole box, side S in 4 x 4 tiles, in two of them side N too.
3. The printer (`program/printer`, Python, whole numbers only) joins the tiles and writes the modules of the root.
4. In 49 modules one to three blocks were searched once more with wider margins, since the kernel had refused the first ones; `data/repairs.tsv` names them.

A text is written only if its SHA-256 is the one in `data/sums.tsv.xz`; otherwise the program says so and ends with code 3. Search and printer are the programs that made the files of the proof; only comments and one message were shortened. `program/special_roots.py` calls them.

All modules of a root come out of one search. A single call of `make.sh` runs that search for one module, so for several modules of a root `make_many.sh` is the better way.

## Two builds of the search

The search ran on two kinds of machines: built for AVX-512 (`a` in `data/roots.tsv`) and for AVX2 (`b`). Both find the same boxes at the same price, but the last digits of the printed numbers differ. So the table names the build of every part of every search, and each part has to run with its own. 401 of the 452 roots need a processor with AVX-512, the other 51 one with AVX2 and fused multiply-add. Where it is missing the program stops with one sentence and code 3; the texts of these roots are then not to be had from this folder.

The last digits hang on the compiler and on the C library too. So `program/search/text` holds the machine text (assembler) that g++ 15.2.0 wrote from the sources beside it with `-O3 -march=x86-64-v4` (or `-v3`) `-fopenmp -DNDR=384 -std=c++17`, in four editions 19, 21, 29 and 31, and `program/search/fixed/fixed_digits.c` seven functions of the libraries with fixed last digits. The compiler of the reader only puts them together, at the first call, into `program/build`.

## What it needs

An x86-64 processor as above, gcc and g++ (any version; tried: 14.2 and 15.2), Python 3 without further packages (tried: 3.13 and 3.14) and `zstd`. `PYTHON=/path/to/python3`, `CC=` and `CXX=` choose others. The program reads nothing but this folder (`INPUTS.tsv`: none).

## Time

One root needs from a second to about 15 minutes of processor time, in up to 32 searches that run side by side (`LANES=8 bash make.sh ..`, else at most 16). All 9,377 modules together: 19 hours of processor time, 18 minutes with 64 processes on a busy machine. The parts of the searches lie in the folder for temporary files while it runs (`TMPDIR`); up to 0.7 GB were seen with 64 processes.

## Files

* `program/special_roots.py`: calls the search, the printer and the comparison.
* `program/search/source/edition<n>`: the search, for reading. `charts.txt`: its table of charts.
* `program/printer`: `gen_xl_v3.py` (roots with a cut), `xm_comb_v3.py` and `gen_xm_v1.py` (whole boxes), `rep_xm_v1.py` (blocks searched again), and the modules that they read.
* `data/roots.tsv`: root, set, layer (0 = whole box), kind of search and builds for side S and for side N (a tile that was cut into 4 x 4 again stands in brackets), size. The settings of the kinds A to H stand at the head of `special_roots.py`.

## Code of others

Two files in `program/search/fixed`, each with its notice at the top: `exp2_arm.c` (exp2, from Arm's Optimized Routines, MIT license) and `cube_root_glibc.c` (cbrt, from the GNU C Library 2.43, LGPL-2.1-or-later). `same_digits.c` and `complex_steps.c` (hypot, cabs, csqrt, product and quotient of complex numbers) were written for this release from published formulas.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof. Lean reads no other file while it compiles these modules.

## Compared

The finished folder wrote every one of the 9,377 modules (`make_many.sh all`), and the SHA-256 of every written file is the one in the list of the Lean sources: 9,377 of 9,377. It did so in a Debian 13 with nothing but this folder, without a network, with its own g++ 14.2, C library 2.41 and Python 3.13, on an AMD processor with AVX-512. 85 modules from the smallest roots of all eleven sets, each by its own call of `make.sh` in such a Debian: 85 of 85 the same. Put together there without `fixed_digits.c`, the same search wrote another text.

## What does not repeat

The head comments name the program that wrote the file first and its maker; they are stored in the compiled files and were left as they are. Twelve small sets of the same kind are not in this folder: `EFXC.X1`, `XT2J` and `XT3` (46 modules), `WXC.T5`, `Z1`, `Z2` and `XM1` to `XM6` (827 modules). They lie among the texts.
