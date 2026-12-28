# Solutions followed through the lower neck, box by box

Packages `NTW` and `NTS`: 1,086,736 Lean files, 543,368 pairs. A pair is a leaf (`NTW.C72195Pluha0`) and its companion (`NTW.C72195Pluha0Facts`). This folder writes 543,200 pairs. The other 168 pairs are given as texts (`texts.list`, `texts/`): 130 were made by two other programs, and for 38 the way to the start values is not known.

## What a pair says

The equations have three real parameters `e`, `s = q^4` and `v`. A leaf belongs to one box of parameters: a cell of a grid, or a part of a cell. The letters after `P` in the name lead to the part, one halving a letter: `m`, `n` the lower and the upper half in `e`, `l`, `h` in `s`, `u`, `w` in `v`. Over this box the leaf follows some of the solutions, up to sixteen.

* **The leaf** holds whole numbers and nothing else that matters: the box (`CS`, `HS`), a certificate for the leading unknowns (record 0) and one for the remaining unknowns of each solution (records 1, 2, ..). A certificate is a centre (polynomials of degree 6 or 8 in the parameters), an approximate inverse of the linear part, and radii. The theorems `hU`, `pU`, `h1`, `e1`, .. let the kernel compute an interval Newton test and an exclusion test on these numbers; both answer yes.
* **The companion** draws the conclusion, `dep_facts`. For every record and every parameter point of the box: the leading unknowns have exactly one solution in the tube of record 0; over it the remaining equations have exactly one solution in the tube of the record; the coordinates that the kind lists do not vanish on the tube; and there the listed relations between the exclusion expressions hold (a lower bound for a modulus, one modulus smaller than a multiple of another, an imaginary part that is not zero, or a real part that is not positive). In words: this solution moves smoothly over the whole box, it is alone in its tube, and it violates one of the remaining conditions. The predicate is `TubeFactsDC` in `PTMCore1.DepV2`, the step from the tests to it `PKBR.LeafV1.leaf_dep`.

`NTS` holds the strip of cells at the smallest `e`, `NTW` all others.

## How to use it

    bash make.sh NTW.C72195Pluha0 OUT
    bash make.sh @names.txt OUT

writes the pair (or all pairs that a file names) below `OUT`. With all processors of the machine busy, the first leaf of a cell takes about 55 seconds and each further one about 7, 2 to 3 seconds for each solution that it follows; on an idle processor it is two to three times as quick. So for many pairs put all names of a cell into one file: the whole family then took 1150 processor hours, and one name at a time would take some 7 times as long. Calls may run side by side into one `OUT`. Needed: a processor with AVX-512 (see below), bash, zstd, a C compiler, Python 3 with numpy and sympy; with python-flint the exclusion test is some ten times faster. Tried with Python 3.14.4, numpy 2.5.3, sympy 1.14.0. Lean reads nothing while it compiles these files.

## Where the numbers come from

* `data/solutions_at_the_corner.json`, `data/solutions_near_the_corner.json`: approximate values of all solutions at one corner of the region. The program carries them by Newton steps to the centre of a cell, and from there, halving by halving, to the centre of the part.
* `data/cells.tsv.zst`: the 9,693 cells with their bounds in `e`, `v`, `q`, in units of 1/1024.
* `data/leaves.tsv.zst`: one line a leaf: package, cell, part, end of the name, form of the head comment, the solutions with the normalisation of their equations (letter `a`, `b`, `c`: three normalisations; `d`: the first one with another form of the exclusion; capital letter: finer degrees), the arithmetic (next point), the way to the start value, and the first 16 digits of the SHA-256 of the leaf.
* `data/starts.tsv.zst`: for 36,490 leaves the start values at the centre of the cell were taken from an earlier search and not from the corner; here they are, 22,053 solutions.

The start values matter only up to the solution that they belong to: the certificates are made anew from them, and the kernel tests the certificates.

## Which bytes come out

The certificate starts in floating point and is then rounded to integers. The matrix library inside of numpy (OpenBLAS) chooses its kernel by the processor and its block sizes by the size of the second cache, and the last digits follow from both. The files were made on several kinds of processors; each run of production used one of four choices. `make.sh` sets them by the number in the table:

| number | OPENBLAS_CORETYPE | OPENBLAS_L2_SIZE | AVX-512 in numpy |
|---|---|---|---|
| 1 | SkylakeX | 1024 | yes |
| 2 | SkylakeX | 2048 | yes |
| 3 | Haswell | 512 | yes |
| 4 | Haswell | 512 | no |

The last digits also depend on the number of Newton steps on the way to the part. The program makes 8 steps for each halving down to a part that was given to it, and 3 for each later one. The table says for each leaf after how many halvings the given part ended (`T`, `S`: start values from `data/starts.tsv.zst`; two and more numbers with commas: a place of its own for each solution). A text that has the sum of the table is reported as `right sum`; one that does not get its sum is taken away again. The number of the arithmetic and the place were found for every single leaf by its sum.

How this was tested: all 543,200 leaves of the table, each with its companion, were written once more by this program, and all 1,086,400 files were compared with the list of the Lean sources: every one is the same byte for byte. So are the files of 16 calls of `make.sh` side by side into one `OUT`.

The processor: this was tried on AMD processors with AVX-512. Without AVX-512 the library stops with `Illegal instruction` at the leaves with the numbers 1 and 2, and nothing is written. On other processors with AVX-512 some choices can give other last digits; then `make.sh` says so and writes nothing. With `SAME_BYTES=0` the machine makes its own choice: the names, the statements and the shape of the files are the same, some numbers differ from about the thirteenth digit on, and both files of a pair must come from the same run. Lean accepts such files (3 of 3 tried), but texts of four other folders compare numbers with these files and fit only the published bytes: `K1RB.*.KP<n>`, `PRST.*.KP<n>`, `LC2P.OL.*` and `CellUnion1.OL.K*c`. For them this folder needs a processor with AVX-512.
