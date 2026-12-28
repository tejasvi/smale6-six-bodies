# Far records beside three equal masses

This folder writes 24,810 Lean files byte for byte: for each of 827 boxes 25 files `PStarBridgeFarRec<box>..` and five files `PStarBridgeFarHost<box>..`. As texts they are about 18 GB, here they are one program and 9 MB of tables. They belong to the inputs 24 to 27; the module `PStarCore1FarLeaf<box>_v1` of the same box uses them.

## What the files say

The files are about *lead points* (`CHTail.LC.LeadChartS`): three positive masses with `m1 + m2 + m3 = 1`, a further positive mass `m5`, and the positions and distances that go with them, all bound by a system of equations. Near three equal masses the masses are written as

    m1 = 1/3 - r^2,    m2 = 1/3 + r^2 e2,

and a *box* is a small rectangle of `r` and `e2`. The theorem for a box (`LeafNoLight`, in the module `PStarCore1FarLeaf<box>_v1`) says that no lead point with `d2 = d3 = 1` has its masses there. For this all solutions of the equations over the box are certified and excluded one by one: seven polynomial equations in seven complex unknowns `s, t, x, y, c12, c13, c23`. The first two unknowns alone solve two of the equations; this gives four *groups* `G0` to `G3`. In each group there are 108 further solutions, the *far records* (in five boxes the groups 1 and 3 hold 106).

| file | what it holds and proves |
|---|---|
| `..G<g>C<k>_v1` (four a group) | 32 records (the last file 12): for each one a polynomial of degree 10 in `r`, `e2` for every unknown (`c_<j>`) with a radius (`r_<j>`), an approximate inverse (`Y_<j>`), five more polynomials (`s_<j>`) and four numbers (`k_<j>`). `tube_<j>`: the kernel's test says yes, and so there is, at every point of the box, exactly one solution within the radii. `kill_<j>`: another test says yes, and so no lead point has its numbers in there (`kxf_sound`, for 412 records with a test of another kind `kxfh_sound`). `aux_<j>`, `xb_<j>`: smaller tests on the same numbers |
| `..G<g>P<p>_v1` (two a group) | the polynomials and radii once more, and for every pair of records a coordinate in which the two stay apart on the whole box (`pair_<i>`) |
| `..U_v1` | the first two unknowns of the four groups, and that the groups stay apart |
| `PStarBridgeFarHost<box>G<g>_v1`, `PStarBridgeFarHost<box>_v1` | the same facts as statements about solutions: the list of the certified records of a group, pairwise disjoint, and the four groups together |

All numbers are whole numbers with 60 binary digits behind the point. The kernel of Lean computes every test again (`decide +kernel`); a wrong number would be refused.

## How to call it

    bash make.sh PStarBridgeFarRecx2231705n00G0C0_v1 OUT      # one file: seconds
    bash make.sh @names.txt OUT                               # all files of a list
    bash make.sh --all OUT                                    # all 24,810 files
    bash make.sh --all OUT 0 16                               # the first of 16 shares of the boxes; the last one is 15 16
    bash make.sh --sums                                       # writes nothing, prints the SHA-256 of every text
    bash make.sh --names                                      # only the names

It needs `zstd` and a C++17 compiler with 128-bit integers (`g++`, or another one named in `CXX`); every call compiles the program into a temporary folder, and `BUILD=<folder>` keeps it there for further calls (`BUILD=build bash make.sh ..`). It reads nothing outside this folder. All files together take about twelve hours of one processor; `THREADS` says how many threads work side by side.

## How a record is made

1. A solution is followed from the centre of the box to 576 points on a torus around it, in 40 steps with four Newton steps each, in double precision. A Fourier transform gives its polynomial (`program/model.h`).
2. The inverse of the matrix of derivatives and the five polynomials for the exclusion are found in the same way and rounded to a few digits.
3. The boxes of `xb`, the pairs of coordinates and all texts follow from these whole numbers exactly (`program/text.h`, `program/joint.h`).

The last digits of a polynomial depend on the last digits of the value from which the solution was followed. So the tables keep, for each of its fourteen numbers, by how many places of the last digit it differs from the exact solution; the exact solution is computed here with 106 binary digits (`program/start.h`), from a rough one that comes out of one of 23 larger boxes (`data/roots.tsv.zst`).

The order of all operations is fixed: it is the one of numpy 2.5.3 on a processor with AVX-512, where the records were made first. The steps for the linear equations follow OpenBLAS (`program/linear.h`), the Fourier transform follows pocketfft (`program/fft24.h`); both libraries stand under the licence BSD-3-Clause, their texts lie in `program/`. With `fma` as one rounding the digits do not depend on the machine, the compiler or its options. The compiler has to be called with `-ffp-contract=off`, as `make.sh` does.

## The tables

- `data/leaves.tsv`: box, larger box, the ends of `r` and of `e2`.
- `data/roots.tsv.zst`: the larger boxes with their solutions at the centre to eight digits, group by group.
- `data/records_<larger box>.tsv.zst`: one line a record: box, group, start value (places away from the exact one), kind of rounding of the inverse and of the five polynomials, radii (`-` = all 2^20), and the four numbers `k_<j>` of the exclusion, which are lower bounds found by exact whole-number arithmetic. In 2,260 lines a rough start value follows, for solutions that could not be followed in the larger box. A number that is not near a place of the exact one stands there itself (`x` and the number in hexadecimal).
- `data/new_sums.tsv`: for the 827 files with the changed comment: module, published sum, sum of the text as it is written here.
- `data/equations.txt`: the seven equations and their derivatives as straight-line programs, the powers of the 24 points of a circle, the 41 steps.

## Same bytes

All 24,810 files were written with this program out of these tables and compared with the published list of SHA-256 sums of the Lean texts: 24,810 were the same. With the one comment changed (next paragraph) all were written again: 23,983 have the published sum, the other 827 the sum in `data/new_sums.tsv`. Before that, the numbers of 22 records (17,688 coefficients of the polynomials, 118,536 of the inverses) were computed once more with the programs that made them first: no digit differs.

**Neutral head.** One comment is changed afterwards: in the 827 files `PStarBridgeFarHost<box>_v1` the line above the theorem `usepL` named the statement `hUsep` with a short name of ours before it, and says `(the statement hUsep)` now. Lean keeps such a comment inside the compiled file, so for these 827 modules the text and the compiled file have other sums than in the published lists; the theorems and proofs are the same. `data/new_sums.tsv` gives the published sum and the sum of the text as it is written here. All other files have the published sums.

The heads of the files name the programs and the maker that wrote them first by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false -o X.olean X.lean`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
