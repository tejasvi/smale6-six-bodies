# Leaves of tubes: six kills by pieces

A tube is the neighbourhood of one solution of the chart equations over a small box of three mass parameters; its certificate (exponents, centre polynomials and radii, all whole numbers) stands in a certificate module, a Lean file of its own with one namespace for each tube. A leaf of this folder says for one tube (`theorem lf_T<k> {H : List HS} : LeafG H GiStd cert`, `structure LeafG` of the library file `FarBoxP1/GlueGV1.lean`): the certificate is sound (`NKSound`), and over the region of the cover the six kills hold (`Kill6`, `BOXKIT1/TubeV1.lean`): no core of rank 3 with `AugInjD` has its chart point in the tube or in one of its five images under the rotation `omegaR` of order three and the mirror `negD`.

One exact test on the whole tube is enough for many of them. Where it is not, the box of masses is halved until on every piece one of six tests holds (one of seven in the later editions), or the piece lies wholly outside of the region. Then the theorem asks for the half-spaces of the region that it used (`hH : R0.all (hasHS H) = true`). The program looks for the pieces and for the numbers of the tests and writes them down; Lean checks every number.

## Names

`BKV1691N.L000T0` is the leaf of the tube `T0` of the certificate module `BKV1691C.C000`, `BKV1691N.W000T2` that of `BKV1691C.V000` (second version of the check of certificates). `Q200SN.L176T92` belongs to `Q200S.C176`: for the packages with Q the N at the end falls away, for those with BK it becomes C.

## How to write a file again

    bash make.sh BKV1691N.L000T0 OUT

writes this file below OUT. THE TEXT OF THE CERTIFICATE MODULE HAS TO STAND THERE FIRST, here `OUT/BKV1691C/C000.lean`: the certificate is read out of it. These modules are families of their own: `BK..C` in the folder `certificates-of-small-tubes`, `Q...` in the folder `tube-certificates-from-box-and-zero`. The certificates of the three samples lie in `data/certificates`, each module with the tube of its sample only; so this example runs as it stands, and any other name needs the whole text of its module below OUT.

`data/packages.tsv` has one line for a package and an edition: package, package of its certificates, edition of the writer, region, processor setting, largest number of pieces, and the leaves. So it is also the full list of the files. `data/regions.tsv` has the regions: `0` is m3 <= 264 alone, `c<i><j><k>` is the cell with m1, m2/m1 and m3/m2 between the powers i and i+1, j and j+1, k and k+1 of 251/125.

## Editions

The writer was improved while the files were being made. `data/packages.tsv` names the edition for every leaf:

* `e1` to `e5` (`program/bk_pc8leaf_*.py`): six tests on a piece, by energy, by hold, by a cone, by pairs, by two bodies, and by dominating bodies. `e1` knows only the half-space m3 <= 264 of the region, the others know all of them; `e5` has the exact side condition when two bodies dominate;
* `e6` to `e12` (`program/bk_pc9leaf_*.py`, `program/co_pc9leaf_*.py`): a seventh test, which starts from a rotated and reordered system, in seven forms, and another choice of the place where a box is cut.

The numbers e2, e8 and e10 do not occur: they belong to versions that wrote none of these files. A leaf made with another edition would be another text for the same statement.

## Processor settings

The search uses floating point (numpy with its OpenBLAS), and the last digit of a sum of products hangs on the kernel that the library takes for the processor. The files were made on several kinds of processors. make.py sets the environment for each file by itself:

* `x`: nothing is set; needs an x86-64 processor with AVX-512, where OpenBLAS takes its kernels for AVX-512. Tried on AMD and Intel processors. For the editions `e1` to `e5` the setting made no difference in a test of 59 files, for the later ones it did in most;
* `d`: `OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512` and `NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR"`, the digits of a processor without AVX-512.

On a processor without AVX-512 some of these files come out with other last digits, and `make.sh` ends with code 3; Lean accepts them all the same (6 of 6 tried), and the published files directly above them hold (5 of 5 tried).

## Other versions of Python and of the C library

The length and the square root of a complex number come from the C library, `sum()` of complex numbers from Python, and numpy finds the roots of a complex quadratic with such square roots; older versions round some of these otherwise. `program/same_digits.py`, which every writer imports first, tries them on a few thousand numbers and, where this system would answer otherwise, puts in their place the same calculations as in Python 3.14 with version 2.43 of the GNU C library, with which the files were made. So an ordinary Python writes the same files, and no compiler is needed. `python3 program/same_digits.py` says what is replaced on your system and prints a check sum that is the same everywhere. The cube root differs too, but here it enters only comparisons with a limit.

## Code from elsewhere

`program/quadratic_roots.py` follows the steps of LAPACK for one small matrix; the notice of LAPACK (modified BSD licence) stands in its head. `program/same_digits.py` was written from published formulas, which it names.

## What was compared

Every one of the 100,907 files of the table was written by a call of `make.sh` of its own, with the programs and tables of this folder, in a bare Debian 13 without network (Python 3.13.5, C library 2.41, AMD processors with AVX-512), and the SHA-256 of the text was compared with that of the file of the proof: all are equal. The same programs had written them all before under Python 3.14.4 with the C library 2.43, with the same result. On an Intel processor 200 files drawn by lot were written with an earlier edition of this folder: 199 were equal, and the last one had a wrong entry in the table, which has been corrected since.

Versions: numpy 2.5.3 (OpenBLAS 0.3.34) in both systems, Python 3.14.4 with the C library 2.43 and Python 3.13.5 with the C library 2.41 (Debian 13), gmpy2 2.3.2. gmpy2 only makes the long products faster; without it the texts are the same. Half of the files take less than 8 seconds on one processor core that is shared with other work, one in a hundred more than 7 minutes; the memory stays below 1 GiB.

## What Lean reads while it compiles such a file

Nothing but the imported files. Lean 4.35.0, options `--threads=1 -DElab.async=false --tstack=1048576`.
