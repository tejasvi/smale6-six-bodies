# Plain boxes near a root and their partner boxes

Near each of two roots `r1`, `r2` of a smaller system the chart equations have 120 classes of solutions over a box of the parameters `(tau, m2, t)`. These files show for 3,428 pairs of boxes that no point of the chart lies there: every class is caught in a tube, and there are 120 tubes. One chart does not serve for all classes, so three parts together hold the tubes:

* a **base leaf**: 104 tubes over the box;
* a **partner leaf**: twelve more tubes over a small box in other unknowns, for the classes that run off when t tends to zero; here `sig` takes the place of `t` (`t = sig^2`);
* the **tubes of a third chart**: four tubes over the box of the base leaf, for the classes that run together with X = Y.

Lean's kernel computes in whole numbers the test of every tube (`tubeBC`, in groups: `chunkBC`) and the test that tubes of different classes are apart (`sepB`, in groups: `sepRB`).

26,012 Lean files with the prefix `N3BTW`:

* `PL.PMk7nB..` (1,296 files, 162 base leaves with 8 files each): `..RecV1` the numbers (`RU` for the root itself, `RC0` to `RC103` for the classes, and which pairs of classes are kept apart by which key), `..Ch0V1` to `..Ch3V1` the kernel's test of the tubes, `..Sep0V1` the test that they are apart, `..V1` and `..WxV1` everything put together;
* `PL.PMk7wB..` (104 files): the files `..Ch0V1` to `..Ch3V1` of 26 more base leaves; their other files are in the library of this package;
* `PE.TwE..`, `PE.TfE..` (16,610 files, 3,322 partner leaves with 5 files each): `..RecV1` the numbers, `..Ch0V1`, `..Ch1V1`, `..Sep0V1` the tests, `..V1` the tests put together;
* `PW.B...R1..`, `.R2..` (1,146 files, 382 boxes and roots with 3 files each): `RecV1` the numbers of the four tubes, `ChV1` the test, `V1` the test put together;
* `PJ.JB..` (3,428): a **join** of one base leaf and one partner leaf: the tubes of the one are apart from those of the other (`cross_ok`), and the tubes of the root fit together (`disc_ok`). Its statement `pieceT` still has the count of the tubes as a condition;
* `PJ.WB..` (3,428): a **piece**, the join with the four tubes of the third chart. The count is 104 + 12 + 4 = 120 (`count120`), and the statement is `piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)`: no point of the chart has its parameters in the box of the base leaf and, read with `t = sig^2`, in the box of the partner leaf, with `t > 0`, and its `u` in the tube of the root.

3,104 of the joins take their base leaf from the package `NPGPML`, 256 from `PL.PMk7nB..` and 68 from `PL.PMk7wB..`; twelve joins take their partner leaf, `PE.TuE..`, from the library of this package.

The six fractions in a name are the centre and the half widths of the box: `17o64` is 17/64, `m5o32` is -5/32. `r1`, `r2` (or `R1`, `R2`) is the root. A `w` right behind the box says that the file belongs to one of the base leaves `PL.PMk7wB..`. The two fractions behind `E` in the name of a join or a piece are the centre and the half width of the partner box in `sig`.

## How to write a file again

    bash make.sh N3BTW.PJ.WB17o64x129o256x1o64x1o64x1o256x1o64r1E11o256x1o256 OUT
    bash make.sh N3BTW.PE.TwE17o64x129o256x11o256x1o64x1o256x1o256r1RecV1 OUT
    bash make.sh all OUT

The last line writes the 22,146 files without numbers of their own in some seconds; `program/fill.py` puts the numbers of a small table (`data/short/`, 47 KB) into their templates. The 3,866 number files `..RecV1` are computed, one call for each; about half a minute for a partner leaf, three minutes for a base leaf and twelve seconds for the four tubes of a third chart, with one process each; all 3,866 together some 39 hours of one processor. The variable `PROCESSES` lets a call use more of them.

For a number file nothing is stored but one line in `data/number-files.tsv.xz` (its kind); the box and the root stand in its name. `program/record.py` calls

1. for a partner leaf `lp1_e2lowseeds_lab_v2.py`: the twelve classes, found at t = 0.12 or more and followed to the centre of the box; then `lp1_gen_box_v12.py`;
2. for a base leaf and for the four tubes of the third chart `start_near_the_root.py`: the solutions of the 120 classes near both roots at one reference point (`data/solutions_at_the_reference_point.json`), followed to the centre of the box; the four with X = Y are found in their own chart by Newton's method; then `mm_gen_box_v4.py`.

Both `lp1_gen_box_v12.py` and `mm_gen_box_v4.py` follow every solution around the box, take the Taylor coefficients by a Fourier transform, invert the derivative, find radii that pass, and evaluate the same tests as the kernel, in whole numbers (`ptmc1_*.py`; the same numbers faster in `exact_checks.c`). `data/equations*.json` and `data/twelve_*.json` have the equations, tests and keys of the kinds of tubes.

## The last digits

The polynomials are found in floating point, and the files were made on processors with AVX-512, for which the library for linear algebra has kernels of its own. The letter `a` in `data/number-files.tsv.xz` stands for these digits; `linear.c` gives them on every x86-64 processor with AVX2, for the small linear systems and inverses and for the call that follows a solution over the box. C libraries differ in the last digit of the length and the square root of a complex number: `same_digits.c` has them written out and is laid in front of the C library while the programs run (`LD_PRELOAD`). Where another library gives another last digit, the file is another one but as good: the kernel tests every number.

Versions: Python 3.14.4 on glibc 2.43 and Python 3.13.5 on glibc 2.41 (all files on both), numpy 2.5.3, python-flint 0.9.0, mpmath 1.3.0, any C compiler for x86-64. For the files without numbers Python is enough.

The files take 15.6 GB as plain text, nearly all of it the number files.

## What was compared

All 26,012 files were written again with the programs of this folder: every one has the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of a file names a program that wrote it and one maker. The heads are left as they are.
