# Boxes beside the curve where twelve solutions run off

Near one root of a limit equation the chart equations have 120 classes of solutions. The equations have three parameters: `tau` (its cube is the first mass), `m2` (the second mass) and `t`; the third mass is `m3 = 1 - tau^3 - m2`. Near the curve `t = sqrt(m2 / m3)` twelve of the classes run off in the ordinary unknowns. They get unknowns of their own here, six in the files `L`, six in the files `B`; the other 96 or 108 classes are in the files `P`; twelve more, which run off when `t` tends to zero, are in the files `E`.

Every file group treats one small box of parameters: every class gets a polynomial of degree 8 in the three parameters for each of its unknowns, an approximate inverse and radii, together a tube, and Lean's kernel computes in whole numbers

* `tubeBC` (in groups: `chunkBC`): the test of one tube, from which follows that the equations have a solution in the tube at every point of the box, that the unknowns named in the table of the kind are not zero there, and that the inequality written into the record holds in the whole tube;
* `sepB`: that tubes of different classes are apart, by a key of the unknowns that never has the same value in both;
* `kbB`, `kb2B`: boxes in the plane that contain the keys of every tube (`KB`), so that a later join need not open the tubes again.

8,094 Lean files, all with the prefix `SPSSL`:

* `L<n>V1` (3,420) and `B<n>V1` (1,184): one box each with six classes, all in one file; last theorem `boxOK` (structure `BoxTubesOKNBGEc`, library file `SPSNH1/D3PTMGlueNBGEcV1.lean`): what the tests give, for all six tubes;
* `E<n><letter>V1` (242): the same for the twelve classes that run off when `t` tends to zero;
* `P<n><letter>..` (406 boxes, eight files each): `RecV1` the numbers, `Ch0V1` to `Ch3V1` the tests of the tubes, `Sep0V1` that they are apart, `KbV1` the key boxes, `V1` everything put together (`reg`, and `piece` under the hypothesis that there are at least 120 records).

## How to write a file again

    bash make.sh SPSSL.L00000V1 OUT

writes the file, for a name `P..` all eight files of its box. Nothing is stored but the boxes: `program/record.py` reads `data/records.tsv` (one line a box: kind, half widths, centre, and for the start the points passed on the way or the table of solutions) and calls

1. for `L` and `B` `start_slab.py`: six solutions known at one point (`data/six_?_first_solutions.json`) are followed to the centre of the box, in the base `(tau, sg, s)` with `m2 = sg^2` and `t = sg (1 + a/2 + 3 a^2/8 + 5 a^3/16) + s`, `a = tau^3 + sg^2`, in which `s = 0` runs along the curve; for `E` `lp1_e2lowseeds_lab_v2.py`, for `P` `lp1_seedcont_pmv_v1.py` (tables `data/solutions_*.json`);
2. `lp1_gen_box_v12.py`: follows every solution around the box, takes the Taylor coefficients by a Fourier transform, inverts the derivative, finds radii that pass, and evaluates the same tests as the kernel, in whole numbers (`ptmc1_*.py`; the same numbers faster in `exact_checks.c`); `second_test.py` tries two stronger inequalities for a tube that has passed everything else;
3. `emit_tab_leaf_ns_v5.py` or `emit_tab_leaf_v15.py` and `emit_kb_v3.py` write the texts.

## The last digits

The polynomials are found in floating point, and the files were made on several kinds of processors with one library for linear algebra, which has other kernels for each. The third field of the table says how to repeat it, on any x86-64 processor with AVX2: `a` small linear systems and inverses are solved with the digits of a processor with AVX-512, `d` with those of one without. `linear.c` gives both on every processor; the call that follows a solution over the box is there too. C libraries differ in the last digit of the length and the square root of a complex number: `same_digits.py` has them written out, and `same_digits.c` is laid in front of the C library while numpy runs (`LD_PRELOAD`). Where another library gives another last digit, the file is another one but as good: the kernel tests every number.

Versions: Python 3.14.4 on glibc 2.43 (all files) and Python 3.13.5 on glibc 2.41 (Debian 13; a drawn sample of 92 files, written by the programs of this folder in a bare system without a network, all of them the same), numpy 2.5.3, python-flint 0.9.0, any C compiler for x86-64.

One processor, less than 1 GB of memory: 20 to 35 seconds for a box `L`, `B` or `E`, two to three minutes for a box `P`. The files take 21 GB as plain text.

## What was compared

All 8,094 files (5,252 boxes) were written again with the programs of this folder: every one has the SHA-256 of the list of the Lean sources.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of a file names the program that wrote it and its makers. The heads are left as they are.
