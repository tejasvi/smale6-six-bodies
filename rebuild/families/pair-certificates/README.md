# Pair certificates

**What it is.** Near a curve where two zeros of the chart equations meet, one box cannot separate them. A pair certificate encloses both at once: unknowns are the centre `c` of the two zeros, their direction `eta` and the square `tau` of half their distance (11 complex unknowns). One interval Newton test on a box in (rho2, rho3, s) shows that the pair system has exactly one zero there, a disk around a square root of `tau` gives both members, and the hulls of both members in plain variables are what the files above use.

**The files.** A strip is a list of tiles with all certificates found on them.

* `MixPairCert.pk<strip>.K<x>W<w>_<n>`: four certificates (numbers and one kernel check each, `x` = the coordinate of the direction that is set to 1, `w` = width of a digit slot, 160 or 192 bits)
* `MixPairCert.pk<strip>B.DB_<n>`: the data values of up to some 550 certificates of the strip, as structures of the library
* `MixPairRec.<strip>.R<n>`: the two records (one a zero) of every certificate, with the proof that both members have the boxes and rectangles that stand there

Beside a kernel file the program writes its data values as a text of their own, `K<x>W<w>_<n>D.lean`: no module of the proof, but the programs that work on single certificates (the folder pair-lift-kills) read it.

**The program.** `bash make.sh MODULE OUT` writes the text of one module. It reads `data/INDEX.tsv` (strip, table file) and one of the 64 tables `data/strips_*.zst` (62,778 strips, 12,280,852 certificates):

    S strip kind marks       kind of its kernel files: p = centres stored by their digits, f = faster word for the kernel check, - = neither;
                             marks: P = the product test in place of the two flags (157 strips), else nothing
    K kind names             kernel files of another kind
    X names                  kernel files that were never built; bundle and records leave them out
    T name six fractions     a tile: its ends in log rho2, log rho3, s
    C tile n x w place ok start how
                             place = dyadic place in the tile (three levels, three numbers); ok = 1 used, 2 used but not in the records, 0 refused by the member test; behind it R = the half widths of the box rounded up
                             to the grid 2^-40 (24,975 certificates in 296 strips);
                             start = the start point of the test, 22 floating-point numbers (or whole numbers over 2^64); how = the start inverse, see below

Everything else is computed: the box (60 digits, rounded outward), the centre and the preconditioner of the Newton test as Taylor polynomials of degree 8 and 4 with whole-number coefficients, the radii, the disk of the square root, the hulls. These are whole-number computations, the same on every machine.

**The one step with floating-point numbers** is the start inverse `y0`: the inverse of the 11 x 11 Jacobian at the start point, by central differences, rounded to 20 binary digits. Its last digits depend on the processor for which the linear algebra library (OpenBLAS inside numpy) chooses its code. The first letter of `how` says which one it was: `a` = with AVX-512, `h` = with AVX2 only; the program starts numpy with `OPENBLAS_CORETYPE` = `SKYLAKEX` or `HASWELL` for it. A processor without AVX-512 cannot run the first kind. Behind the letter stand, where needed, `number:fraction` (this number of the start point is larger by the fraction of 2^-64 when the inverse is computed) and the numbers of the inverse that came out otherwise there (`=number:value` or `=number:value:power of 2`); 802,173 certificates have such numbers, 12 on the average. Any other start inverse gives a valid certificate too, with other digits.

**Seconds.** A certificate 0.08 seconds, a kernel file (four certificates) with the start of the program 2 to 4, a record file 1, a data bundle 0.08 seconds a certificate of the strip on all processors (`LANES`). For this speed three C files, `program/tmcore_v2.c` (Newton iteration and box test), `program/tmfast_v2.c` (products) and `program/y0eval.c` (the equations in floating-point numbers, step by step as Python does it), are compiled into a temporary folder at every call (gcc 14 or later, or clang; or name the compiled libraries in `TMCORE_SO`, `TMFAST_SO`, `Y0EVAL_SO`). They give the same whole numbers as the Python code beside them, which runs where a number leaves their range or where there is no compiler, some hundred times slower.

**Versions with which it was tried.** Python 3.14.4, numpy 2.5.3 (OpenBLAS 0.3.34), mpmath 1.3.0, python-flint 0.9.0 (only for speed), gcc 15.2, the command `zstd` 1.5.7 (it opens the tables; a bare Debian 13 does not have it); Linux with glibc 2.41 and 2.43, processors of both makers with AVX-512.

**Where the tables come from.** The tiles were chosen by a search over the regions near double curves; the start points come out of a floating-point Newton iteration on the pair system on sub-boxes of the tiles, halved until the test passed. The search is not needed to write the files again.

**What was compared with the published list.** All 3,182,015 files were written by the program from these tables and their SHA-256 was held against the list: the same bytes in every case, none missing. (In this run over all files the C step of the Newton iteration was used in four states, each faster than the one before, the one of this folder among them; they give the same whole numbers. The radii of most certificates were taken from the first bound without its second test, and the rounding of a box was found by a checksum that the search had left; the 24,975 certificates found that way are exactly those with the mark R. The files of the last 28 of these strips were written by the program as it stands here.)

**While Lean compiles** a kernel file nothing outside the library is read or started. The kernel check takes about half a minute a file on the average.
