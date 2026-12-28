# Census certificates

**What it is.** One certificate encloses one zero of the chart equations (6 equations, 6 complex unknowns) on a box in the parameters (rho2, rho3, s): an interval Newton test shows that the system has exactly one zero near the start point for every parameter in the box, hulls of the plain variables are read off, and where possible the masses that belong to this zero are shown to be no positive real numbers (the kill test, one word for each of the two lifts of the zero).

**The files.** `MixTMCensus<tag>_<k>`: up to 64 certificates `c<i>` of the group `<tag>`, each with its numbers, the kernel check `c<i>_ok`, the structure `c<i>_data` of the library and the theorems `c<i>_liftA`, `c<i>_liftB`, `c<i>_dead` where the kill test holds. Three charts: ordinary, large first variable (tags beginning with H), near a pole (tags beginning with P). 2,554,022 files with 78.4 million certificates. Two forms: the older files let Lean run the Newton iteration for the centre, the later ones store centre and preconditioner by their digits and spare Lean this iteration.

**The program.** `bash make.sh MODULE OUT` writes the text of one module. It reads `data/INDEX.tsv` (first tag of every table file) and one table `data/census_*.zst`:

    S tag                      a group; its modules follow by number
    M k chart width form       module <tag>_<k> (k = -1: the module is called <tag> alone); chart F ordinary, H large first variable, P near a pole, N, NG, NF near a pole without the hulls of three
                               variables that have no bound there (three editions); width of a digit slot, 160 or 192 bits; form short or newton,
                               behind it where needed: def = the oldest files, which write `def` in place of `noncomputable def`; bare = the
                               first form of these, without a section (14 files); quiet = an empty line in place of the marker line in front of
                               each check (6 files); head n = the comment at the head names n certificates, another number than the file holds (one file)
    | line                     only in joined files: a line of the text as it stands; a line @i c n keys stands for the lines `def c<i>_<key>` with the numbers of certificate i
    C i name box start how radii typ claim kind
                               i = number of the certificate, name = its name in the comment line; box = centre and half width over 2^64 (= : the box of the certificate before);
                               start = the start point, 12 floating-point numbers (or whole numbers over 2^64); how = the start inverse, see below;
                               radii = 3 (three times the first bound) or the 12 whole numbers of the text and the ratio of its comment line; typ, claim, kind = type of the zero and the kill words

Everything else is computed: centre and preconditioner as Taylor polynomials of degree 8 and 4 with whole-number coefficients, the radii, the hulls, the bounds in the comment line, and for the short form how many low digits of the preconditioner can go. These are whole-number computations, the same on every machine.

**The one step with floating-point numbers** is the start inverse `y0`: the inverse of the 6 x 6 Jacobian at the start point (`program/jacobians.py`), rounded to 20 binary digits. Its last digits depend on the processor for which the linear algebra library (OpenBLAS inside numpy) chooses its code. The first letter of `how` says which one it was: `a` = with AVX-512, `h` = with AVX2 only; the program starts numpy with `OPENBLAS_CORETYPE` = `SKYLAKEX` or `HASWELL` for it. A processor without AVX-512 cannot run the first kind. Behind the letter stand, where needed, `number:fraction` (this number of the start point is larger by the fraction of 2^-64 when the inverse is computed) and the numbers of the inverse that came out otherwise there (`=number:value` or `=number:value:power of 2`). Any other start inverse gives a valid certificate too, with other digits.

**Joined files** (23,158 of the 2,554,022). Where the kill test fails on a whole box, the box was halved until it holds on every part; such a file has the certificates of the parts, the proof that each part lies in the parent certificate of another file (named in its imports) and the two lift theorems of the parent. Their text stands in the table, only the numbers of the certificates are computed. The same way serves 331 files with tight certificates (tags beginning with TF).

**Seconds.** A certificate 0.03 seconds, a file with the start of the program 3 to 8 seconds. For this speed two C files, `program/tmcore_v4.c` (Newton iteration and box test) and `program/tmfast_v2.c` (products), are compiled into a temporary folder at every call (gcc 14 or later, or clang; or name the two compiled libraries in `TMCORE_SO` and `TMFAST_SO`). They give the same whole numbers as the Python code beside them, which runs where a number leaves their range or where there is no compiler, some hundred times slower.

**Versions with which it was tried.** Python 3.14.4, numpy 2.5.3 (OpenBLAS 0.3.34), python-flint 0.9.0 (only for speed), gcc 15.2, the command `zstd` 1.5.7 (it opens the tables; a bare Debian 13 does not have it); Linux with glibc 2.41 and 2.43, processors of both makers with AVX-512.

**Where the tables come from.** The boxes are the cells of the census and their halvings; the start points come out of a floating-point Newton iteration on the chart equations, zero by zero. The search is not needed to write the files again.

**Changed comments.** In 356 files a comment that named an inner path or date has a neutral wording here, with the same number of lines: the 331 files with tags beginning with TF (the comment at the head) and 25 files whose text was read back out of the compiled file (the comment line in front of each certificate). `data/new_sums.tsv` has their two sums (module, sum of the published text, sum of the text as written here). All other lines are the same.

**What was compared with the published list.** All 2,554,022 files were written by the program from these tables and their SHA-256 was held against the list: the same bytes in every case, none missing (the 356 files with a changed comment: with the old wording in the table). In the 141,447 older files (slots of 160 bits, and those with `def`) and in some 17,400 files of small groups the radii of a part of the certificates came from a start inverse that was not kept; therefore the table has their radii as they stand in the text.

**While Lean compiles** such a file nothing outside the library is read or started.
