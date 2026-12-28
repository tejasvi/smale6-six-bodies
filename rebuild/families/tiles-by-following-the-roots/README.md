# tiles-by-following-the-roots

Lean texts of 2,083,693 files of package C41T: the tiles of cell 41, used in input 6. (17 pieces with a pole or a triple point, 2,110 files, are of another kind; they lie as texts in the folder tiles-with-a-pole-or-a-triple-point-as-texts. 279 files of seven pieces lie as texts in the folder single-files-as-texts, see below.)

A tile is a small square in the plane of one complex parameter a2. Its closing theorem says: for positive masses and a configuration that satisfies the equations of the case (TTRMass, TTRHypNKB and the closing equation of a2 and a3) and whose parameter a2 lies in the square, the linear system J7 with dz1 = 0 has only the zero solution (J7Inj). The files of one piece belong together: base data (Anc), numbers of the certificates (D0, D1, ...), checks that the kernel computes on whole numbers (P00, P01, ... or P0S, P0A0, P0B0, P0P0, P0C0, ...; CL and PE where a piece needs them) and the closing file (Final).

The name of a piece is its place. PM_uP21_vP43_h6_q01_q11 means: sign PM, centre u = 21/64, v = 43/64, half width 1/64, then the quarter 01 of it, then the quarter 11 of that. TV in place of UV: the first coordinate is the cube root t of u. S9Nm10i64j0 is a cell of one of the nine strips beside t = 0: strip N, level 10, numbers 64 and 0 (program/third/cellv1.py).

## Use

    bash make.sh C41T_PP_uM11_vM41_h6_q00_q01_P00 OUT

writes this file and the others of its piece into OUT and says how many of them have the sum that is listed for them. In the run described at the end of this page half of the pieces took less than about 3 minutes on one processor, one in ten more than 30 minutes, and the longest 14 hours; the 24,062 pieces that were timed took some 5,300 processor hours together. The programs of program/second (sn1, emit_c41_smallN1, emit_c41_smallT, emit_c41_pmv1_v1) share the work of a piece among six processes (sn1_v1 to sn1_v3 among eight); WORKERS=24 in the environment sets another number, the texts stay the same. That helps with the whole tiles of the kind partner, which have up to 6,154 files each.

Python 3 and the program zstd are needed. The package mpmath 1.3.0 lies in program/base (its licence beside it). An installed package gmpy2 is not used (run.py sets MPMATH_NOGMPY=1): with it some pieces get other last digits (about 4 of 100 of one program). No network. The folder reads nothing from outside. Lean reads no data file and starts no program when it compiles these texts.

## What is in the folder

- program/run.py: finds the program of a piece in data/pieces.tsv.zst, runs it, and compares
- program/launch.py: starts one program with the arithmetic of the first runs; program/cells_apart.py: the processes of the programs sn1, one for each cell
- program/first: tiles by following the roots of the closing equation from square to square; the editions differ in how they search, not in what is proved (old: the first two, and emit_c41_tile_c, the edition of pykit_v1/emit_v2 with an older rule for solving for all roots anew, which we put back after the log of the first run, for the one tile that needs it; p3: roots followed by their Taylor polynomials)
- program/second: squares beside the curve N1 = 0 (sn1 and emit_c41_smallN1), squares that touch t = 0 (emit_c41_smallT_v1; emit_c41_smallT_v2 is the same program with one rule more, for form 6; pmv1 for the corner v = 1), and a driver for large trees (bulk)
- program/third: cells of the nine strips
- program/post: long checks of a file proved in parts, same names and statements
- data/pieces.tsv.zst: piece, kind, program (options behind @; where several stand there, with ; between them, they are tried in turn), precision in bits
- data/cells.tsv.zst: piece, cell (its place x and t and its half widths, whole numbers in units of 2^-128), how many numbers the generator had given before it (-1: computed with 50 digits), points of its column that had been followed before it (program/cells_apart.py)
- data/sums.tsv.zst: file, first 16 digits of the SHA-256 of its text
- names/: the names of all files, one list for each line of MAP.tsv
- samples/: three texts as the programs write them

## What comes out the same, and where

The programs look for the roots with ordinary floating point and with mpmath, and then compute the certificates with whole numbers. The texts were written under two builds of Python that differ in one point: the length of a complex number is computed with or without a fused multiply-add, and abs, cmath.sqrt, cmath.log and broken powers of a complex number follow it. program/launch.py sets the way with which each piece was written, so the digits do not depend on the interpreter. The steps themselves stand in two files of their own, each with its notice and its licence beside it: program/length.py (after the GNU C Library, LGPL 2.1 or later) and program/complex_functions.py (after CPython, licence of Python). Tried with Python 3.13.5 on Debian 13 and with Python 3.14.4 on another system.

The programs were improved while the tiles were made, and a later edition accepts squares that an earlier one had to cut. So the edition belongs to the piece: which files it has depends on it. The table names for every piece the edition with which it came out when the folder was run again (200 pieces keep a list of editions, which run.py tries in turn). The older forms of emit_c41_smallT are taken by the switch C41_KIT, which the table sets (form 6 only in _v2); without it the program has its last form.

Some editions (c41_emit_follow, c41_emit_aberth, emit_c41_follow) change from one root finder to another as soon as one call takes longer than 12, 45 or 150 seconds, and keep the other one from then on. A few last digits depend on the number of the call at which that happened in the first run. Nearly always it was the first call or none; when the sums do not come out at once, run.py tries both. Where it was a call in the middle (20 pieces), the table names it: C41_AT=3 behind the program means at the third call, whatever the clock says. One piece more was found when the tables were closed: PM_uP47_vP37_h6_q10_q00_q10_q10_q11_q11 comes out whole with C41_AT=2 in the environment, C41_AT=2 bash make.sh C41T_PM_uP47_vP37_h6_q10_q00_q10_q10_q11_q11_P15 OUT; without it three of its 21 files may differ, and their published texts lie in the folder single-files-as-texts. So a slower or faster machine should change nothing but the time. If a piece of the bulk program comes out with a few other files P.. on yours, try C41_AT=2, 3, 4 and so on.

One closing file was changed afterwards. The closing file of the piece PPTV_tP1_vM15_h5_q01_q01 was cut into seven parts after it had been written (F0 to F6, and a short Final that joins them). The program here writes it in one piece, so run.py says for this piece that 14,725 of 14,733 files have the listed sum. The eight published texts lie in the folder single-files-as-texts.

Four tiles (PP_uM21_vM55_h6, PP_uM19_vM53_h6, PP_uM25_vM51_h6 and PP_uM9_vM45_h6) were written by an edition of the program that lies between those we have: at the smallest leaves it took no radius below 1e-14, where the later one goes down to 1e-28, and in the last tile it solved for the roots anew at other nodes. The table names the nearest program; it writes 403 of their 664 files as they were published. The published texts of the other 261 lie in the folder single-files-as-texts too; run.py names them when it has written a tile.

The piece PM_uP55_vP27_h6_q10_q11_q10_q11_q10_q01_q11 comes out with 84 of 91 files. In the first run no cell of a wider column had passed; here two small ones pass by a hair, and the program then plans with finer cells. The published texts of the seven other files lie in the folder single-files-as-texts.

The kind of a piece in data/pieces.tsv.zst says how its program was found: from the launch lines of the first runs, from the note that lay with the piece, or by trial. The run described at the end of this page has confirmed the programs by the sums of their texts.

97,553 number files (names/small-n1-data.txt.zst) need one table more. Such a file holds the numbers of one cell of a piece for small N1. The programs sn1 fill the lowest digits of every number from a small generator, and they begin to follow the roots of a cell from an earlier cell of the same column. In the first runs six processes shared the cells of a piece, so both things depended on the cells that a process had had before. data/cells.tsv.zst says for every cell how far the generator was and which points of the column had been followed; it was read out of the published numbers themselves. program/cells_apart.py computes every cell in a process of its own that begins exactly there. Where a root could not be followed in double precision, the first run had computed the cell with 50 digits: such a cell has the place -1 in the table and is computed that way again. A cell that is not in the table but holds smaller cells of it had not passed in the first run; it is cut without being computed. So these files come out byte for byte too, and the clock and the number of processes play no part. The oldest editions (sn1_v1 to sn1_v3) have neither the generator nor the column and need no line in this table.

## What was compared

When this page was closed, 2,044,540 of the 2,083,693 files (27,870 of 28,239 pieces whole) had been written once more by program/run.py, piece by piece, on several machines, and the SHA-256 of every written text had been held against data/sums.tsv.zst. Every one came out with the listed sum. The other 39,153 files were not finished at that hour. The folder was still being completed while it was run: a piece that had come out otherwise got its right program or its line in a table and was run again.

## Short names in the texts

Some texts carry the short name of the program part that wrote them in a plain comment (ttrRow5a, c41tiles1). The programs write these words because our texts have them; without them every sum would change. They have no meaning beyond that. fold2 is the name of a kind of leaf: two roots that run into each other.

279 of the files of this family come as texts, in the folder `single-files-as-texts`: this program writes them with other digits, or not at all. The page says above for each of the seven pieces why.
