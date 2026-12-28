# Certificates of second order

484,390 Lean files, 14.4 GB of text, out of a program of 44 KB and 80 MB of data. 483,614 of them hold one certificate each and 568 the equations of a chart; the text of the other 208 is one line that imports the certificate of the same name.

## What such a file says

A chart describes a part of the space of the masses by three real parameters lam, p1, p2. The place in the middle is rho2 = 1, rho3 = 1, tau = 0: in the patch T tau = lam^2, rho2 - 1 = lam^2 p1 and rho3 - 1 = lam^2 p2, in the patch U rho2 - 1 = lam^2, tau = lam^2 p1 and rho3 - 1 = lam^2 p2. There the positions solve n equations F1 = .. = Fn = 0 in n complex unknowns:

- n = 7 in the charts for one solution (`corner_..`, `bu_..`, `xkill_..`).
- n = 12 in the charts for two solutions that come close to each other or meet (`cluster_..`, `dpcl_..`, `tube_..`). In one coordinate, w from a number w0 of the cell, both solve q(w) = w^2 - s w + p = 0. The other coordinates are the same for both or linear in w. The unknowns are s, p and these coefficients, so one solution of the twelve equations stands for the pair, also where the two meet.
- n = 22 in the charts for four solutions (`pairband_..`). Over the two values of w a second coordinate z solves a quadratic equation too, whose coefficients are linear in w; the other coordinates are combinations of 1, w, z, w z.

The trees of the equations stand in the modules `EQCZ.TMD.*` (folder packed-certificates-of-the-inner-corner, which also holds the certificates of first order for lam below 1/64), those of the charts `tube_..`, `pairband_..` and `xkill_.._m3k2` in the modules `TM2OX.G3D_..`, `TM2SX.G3SD_..` and `TM2SX.M3K2..D0` of this folder.

A certificate belongs to a box of the parameters, middle `pc` and half widths `h`. For every deviation q with |q_t| <= h_t it names a centre: for each unknown a polynomial of degree 3 in q, and a radius for its real and one for its imaginary part. The theorem `all_sound` (`TM2O.GCertOKQ`) says for every such q:

- exactly one solution of the n equations lies in the box with these radii around the centre;
- at a solution in this box a further expression `kT` of the chart has the two properties that the certificate names (in the head after "kills"): `t1` = it is not real, `mu` = its real part has the sign that excludes one of the two orders of bodies (negative in the first, positive in the second place), `none` = nothing is claimed. In 2,528 certificates the head still names mu, but the certificate itself claims nothing there. The charts with n = 12 and n = 22 have no such expression.

The kernel computes the test `TM2O.pcheckQ` (`TM2S.pcheckQS` where the equations are given as a list of operations) on the numbers and it answers yes (`c0_pck`). With them the files above exclude the solution or hand it on.

| names | files | charts |
|---|---|---|
| QR<k>M<m><patch><form>_.. | 217,104 | corner, lam from 1/64 to 1/8, k = 1 to 7 a part of this range; m = 1, 2, 3 the class; PLAIN, PLSE, PLSD, COLL four forms of the unknowns |
| Q5EM.., Q5DM.., QTa.. and all other names with corner charts, also TM2OX.Q.. | 208,592 | the same charts for lam from 0 to 7/32: what lies above 1/8, and boxes that were done again in smaller parts |
| QL<l>M.., QF.. with TLSC or TTSC in the name | 11,750 | corner, two further forms of the unknowns (LSC, TSC) |
| QB.. | 10,762 | four charts `bu_..`: the corner blown up once more, lam below 1/64 |
| QXM.. | 1,402 | further charts `xkill_..` of the corner, lam below 1/64 |
| TM2SX.M3K2M<m><patch><side>_.. | 8,920 | the charts `xkill_.._m3k2` of the corner: the coordinates written with powers of lam up to the third, lam below 1/64 |
| QCHP.., QCCV.., QCL.., QCDPCL.., QF2DPCL.. | 12,791 | n = 12, charts `cluster_..` and `dpcl_..` |
| TM2OX.G3C_.. | 11,867 | n = 12, charts `tube_..`: along the curves where two solutions meet, lam from 0 to 3/16 |
| TM2SX.G3SC_.. | 426 | n = 22, charts `pairband_..` |
| TM2OX.G3D_.., TM2SX.G3SD_.., TM2SX.M3K2..D0 | 568 | the equations for TM2OX.G3C, TM2SX.G3SC and TM2SX.M3K2 |

(The letters in the names say in which of the runs a box was done.)

## Use

    bash make.sh QR3M1UPLSD_r1204 OUT

writes OUT/QR3M1UPLSD_r1204.lean. It takes a second or two, most of it for the compiler. It needs a C++ compiler with the library GMP, zstd and Python 3 without any package. CXX=... and PYTHON=... name others than g++ and python3.

    python3 -B program/write_texts.py NUMBERS WORK OUT MODULE MODULE ...      or @FILE with one module a line

writes many files in one call; NUMBERS is the compiled numbers.cpp, WORK an empty folder. A certificate takes .1 to .2 seconds of one processor (n = 22 half a second), all of them 20 processor hours. Every certificate is held against the first 8 digits of its SHA-256; one that came out otherwise would be named, and the program would end with code 3. The folder needs nothing from outside (INPUTS.tsv: none).

## How a certificate comes out

The text is a fixed frame around one long number that packs 7 + 42 n + 16 n^2 whole numbers at the scale 2^80 (1,085 for n = 7). Stored are the box, a start value for the solution at its middle (ten bits for each unknown) and the radii. The program (program/numbers.cpp) computes the rest:

1. Newton's method from the start to the solution at the middle of the box.
2. With d = h / 1024 the solution at 26 points around the middle, in 13 directions, and the inverse of the matrix of derivatives at the six of them on the axes.
3. The terms of second and third order of the centre are least-squares fits to these solutions; the inverse gets a linear term as a difference quotient.
4. Everything is rounded to whole numbers at the scale 2^80.

For the certificates whose equations stand in this folder (`TM2OX.G3C_..`, `TM2SX.G3SC_..`, `TM2SX.M3K2..`) steps 2 and 3 are shorter: second-order terms and inverse come from differences with the step 10^-15 in 60 digits, those of third order are zero there. In 2,172 files `TM2OX.G3C_..` (test 3, 5, 256, 120) the step is 10^-12 and the terms of third order come out of the same points.

The radii are the first ones for which the test passes; their search with whole numbers would take most of the time, so they are stored.

The third-order terms divide differences by d^3, so their last digits hang on the rounding inside the computation. With the steps 10^-15 and 10^-12 numbers.cpp repeats the first program up to the last digits of some terms of second and third order; for these the table holds the small differences (2,180 certificates, 101,684 numbers, none larger than 241 units of 2^-80). The numbers were found with Python and mpmath with 45 digits (60 digits for the short steps). numbers.cpp does the same single steps in the same order and rounds as mpmath does (153 or 203 bits, ties to even; the comment at its beginning says where it is otherwise), with the whole numbers of GMP. So the bytes do not depend on processor, compiler or version.

## What is in the folder

- program/numbers.cpp: the numbers; systems.py: the equations as a list of operations, for the modules with equations also their derivatives; write_texts.py: the texts, with a description of the tables
- data/systems/: the equations F of 2,195 systems and their derivatives as formulas; data/charts.tsv: 429 files of cells that the heads name, with the system that belongs to each; data/cells.tsv.zst: 110,907 cells with the words that the head says of them; data/records/: a line for a certificate; data/links.txt.zst; data/modules/: the modules with equations, stored as they are (two of them, TM2SX.M3K2M1UBD0 and TM2SX.M3K2M3UOD0, count among the hand-written files)
- samples/: seven texts as make.sh writes them

## Versions and what repeats

All 484,390 files were written by this program and compared: every one is byte for byte the text that Lean compiled (AMD processors, Zen 4; Python 3.13.5; numbers.cpp compiled by g++ 15.2 with GMP 6.3). 3,523 of them, spread evenly over the list, were written once more on an Intel processor (Sapphire Rapids) and came out the same; so did 249 in a bare Debian 13 (g++ 14.2, no network), one of each kind of names, each by make.sh.

The makers' own functions, in Python with mpmath 1.3.0 and sympy 1.14.0, were run beside the program for four certificates with n = 7; they gave the same 1,085 numbers, the radii included.

The first comment of a text names its maker and the program that printed it first, and the number of its line in a table; Lean keeps such a head inside the compiled file.

## What Lean reads while it compiles such a file

Only the imported modules. No data file. Lean 4.35.0 with -DElab.async=false (it stands in the texts too).
