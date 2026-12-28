# Records of leaves near the class points (inputs 24 to 27)

10,150 Lean files `S0EREC.E<zone>m`, `a`, `q`, `cm`, `pq` with 85,107 leaves. The setting is the one of the folder `leaves-and-zones-near-class-points-as-texts`: a light mass `m1 = s^2`, `0 < s <= 1/128`, the parameters `A = (m2 - m3) / ((1 - m1) m1)`, `Tau = (1 - t^3) / m1`, `p = 3 A + i Tau`, and a class point `pE`, a value of `p` at which a light body escapes in the limit `s = 0`. A zone is a disc of `p` round one class point. It is covered by leaves, small boxes in three parameters, and every leaf has a record.

`bash make.sh MODULE OUT` computes the records of all leaves of the module anew and writes the text. The text is the same byte for byte as the one of the proof (grade A). `make.sh` holds it against `data/sums.tsv` at the end; where numpy, its kernels or the processor give other last digits, it says so and ends with code 3.

## What a record says

The box of a leaf is a product of three discs, so that the statement also holds for complex values of the parameters:

- chart B, `|p - pE| <= 28 eps^2`: `eps = s^(2/5)`, `(p - pE) / eps^2`, `A`;
- chart A, the rest of the zone: `eps_A`, `m`, `A`, where `eps_A^2 = p - pE` and `eps_A^5 m^3 = s^2`.

The theorem `ok` of a leaf (`ebRecDOK`, `eaRecDOK` in chart A, `ebPairRecOK` with a pair; `e0RecOK` and `c0RecOK` in the two double zones, there with `okP`, `okS` for a pair) is a test in whole numbers, evaluated by the kernel. The theorems `symR`, `symE`, `symC`, `symK` and their like say that the straight-line programs in the test are the equations. Together (`D3PTM.EB.ebRecD_sound` for chart B) they give, at every point of the box:

1. a solution of the common system of eight equations in its tube; its first six numbers are those of the class point;
2. for each of the five classes a solution of the system of five equations of the class, in a tube of its own;
3. the five solutions are pairwise different (`eps` not zero);
4. none of them is the configuration looked for: each passes a test that no configuration can pass, the quotient of two numbers is not real, or it is smaller than 9 in absolute value.

In the zones `E405` and `E406` two classes meet at one point: the common system has seven equations, its first five numbers are those of the class point, and there are ten solutions.

## How a record comes about

`data/leaves.tsv` holds one line a module: name, kind, class point, and for every leaf its name, its box and one more word.

1. The numbers at the class point stand in `data/points` with 38 digits. They give the start values in the middle of the box; in chart B one unknown runs through the five roots of an equation of degree 5. `data/starts.txt` holds these roots (a key, then five complex numbers as they stand in memory), because the last digit of `numpy.roots` depends on the C library and on the version of LAPACK; `data/starts.json` holds the square and cube roots of chart A, the absolute values and the turns for the same reason. Where the start does not lead to the solution, it is carried along from mass zero in 8 or 16 steps. That number is the last word of a leaf; `8f` stands where the five starts first go a detour, because two of them would run into the same solution.
2. Newton steps in floating point follow the solution from the middle out to 16 x 16 x 16 points on the edge circles of the three discs. A discrete Fourier transform gives polynomials of degree 6, rounded to multiples of 2^-60.
3. From there on everything is whole numbers: approximate inverse, radii, separation of the classes, the last test. The same tests are what the Lean kernel evaluates.
4. `program/text.py` packs the numbers and writes the file. The numbers of the exponent patterns come from `data/patterns.json`; the programs of the two double zones from `data/programs.txt`, both copied out of the Lean sources.

Kinds in the table: `B` five single solutions in chart B, `P` a pair and three singles in chart B, `A` five single solutions in chart A; `C`, `Q`, `D` the same for the two zones with ten solutions.

## What has to be there

Linux on x86-64 with AVX2, Python 3.13 or later, numpy 2.5.5 (the wheel with its own OpenBLAS 0.3.34), mpmath 1.3.0, sympy 1.14.0. Tried on two AMD processors, with Python 3.13.5 on Debian 13 (C library 2.41, numpy 2.5.5) and with Python 3.14.4, C library 2.43 and numpy 2.5.3: the same bytes. `PYTHON=/path/to/python bash make.sh ..` names the interpreter.

The long products of packed whole numbers take most of the time. With a C compiler (`cc`, or the one that `CC` names) `program/leaf/product.c` does them; it is compiled at every start into a temporary directory, which goes away again. Without a compiler they are done in Python, through `gmpy2` when it is installed. The numbers are the same in all three ways; without a compiler a file takes about three times as long.

`make.sh` sets the kernels of the number library (`OPENBLAS_CORETYPE=Haswell`, one thread) and switches the wider vector instructions off. This matters for the kinds `B`, `P` and `A`: their Newton steps solve 8 x 8 systems with LAPACK, and with other kernels the last digit of some coefficients differs. The kinds `C`, `Q` and `D` use `program/leaf/newton_fixed_order.py`, in which every operation stands in a fixed order, so they do not depend on the kernels.

The zone leaves `S0EREC.E<zone>n`, `p`, `b` (the folder `leaves-and-zones-near-class-points-as-texts`) compare numbers with these files and are made for the published bytes. A file for which `make.sh` ends with code 3 does not belong under them.

## What it reads

Only its own folder (`INPUTS.tsv`: none). `data/leaves.tsv` the boxes, `data/points` the class points, `data/starts.txt` and `starts.json` the start values, `data/patterns.json` the numbers of the exponent patterns, `data/programs.txt` six node lists, `data/sums.tsv` the first 32 digits of the SHA-256 of every text.

## Time

Ten to twenty seconds a leaf for `B`, `P` and `A`, about 25 seconds for `C`, `Q` and `D` (one processor, with a C compiler); most files have five or ten leaves. 400 MB of memory.

## What was checked

All 10,150 files were written once more by the programs of this folder and compared: every one is the same byte for byte as the text of the proof. The files of the kinds `A`, `D` and `Q` and 1,514 others were written with this edition, the rest with the one before it; the two differ only in the start values of `A`, `D` and `Q`. 2,825 files of all kinds, among them all of `A`, `D` and `Q`, came out the same under C library 2.43 and numpy 2.5.3 as well. In a bare Debian 13 with the system's Python, numpy 2.5.3 and gcc 14.2, `make.sh` gave the right text for 32 names taken by lot and for 11 more names in three ways: on the processor as it is, without AVX-512, and with a second cache of 512 KB. `samples/` holds three files.

## What Lean reads while it compiles such a file

Nothing but the imported modules: the pattern files `S0EREC.Sym..`, `PairSym..` and, through them, the library files `S0EREC.LibV3`, `EALibV1`, `EC0Lib..`; `PairFastV1` for the pairs. The options stand in `MAP.tsv`.

## Stored heads

The first comment of a text (`/-! .. -/`) names the program that printed it; the compiled file holds the same comment. `program/text.py` writes these words.
