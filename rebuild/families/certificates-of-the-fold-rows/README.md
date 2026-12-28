# Certificates of the fold rows

This folder writes 282,932 Lean files of the package `W0AB`: all files that hold certificates (`MAP.tsv` has the four kinds; `names/W0AB_K.txt` lists the names of the fourth). They are used in input 3, below the module `X12HD.Dg39_3a521155`. As texts they would take 43 GB packed, the table takes 0.2 GB.

## What a file says

A certificate `c<i>` belongs to a small box of three parameters (the comment line above it names the box in units of 2^-80). It says: at every point of the box a system of polynomial equations has a solution whose coordinates, real and imaginary part apart, differ from given polynomials in the parameters by at most given radii. The 6, 11 or 26 unknowns of the system describe one solution of the equations of the problem, two of them close to each other, or a cluster of five. The numbers are

* `_pc`, `_h`: centre and half widths of the box, scale 2^64;
* `_Xn`, `_X`: the polynomials of the unknowns (Taylor coefficients in the three parameters);
* `_Yn`, `_Y`: polynomials of an approximate inverse of the matrix of derivatives;
* `_rR`, `_rI`: the radii for the real and the imaginary parts;
* `_HC`, `_A2`: rectangles that hold the values which the files above read.

Theorem `c<i>_ok`: the check of the Lean library (`checkC`, `checkB`, `checkPB`, `checkCl` or `checkC0`) answers `true` on these numbers, computed by the kernel (`decide +kernel`). What this answer means is proved once in the library, for example `W0AB.checkC_env` (one solution), `W0AB.checkPB_env` (two) and `W0AB.checkCl_env` (five).

## How they are made

`bash make.sh MODULE OUT` writes one file, about .3 seconds; `bash make_many.sh NAMES OUT LANES` the modules named in the file `NAMES`, one a line; `bash make.sh --all OUT LANES` all of them (some 105 GB of text); `bash make.sh --sums LANES` writes only the SHA-256 of every text. Nothing from outside this folder is read.

A certificate is a function of its box and of one approximate solution at the centre of the box. The table `data/table.zst` keeps for each certificate the polynomial system, the degrees, the box, nine digits of the solution (or nothing where the certificate before it leads to it) and the few places where a saved number differs from the computed one by rounding. `program/fold_certificates.cpp` does the rest: Newton's method in double precision, then Taylor polynomials in whole numbers, exactly as in the Lean library. The words of a file between its certificates stand in the table as they are. `data/programs` are the polynomial systems as lists of steps, taken from the Lean library.

The table is cut into pieces of 120 files; `data/index.tsv` says which piece holds a name.

The program can also read a text back into a table line (way `read`); that is how the table was made. It prints saved numbers; it is not the search.

## Where the numbers came from

They were searched: a program came to each box from its neighbour by Newton's method. The rounding of that way is not repeated here, which is why some certificates close to t = 0 carry long lists of differences.

## Versions

A C++17 compiler on an x86-64 processor (tried: g++ 15, `-O3 -march=x86-64-v3 -ffp-contract=off`), zstd 1.5. Plain double operations in a fixed order, no library: the same text on AMD and Intel processors. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known. Every text of the table was compared with the saved text byte for byte when its line was made.
