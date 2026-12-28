# Links between boxes of masses, written again from rough starts

All 5,937 modules `C143L2.LK..` (2,978) and `C143L2.LF..` (2,959) of input 20 come out of this folder byte for byte, 3,368,360 certificates in all. As texts they take 4.4 GB packed, because the
digits of the certificates do not fold up; the tables here have 24 MB.

## What such a file says

For a pair of masses `(m2, m3)` some 230 solutions of six equations in six complex unknowns are known. `BoxCertified` says that a list of tubes holds every nondegenerate zero at each point of a box of masses,
and that, for every `m5 > 0`, the determinant `kDetM3` is not zero at the solutions over the box whose two numbers p2 and p3 have different cubes and are not both real. An `LK` file has one to four links: at a mass point that two boxes share it lists a certificate for each of these solutions, the kernel checks the lists (`checkAllSheetTrees .. = true`,
`by decide +kernel`), and theorem `link` concludes: if the one box is certified, so is the other. An `LF` file has such lists for one mass point alone; its theorem `pxlink` says that, if the box before is certified, the tubes of the
lists hold every nondegenerate zero at this point (`SeamComplete`).

A certificate is one natural number with the packed fields: chart (0 to 3), kind of the exclusion, solution, six radii, inverse of the matrix of derivatives, at scale 2^60.

## How it is made here

`data/skeletons-NN.tar.xz` has the texts with a mark in the place of every certificate, `data/rows-NN.tsv.xz` one word a certificate: chart, kind, exponent of the radius and a start for the solution, for 97 of 100 of them with one or two digits a number.
`program/links.py` computes the rest:

* the solution by Newton's method from the start, in double precision first, then with at least 113 bits (`points.c`, or whole numbers in Python), rounded once at the end;
* the inverse at the solution, its columns multiplied by powers of `1 / m3`;
* a radius as the size of its unknown times 10^-6 to 10^-10, one exponent a certificate. For 87,000 certificates single numbers stand in the table as they were found, mostly radii that the test had made larger; 8,700 near a double solution are kept whole.

`bash make.sh MODULE OUT` writes one file, `bash make.sh all OUT LANES` all of them; `python3 program/links.py check SUMS LANES` makes every text and holds its SHA-256 against a list (`module TAB sum`); `python3 program/links.py sums OUT LANES` writes every text to a scratch file, reads it back and lists its SHA-256.

## What it needs, and how long it takes

Python 3.9 or later and nothing else. A C compiler with 113-bit numbers (`__float128`: gcc or clang on x86-64) makes it fast, half a second for an `LK` file and 25 minutes of one processor for all; without one the same
steps run in Python, seven seconds for an `LK` file and two for an `LF` file, with the same result. No step depends on the processor: the double precision only looks for the way to the solution, and every operation of it is a plain one. The folder reads nothing from outside of itself (`INPUTS.tsv`: none).

## What was compared

All 5,937 texts were written by this program to files, read back, and their SHA-256 compared: 2,978 with the list of sources, 2,959 with `data/new_sums.tsv` (next section); every one is equal (Python 3.13.5, `points.c` compiled by gcc 15.2). 17 files
drawn over all of them also in Python alone, without the compiled part: the same.

## Heads

The stored heads (`/-! .. -/`) name the program that printed the file and the short sums of its records; they stay. In the 2,959 `LF` files the head also named the places of two records; these were taken out (same number of lines, nothing else
changed). So these texts have a neutral head and another sum than in the list of sources: `data/new_sums.tsv` has module, sum in the list, sum of the text as this program writes it. The theorems are the same, the stored head and with it the sum of the compiled file are not.

Lean 4.35.0 with the Mathlib of this release. The options of the command line were not noted for every file (question mark in the map; the large texts set `Elab.async` themselves). Lean reads nothing but the imported files while it compiles such a file, and
starts no program.
