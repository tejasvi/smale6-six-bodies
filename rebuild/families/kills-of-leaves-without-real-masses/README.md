# Leaves over which a quotient of two masses is never real

9,978 of the 10,323 modules `RT0A.Sg.K..` of input 3 come out of this folder byte for byte. As texts they take 420 MB packed; the tables here have 1 MB, since everything else is computed again out of the leaf files that the modules import.
The other 345 are texts, in the folder `kills-of-single-leaves-and-joins-as-texts`.

## What such a file says

A chart describes configurations near a double collision by six equations in six complex unknowns over boxes of three real parameters `(ut, r, tau)`. A root of a chart is one branch of its solutions, and its place is cut into leaves; a
leaf has a certificate, whole numbers which show that over its box there is exactly one zero near a known one (the files `C143L1.E4.L..`, folders `leaves-of-face-charts-from-box-and-root` and `leaves-from-best-trees-of-cuts`).
A file here takes some leaves of one root module. Theorem `dead_<root>_<leaf>` says: if the leaf is certified, then for every point over it with its relation between the masses the quotient `m5 / m1` has an imaginary part that is not
zero. So no point over the leaf belongs to real masses.

The quotient is `N / D` for two polynomials in the parameters and unknowns, in one of three forms. The proof is a sign test: the imaginary part of `N` times the conjugate of `D` keeps its sign over the leaf. For 923,270 of the
1,020,773 leaves the numbers of the certificate are good enough for the whole leaf (theorem `kk_..` with `posTc`). The other 97,503 leaves are cut into sub-boxes; each has 60 numbers of its own, the zero at its
centre, its slopes and twelve smaller radii (`RefTree2`), and a table of bounds for the slopes over the leaf belongs to the tree (`Ml`). Lean's kernel computes all tests (`decide +kernel`).

## How it is made here

`program/printer/` has the ten programs that printed these files first, as they were; only paths and names in comments are taken out. `program/kills.py` calls them for one file at a time: `trees()` looks for the tree of sub-boxes of a leaf and
computes its numbers, `exact_ml()` the bounds of the slopes in whole numbers; then it puts the text together. `data/files.tsv.xz` has a line for every file: which leaves of which leaf files, the form of the test, and for a leaf with a tree the
slack of its bounds. `data/charts.tar.xz` has the Lean texts of the 37 charts, out of which the programs read the equations.

`bash make.sh MODULE OUT` writes one file, `bash make.sh all OUT LANES` all of them; `python3 program/kills.py check SUMS OUT LANES` makes every text and holds its SHA-256 against a list (`module TAB sum`);
`python3 program/kills.py sums FILE OUT LANES` writes every text to a scratch file, reads it back and lists its SHA-256. `samples/` has four files, one of each form of the proofs; the leaf files for them lie in `data/leaves_of_samples.tar.xz`.

## What it reads

The leaf files whose numbers a file needs have to stand in `OUT` (`INPUTS.tsv`): 15,948 from the folder `leaves-of-face-charts-from-box-and-root`, 756 from `leaves-from-best-trees-of-cuts`; the file imports them. If one is missing, `make.sh`
names it and stops with code 3.

## What it needs, and how long it takes

Python 3.12 or later with numpy 2.5.3 (this numpy asks for it) on a processor with AVX-512. The last digits of the numbers depend on `numpy.linalg.solve`, and this on the processor; without AVX-512 the program says so and stops with code 3.
A file takes one to thirty seconds; all files together about six and a half hours of one processor.

## What was compared

All 9,978 texts were written by this program to files, read back, and their SHA-256 compared with the list of sources: every one is equal (Debian 13 with Python 3.13.5, numpy 2.5.3 and glibc 2.41, an AMD processor with AVX-512).

## Heads

The stored heads (`/-! .. -/`) name the program that printed the file; they stay as they are, so every text has the sum of the list of sources. Lean 4.35.0 with the Mathlib of this release; options of the command line
`--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles such a file, and starts no program.
