# Certified leaves of face charts, from the best tree of cuts

3,482 of the 250,733 modules `C143L1.E4.L..` of input 3 come out of this folder byte for byte, 271,075 leaves in all. As texts they take 863 MB packed; programs and tables here have 1 MB.
The other 247,251 modules come out of the folder `leaves-of-face-charts-from-box-and-root`.

## What such a file says

The same as in that folder. A chart describes configurations near a double collision by six equations in six complex unknowns over boxes of three real parameters `(ut, r, tau)`. A root of the chart is one branch of its
solutions; a tree of cuts divides the parameter box of a cell into leaves. A file holds up to 96 leaves of one root, and for every leaf a certificate of 642 whole numbers at scale 2^80: the box, the zero at its centre,
twelve radii, the slopes of the zero, an approximate inverse of the matrix of derivatives and the slopes of this inverse. Theorem `c<i>` says that the test `leafBool2` answers yes on leaf `i`; Lean's kernel computes it.

## How it is made here

**2,978 files, 247,171 leaves.** A first search cut a box in two whenever its test failed. For 840 roots a second search gave fewer leaves: `program/cuts.cpp` tries every box that comes out of the cell by halving and picks
the tree of halvings with the fewest leaves by dynamic programming. It then writes the certificate of every leaf, the zero by Newton's method in quadruple precision, the rest in double precision, and holds
it against the test in whole numbers. `data/search.json.xz` has the 12 charts and 14 cells as the search reads them; `data/texts.tsv.xz` has for every root the limits of the cuts and for every file which leaves of the run it holds.
`program/trees.py` runs the search, takes the rectangle of the root from all its leaves and writes the texts.

**504 files, 23,904 leaves.** They belong to the first search, which `program/leaves.py` repeats out of boxes and starts, as in the other folder. In 2,546 of these leaves the last digits are others than the program computes; which
setting gave them is not known, so `data/<chart>.tsv.xz` has the 68,014 numbers as differences, all of them below 6e-15.

`bash make.sh MODULE OUT` writes one file, `bash make.sh all OUT LANES` all of them; `python3 program/trees.py check SUMS LANES` makes every text and holds its SHA-256 against a list (`module TAB sum`);
`python3 program/trees.py sums OUT LANES` writes every text to a scratch file, reads it back and lists its SHA-256. `samples/` has five files, one of each kind.

## What it needs, and how long it takes

Python 3.9 or later, and g++ on an x86-64 processor with a fused multiply-add and AVX2 (since about 2013).

The last digits of the certificates depend on the order in which the compiler puts the operations. So `program/` has the search also in the four compiled forms that wrote the files, as assembler text (`cuts_A.s.xz` to `cuts_D.s.xz`);
g++ only links them, with libquadmath and the library of GMP, which its packages bring along. The head of `cuts.cpp` has the compiler (gcc 15.2) and the options of every form. The quotient of two complex numbers comes from the
compiler's own library, which differs from one system to the next in the last digit; `quotient.cpp` takes its place.

Forms A, B and D (2,516 files) were compiled for processors with AVX-512. Where the processor has none, `program/split_wide.py` first rewrites their text: every operation on 512 bits becomes two on 256 bits, in the same
order, with the registers that are missing kept in memory. The digits stay the same, the search takes twice as long. `NO_AVX512=1` in the environment does this on any processor.

A file takes three seconds to about a minute and a half, since the whole tree of its root is searched; all files together take 1 hour and 45 minutes of one processor,
because each root is searched once (2 hours and 45 minutes without AVX-512).

The folder reads nothing from outside of itself (`INPUTS.tsv`: none).

## What was compared

All 3,482 texts were written by this program to files, read back, and their SHA-256 compared with the list of sources: every one is equal (Debian 13 with Python 3.13.5, g++ 14.2 and glibc 2.41). This was done twice, with the forms as they are on a processor
with AVX-512, and with `NO_AVX512=1`; for the rewritten forms the assembler, limited to AVX2, FMA and BMI, takes every line.

## Heads

The stored heads (`/-! .. -/`) name the programs that printed the file; they stay as they are, so every text has the sum of the list of sources. Lean 4.35.0 with the Mathlib of this release; options of the
command line `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles such a file, and starts no program.
