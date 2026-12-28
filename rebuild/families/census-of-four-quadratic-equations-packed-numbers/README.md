# Census of four quadratic equations, with packed certificates

The whole package `CN1P`: 1,529 Lean files, below statement 33 of the 39 (`D3ASM1.LastThmR23`). As texts they take 3.8 GB, and 1.8 GB packed, because they consist of long random-looking numbers. Here they are 1,000 lines of Python and a table of half a megabyte:

    bash make.sh MODULE OUT        writes OUT/<path of the module>.lean
    bash make.sh all OUT 8         writes all 1,529 files, 8 at a time
    bash make.sh names             the names of all modules

for example `bash make.sh CN1P.C.LNE12T_000 out`. `make.sh` reads nothing from outside of this folder.

## What the files say

Four masses are given, 1 and three positive numbers ρ = (ρ₀, ρ₁, ρ₂), and for each pair i j a cube root of unity z_ij. The system is

    y_i² = Σ_{j ≠ i} z_ij m_j y_j        (i = 0 .. 3, y complex, not 0),        g(y) = Σ m_i y_i³.

After a change of the unknowns only two of the six z_ij can differ from 1, z₁₃ = a and z₂₃ = b. These files treat four classes: 1w = (1, ω), w1 = (ω, 1), ww = (ω, ω), ww2 = (ω, ω²). They say (`ClassCensusNU`): g is not zero at any solution for which one of the four numbers |y_i|³ is at least 16 times another one. The folder `census-of-four-quadratic-equations-over-root-cells` treats the same equations over other boxes with other certificates.

* **Certificates**, `CN1P.L.<group>_<nnnn>`, up to 100 in a file, 118,779 in all. For one class and one box of ρ the file holds one long integer for each solution (15 of them, 14 in the class ww2): 116 fields of 64 bits with the centre, the first-order coefficients in the masses, the radii, an approximate inverse, and which test excludes the solution. The kernel computes the test `certP` on these integers and it answers yes: over the whole box every solution lies in one of the small boxes of the list, and there g is not zero, or no |y_i|³ is 16 times another.
* **Cells**, `CN1P.C.<group>_<nnn>`, up to 50 in a file, 15,664 in all. For each class the certificates of the parts of a cell are put together along the tree of halvings, so that the statement (`Off none a b .. []`: with no box left open) holds over the whole cell.

## How a text is made

A cell `k0_k1_k2` is the box 2^(k_t/8) ≤ ρ_t ≤ 2^((k_t+1)/8), with the ends of `data/ends.tsv`; 13 cells have a box of their own. `data/cells.tsv` has one line for each cell with the tree of each class: S = cut in half across the longest side, L = a certificate (`program/table.py`). That is all that is kept: every number is computed again from the class and the box.

The numbers come out of the program with which they were made first: `program/b3_cert_v2_thin.py` and `program/gk_aa_v1_copy.py`, their functions word for word (only the command line and the printing of another form of text are left out), and `program/packed.py`, which packs them. It finds the 14 or 15 solutions at the centre of the box by following paths in floating point, which only decides their order; then come Newton's method, the derivative in the masses and the inverse with 60 decimal digits, rounded to whole numbers, and from there on whole numbers only. So the bytes depend neither on the processor nor on the C library. `program/make_text.py` and `program/table.py` read the tables and write the text around the numbers.

The search that chose the trees is not repeated: it halved a box until the test held. Another search gives other trees and proves the same statement.

## Versions

Python 3 with numpy 2.5.3 and mpmath 1.3.0. Lean 4.35.0, Mathlib at commit 56a005855ea1; the files were compiled with `--threads=1 -DElab.async=false` and set their other options themselves. While compiling Lean reads nothing but its imports.

A file `L` takes about half a minute, a file `C` a second; all files together some ten processor hours.

## What was compared

* All 1,529 files were written by `make.sh` of exactly this folder in a bare Debian 13 (Python 3.13.5, C library 2.41, numpy 2.5.3, mpmath 1.3.0, no network) and compared by SHA-256 with the list of the Lean sources: every one is the same.
* In 160 of the certificate files, at least three of every group that has so many, the results of numpy's solver were disturbed at random in their last digits, as another machine might give them: all the same.

## What hangs on the system

numpy solves small linear systems while the paths are followed; that decides only in which order the solutions are found. In cells with two equal masses two unknowns are equally large, and the text names the first of the largest ones; `program/certificate.py` therefore rounds the absolute values itself, because C libraries differ in the last digit.

## What does not repeat

Nothing known.
