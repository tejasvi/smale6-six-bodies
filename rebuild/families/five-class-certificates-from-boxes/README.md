# five-class-certificates-from-boxes

Lean texts of 104,733 files, some 90 GB of text, out of 5 MB of tables.

**What they say.** They bound solutions. In one chart of the equations four of the ten unknowns, d_0 to d_3, may become large together. If solutions ran to infinity with these four of comparable size (|d_j| <= 16 |d_i|), then their leading terms y_i (with y_i^3 in the place of d_i) would solve

    y_i^2 = sum over j != i of z_ij M_j y_j      (i = 0, 1, 2, 3; M = (1, m0, m1, m2) the masses; every z_ij a cube root of unity)

and also g = y_0^3 + m0 y_1^3 + m1 y_2^3 + m2 y_3^3 = 0. Up to the change of y_i into c_i y_i (c_i^3 = 1) and complex conjugation there are five patterns z, the five *classes*: z_13 = a, z_23 = b and all others 1, with (a, b) = (1, 1), (1, w), (w, 1), (w, w), (w, w^2), w = exp(2 pi i / 3); in the names 11, 1w, w1, ww, ww2.

A certificate treats one class over one box of masses. It lists all nonzero solutions of the four equations (15, for the class ww2 14), each with a Krawczyk record that is good for the whole box, or with a joint record for two solutions that fall together somewhere in the box. For each of them it shows that g is not 0 or that the four |y_i| are not of comparable size. The kernel of Lean checks this in integers. So over the box the census of this class holds (`ClassCensus`), and where all five hold (`Five5`), the solutions of the chart with d_0 to d_3 of comparable size stay bounded (over a compact set of positive masses).

**Nothing is searched and no certificate is kept.** A certificate is a function of its box: the program finds the solutions by a homotopy, improves them by Newton's method with 60 digits (50 for the thin layers) and rounds everything to 80 binary places. So the tables hold only the boxes, and these mostly as "one half of the box above".

## Use

    bash make.sh R1PFar.T00313.C0 OUT           writes OUT/R1PFar/T00313/C0.lean
    python3 -I program/leaves.py data R1PFar.T00313.C0 OUT task         all files of this task

Python 3 with numpy and mpmath. PYTHON=... names another python. The rows, joins and tables (data/others) need only the standard library.

Seconds a file: 10 to 15 for a file with about 16 certificates, 1 for each thin layer, less than 1 for all others. All files together took 690 processor hours on machines with all hardware threads busy (there a file takes about twice as long as on an idle one); the 5,116 trees and the 2,414 files of data/others a few minutes.

This folder needs no text from outside (INPUTS.tsv: none).

## What is in the folder

- program/affine_forms.py: affine forms with integer coefficients, the Krawczyk test, the same integer arithmetic as the Lean definitions HA1.GK (KrawAA, AF, Expr, Slope3)
- program/class_certificate.py: all nonzero solutions of one class at one box
- program/cluster_certificate.py: two solutions that fall together
- program/lean_text.py: the text of a certificate
- program/leaves.py: the files T<task>.C<j> and T<task>.Tree; data/trees holds one line a task (first box, tree, classes)
- program/layers.py: the files R1EW1.GF; data/layers.txt.xz holds one line a file
- program/fill.py: the other files of these packages (rows of columns, tables of cuts, joins, eight files with certificates of an own form) from templates and tables in data/others
- samples/: three texts as make.sh writes them

## Where the data come from

The trees were found by a program that halves a box along its longest side (in the logarithm) until every class is settled that the cones of masses through this box still need. That search is not needed any more: the trees are its result. For six packages the tables were made from the result files of the search, for the others they were read back out of the Lean texts. Then every tree file (5,116) was written by this program and its SHA-256 compared with the published list of Lean texts: all the same. The tables of the thin layers and of the other files were made from the texts, and every text was written again and compared.

## Versions and what repeats

Written with Python 3.14.4, numpy 2.5.3, mpmath 1.3.0 and the C library glibc 2.43. Only the start values of Newton's method are floating-point numbers, so the texts should not depend on any of this, and where it was tried they did not: Python 3.14.11 with numpy 2.5.4 and glibc 2.41; six kernels of OpenBLAS (Haswell, Zen, SkylakeX, Cooperlake, Sapphirerapids and the default); numpy without AVX-512. No setting is needed. CHECKED.txt says how many files were compared under which conditions.

## What Lean reads while it compiles such a file

Only the imported modules (packages R1FC, R1PC, P1B4H1, B4ER1, P1B4MIX1, RWKB4T). No data file, no planner.

## The comment at the head of a file

Lean stores the comment /-! .. -/ in the compiled file. It names the program that wrote the file and a working name of its maker. It is kept as it was, because the compiled file would be another one without it. program/leaves.py and program/layers.py hold these lines for that reason only.
