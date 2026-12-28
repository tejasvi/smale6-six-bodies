# Census of four quadratic equations over root cells

The whole package `RWKB4T`: 424,153 Lean files, below statement 33 of the 39 (`D3ASM1.LastThmR23`). As texts they are some 500 GB. Here they are one program and two tables of 11 MB:

    bash make.sh MODULE OUT        writes OUT/<path of the module>.lean

for example `bash make.sh RWKB4T.QE1.R1_10_14.Cww2.L out`. `make.sh` reads nothing from outside of this folder.

## What the files say

Four masses are given, 1 and three positive numbers ρ = (ρ₀, ρ₁, ρ₂), and for each pair i j a cube root of unity z_ij. The system is

    y_i² = Σ_{j ≠ i} z_ij m_j y_j        (i = 0 .. 3, y complex, not 0),        g(y) = Σ m_i y_i³.

After a change of the unknowns only two of the six z_ij can differ from 1, z₁₃ = a and z₂₃ = b, and five *classes* are left: 11 = (1, 1), 1w = (1, ω), w1 = (ω, 1), ww = (ω, ω), ww2 = (ω, ω²). The *census* of a class at ρ, `ClassCensus`, says: g is not zero at any solution whose four numbers |y_i|³ differ at most by the factor 16. The *full census*, `ClassCensusAllT`, says it for every solution.

* **Certificates**, one leaf in a file (`<family>.R<k0>_<k1>_<k2>.C<class>.L<path>`) or up to 60 leaves in a pack (`.K<j>`). For one class and one small box of ρ the file holds truncated Taylor series for the solutions and for approximate inverses, and radii. The kernel computes the test `certT` on them and it answers yes: every solution over the box lies in one of the small boxes of the list, and there g is not zero, or the condition on the |y_i| fails. Other forms of the test: `certCl`, `certClK` with records for pairs of close solutions; `certTE`, `certTEL`, `certTELP`, `certTELK` with *escapers*, small boxes in which a zero of g is left possible (`EscNGT`).
* **Wrappers** (`.W`): for every leaf of a root cell the statement that its certificate gives, round the centre and over the exact box.
* **Root files**: the leaves put together along a tree of halvings, so that the statement holds over the whole root cell, `QE1A` to `QE4A` for the census (`root_C..`; `root_CpC..` where the boxes of a list are left out), `QF1` to `QF3` and `QH..` for the full census (`root_FC..`).
* 31 general files (definitions, soundness of the tests, trees) and 233 files of other forms; these 264 texts, eight wrappers and one pack lie as they are in `data/texts.tar.xz`.

## How a text is made

A root cell `R<k0>_<k1>_<k2>` is the box 2^(k_t/8) ≤ ρ_t ≤ 2^((k_t+1)/8), ends rounded to multiples of 2^-28. Every digit of a path halves the relatively widest side: 0 the lower half, 1 the upper half (`program/boxes.py`). `data/cells.tsv` says for each of the 36,572 cells which leaves there are, of which kind, with which degrees, how they are divided into packs, and which form of the program and which processor setting made them (`program/table.py` explains the columns). `data/rootfiles.tsv` lists for each root file its wrappers and classes. Wrappers and root files need no arithmetic but the boxes; they need no numpy. `python3 program/names.py` prints the names of all 424,153 files.

The certificates come out of a Newton search in floating point, rounded to integers in units of 2^-80. The files were made on two kinds of processors, Intel with AVX-512 and AMD without it, and numpy's linear algebra (OpenBLAS) gives other last digits on each of them. `program/steps.py` writes all matrix steps (long sums, products of small matrices, the inverse, the solving of four equations) out in a fixed order for both kinds, and the program calls OpenBLAS nowhere; `data/cells.tsv` says for every cell which kind made it. So the program gives the same bytes on every x86 processor with AVX2 (AVX-512 is not needed), with any version of OpenBLAS, and without any setting.

## Versions

Python 3.14.4, numpy 2.5.3, mpmath 1.3.0. Python 3.13.5, 3.12.13 and 3.10.20 (this one with numpy 2.2.6) gave the same bytes, and so did the C library 2.41 beside 2.43. Before Python 3.13 `math.fma` is missing and is replaced by exact fractions: a one-leaf file then takes three times as long, a pack up to twelve times. Lean 4.35.0, Mathlib at commit 56a005855ea1; the files were compiled with `--threads=1` and set their other options themselves. While compiling Lean reads nothing but its imports.

A one-leaf file takes about half a second, a pack half a second for each leaf (up to half a minute), every other file a tenth of a second. Leaves of one kind and one form can be made in one process (`numbers` in `make_text.py`); a full run takes some 500 processor hours.

## What was compared

Every comparison is one of whole texts, by SHA-256, with the list of the Lean sources.

* All 79,227 files without numbers of their own (wrappers, root files, stored texts): the same.
* Certificates: 346 files, one of every kind that the tables know, in a bare Debian 13 (Python 3.13.5, no network); 500 drawn by lot on an Intel processor; 500 drawn by lot on an AMD processor whose AVX-512 was hidden from numpy: all the same.
* All 424,153 files were written by exactly this program out of these tables, on AMD and Intel processors with AVX-512, and every one is the same.
* A second hand drew 36 files by lot and wrote each of them twice, in a bare Debian 13 made to look like an ordinary PC (without AVX-512, and with a smaller cache): all the same.
* `python3 program/names.py` gives exactly the names of the list.

## What hangs on the system

* The radii use x² as the C library's `pow` gives it. Its versions 2.41 and 2.43 agree (4,000,000 values tried); the library of another system may round one value in a thousand differently, and the file then has another last digit.
* `hypot` and `atan2` of the C library only help to decide and are never written. With their last digits disturbed at random 1,092 files, of every kind, stayed the same.
* In cells with two equal masses the larger of two nearly equal numbers is chosen, by numpy's `abs` of complex numbers. That function gives the same digits with AVX2 and with AVX-512: 556 files of such cells were the same with AVX-512 hidden.

## What does not repeat

Nothing known on x86 processors with AVX2. Where numpy's own loops have no fused multiplication (x86 before AVX2; other families of processors were not tried) the last digits of a certificate differ; such a file is as good a proof, but it is not the same text.
