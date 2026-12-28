# Boxes with a tight light pair

This folder writes 24113 Lean files of input 33. Two light bodies are close to each other, a third one is heavy. In a chart with
three parameters A, B, t (the masses divided by their sum are t^3, t^2 A^2, t^2 B^2 and the rest) every equation is a polynomial.

| modules | number | content |
|---|---|---|
| `PK2.<box>` (list `names/boxes.xz`) | 11400 | one small box of (A, B, t) with the certificate of one solution: a polynomial centre, a matrix and radii, all as integers. The kernel checks the certificate; theorem `tube`: for each point of the box, inside the stated box around the centre (one radius for the real and one for the imaginary part of each unknown) there is exactly one solution of the twelve equations |
| `KSL3K.L.<box>` | 11400 | theorem `leafQ`: the condition `EKL1.LeafQ` holds at every solution inside the box of `PK2.<box>` with `c0 m3 <= m1^2 <= c1 m3` and `m3 >= 250` (`m0 = 1`); 621 of the files have no upper end |
| `KSL3K.G, GS, GSL, GC` | 1284 | boxes put together for one leaf of a finished tree: `EKL1.LeafQ` at every solution of the leaf with masses in the region `KSL3.GF.KF` (`10 <= m1 <= m2 <= 999 m1`, `m3 >= 257`, `1024 m2 <= 81 m3`, `m3 <= 140 m2`) and `m1^2 / m3` in a stated range; in the 583 files `KSL3K.GSL.<label>.P..` only for masses in one of up to ten small boxes; in GC also under `94 m2^2 <= m1 m3` |
| `KSL3K.KL, KLS, KLL, KLU, KLC` | 29 | the same for a whole tree, for masses in the same region; KLU has no condition on `m1^2 / m3`, KLC asks also `94 m2^2 <= m1 m3` |

## How the files are made

    bash make.sh MODULE OUT                  one text, at OUT/<path>.lean
    bash make.sh --all OUT LANES             all texts (20 processor hours, 3.5 GB)
    bash make.sh --all - LANES --sums FILE   nothing is kept: every text is held against its sum in FILE (lines: module TAB SHA-256)

* `data/cells.tar.xz`: for each group of boxes the centres, the half-widths and a start point of the solution. `data/table.tsv.xz`: box, set of groups, program, label of the solution, c0, c1.
* `program/boxes.py` fits the certificate of a box in double precision, tests it with whole numbers (`row_test.c`) and writes `PK2.<box>` (0.1 seconds a box). `numbers.c` does the linear algebra in the order in which the files were made; `data/fit.xz` holds the constant matrices of the fit.
* `program/layK_emit_v2.py`, `v3`, `v5`, `T1` read that text and the statement of one library theorem (`program/lean/KSL3`, copies of library files), choose its constants, test every hypothesis with fractions and write `KSL3K.L.<box>` (2 to 6 seconds). The table says which of the four a box needs.
* The joins are stored texts, in this folder: `data/joins.tar.xz`; `make.sh` takes them out.

`make.sh` reads nothing outside this folder (`INPUTS.tsv`: none). While it compiles these files Lean reads nothing but the imported modules.

## What the machine needs

Python 3 without packages and a C compiler (`cc`, or `CC=...`), which builds the two C programs at each call. The digits do not depend on the machine: every step in double precision is written out, a fused step also for a processor that has no such instruction. All 24113 texts came out byte for byte in a plain Debian 13 (Python 3.13.5, gcc 14.2), and once more with Python 3.14.4 and gcc 15.2. So did draws of 64 texts on an Intel processor, and with the C programs built for processors without a fused instruction. Before the first box the program solves some small systems and compares the last digits; if a compiler has changed the order of the steps it stops with one sentence and code 3.
