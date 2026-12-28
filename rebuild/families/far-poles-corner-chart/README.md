# Far poles in the corner chart

The program writes the 1,014,072 generated files of the package `FarPoleP1`. The other 21 files of the package are written by a person and stand in the library.

## The question

For masses `(1, m1, m2, m3)` and six cube roots of unity `z_ij` take the system `y_i^2 = sum over j != i of z_ij m_j y_j` (`m_0 = 1`) for four complex numbers `y_0 .. y_3` (`linZ` in `P1CN/B4/Core.lean`). It is the leading part of the equations of the library where all four unknowns `d_i` become large together and stay of comparable size (none more than 16 times another). Such a run-off is excluded (theorem `no_eta0` of the same file) when no solution `y != 0` has `gE = y_0^3 + m1 y_1^3 + m2 y_2^3 + m3 y_3^3 = 0` and when the linear system alone, without the squares, has no such solution either (`Lambda0M`, treated elsewhere). The files of this package show the first, box by box, up to the open records named below.

Four of the six roots can be made 1 by turning the unknowns (`P1CN/B4/Gauge.lean`). A *class* is the pair of the other two, with `w = -1/2 + sqrt(3)/2 i`: `11` = (1, 1), `1w` = (1, w), `w1` = (w, 1), `ww` = (w, w), `ww2` = (w, w^2).

A *record* is one solution of one class over the whole box: centre, approximate inverse and radii as integers. Its test shows that exactly one solution lies within the radii and, unless the record stays open, that `gE` is not 0 there.

Where to begin in the library: the head of `FarPoleP1/FoldCensusV1.lean` says how the records of a file give its theorem; `ClassCensusAllM`, the statement itself, stands in `RegMhR1/CertMixLightV1.lean`.

## What the files say

Masses `(1, p^2, p^2 (1 - p K), p^3 eta)`: one heavy body, two bodies of nearly equal mass and a small one. The masses of this form near the corner `p = 0` are cut into 200,595 boxes `(p, K, eta)`. For each box and each class (`11`, `1w`, `w1`, `ww`, `ww2`) one file states: for all masses of the box, no solution of the class is a zero of `gE` (theorem `census`). In class `11`, and in class `ww` near one curve, a zero cannot always be excluded; then the file says which of its records could hold one (`censusX`, `escAt`), and other packages treat these.

* `PO` files hold only the eight solutions near the two poles, in charts that are regular at `p = 0`; the other seven solutions (six in class `ww2`) come in as a hypothesis, `FAB`: a family of as many enclosures (`EP1G1.Gen.Fam`), which the package `EP1G1` proves.
* `FB` files hold all 15 solutions (14 in class `ww2`).
* `FE` files restate the theorem of an `FB` file with the numbers of its open records.

## How a file is made

`program/write_one.py` looks up the box in `data/boxes.tsv` and calls `pole_emit.py` (`FB`) or `pole_only_emit.py` (`PO`). The program finds the solutions at the centre of the box with 50 digits, makes one record of integers for each, and writes the Lean text: one theorem `by decide +kernel` for each record, then the theorem of the box. What the checks mean is said in the library, in the files that these texts import. `FE` files are written out of the text of their `FB` file.

Nothing is random: the few restarts of the search use a fixed seed.

## Data

* `data/boxes.tsv`: box, `p0 p1 K0 K1 eta0 eta1`. The boxes come from halving: a box whose test fails is cut in two along its relatively longest side.
* `data/orders.tsv`: 11,279 files with the order of their records, see below.
* `data/edge_v1.tsv`: the 8,156 `FE` files that were written with an older head comment.
* `data/edge_slabs_ww.tsv`: the strips in which class `ww` may leave a record open.
* `data/texts/`: 470 files that the program does not give back byte for byte, as they are. `write_one.py` takes them from there.

## Same bytes

Every one of the 1,014,072 files was written once more by this program and its SHA-256 compared with that of our file.

| files | result |
|---|---|
| 991,227 `PO` and `FB` files | the same bytes at once |
| 11,279 `PO` and `FB` files | the same bytes with the order named in `data/orders.tsv` |
| 11,096 `FE` files | the same bytes (2,940 with the newer head comment, 8,156 with the older one) |
| 469 `PO` and `FB` files, 1 `FE` file | not the same: kept in `data/texts/`; probably an earlier state of the program made them |

Why an order must be named: two solutions that are mirror images of each other have the same size, and which of them stands first after sorting depends on the last rounding. `data/orders.tsv` says in which order the finished records stand in our file, for instance `A012345.M1032.P0123`. Without it the file has the same theorem, the same numbers and another order of the records.

## Every processor

The start values that a homotopy gives do not change a solution, but they decide its last rounding and so the order of two mirror images. With `numpy` they came out with other last digits on a processor without AVX-512, and there about three in a hundred `FB` files had the records of mirror images in the other order. `program/homotopy_plain.py` therefore does this step in single operations on double-precision numbers, with the digits that `numpy` gives on a processor with AVX-512 (compared bit by bit in 240 runs over random masses). 742 files by lot, 642 of them `FB`, came out with the bytes of our files on a system whose C library was told that the processor has no AVX-512, and again when it was told that there is no AVX2 and no fused multiply-add either (Debian 13, Python 3.13.5).

## Calling it

    bash make.sh FarPoleP1.PO.B0a_C0001_a_11 OUT
    python3 program/write_one.py --list NAMES OUT 8

If `python3` of your machine has no `mpmath`, name another one: `PYTHON=/path/to/python bash make.sh MODULE OUT`.

Needs Python 3.9 or later with `mpmath` (used: Python 3.14.4 and mpmath 1.3.0, all files once without gmpy2 and once with it; 280 files by lot also with the Python 3.13.5 of Debian 13 and gmpy2, the same bytes), and no other package. One file takes .5 to 1 second (before Python 3.13 some files take a few seconds more), the whole package some 200 processor hours. While Lean compiles a file it reads nothing but the imported files.
