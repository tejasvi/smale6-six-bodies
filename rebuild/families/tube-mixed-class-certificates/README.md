# Counting the solutions of the leading equations over boxes of masses (input 33)

142,179 modules `EP1G1.*`: 127,019 certificates come out of the program in this folder, 15,160 other files go out as texts (`texts.list`).

## What the files say

The leading equations have four complex unknowns and three masses (c, a, e), and two cube roots of unity a, b that name the class (`11`, `1w`, `w1`, `ww`, `ww2`). A certificate stands for one box of masses and one class; it is the last part of the name (`EP1G1.MRII3.MRII3_69578_1w`: box 69578, class 1w). In each of up to six charts, scaled for solutions of a certain size, it lists records. A record is a box in the unknowns with exact integers over 2^80, and the kernel evaluates three tests:

- `recOKG` for every record: the affine Krawczyk test encloses exactly one solution for every mass in the box, and signs or bounds of the solution hold (`ok..`);
- `pairsOKG`: the records of a family are pairwise disjoint (`pr..`);
- `allGM`: the polynomial gE is not zero on any record (`g..`).

The box lemmas (`EP1G1.MRII3C..`, `W3EC..` and others) join the certificates of a box. In the families `WD` and `MixD` they give the full count, 15 different solutions over the whole box (14 for the class ww2). In the regions beside a pole they give those that stay away from it: 11 in `MRII4` and `MRI`, 12 in `MRII3`, one less for ww2; the others are treated in other modules. The covers show that the boxes fill the region.

Five families: `MRII3` and `WD` in the chart (q, w, p), `MRII4` and `MRI` in (q, p, alpha), `MixD` for masses (c, alpha c, eta alpha c), c = s^3, in (s, alpha, eta).

## The program

`bash make.sh MODULE OUT` writes the text of one certificate. `data/boxes.tsv.zst` has all 115,024 boxes: family, number, classes, six rational bounds. Nothing else about a certificate is stored.

`program/write_text.py` looks up the box, builds the certificate and writes the text. The roots of a family are followed by Newton steps at 60 digits from a point where the equations fall apart, so no start value is needed; every number of a record is then a whole number over 2^80. `chart_s.py`, `chart_w.py` and `region_a.py` to `region_f.py` build the charts and families: the six editions of the last one were used one after the other while the cover grew, and `CHAIN` in `write_text.py` says which editions were tried, and in which order, for which class. `krawczyk.py` is the test of Lean in exact Python integers, `class_records.py` makes a record.

Needs Python 3 with mpmath (1.3.0 was used) and zstd; `PYTHON=...` names another interpreter. 1 to 6 seconds a file, about 100 processor hours for all with gmpy2 installed (it is not needed, only faster).

## Does the same text come out?

Yes: all 127,019 certificates were written again by this program and compared with ours by SHA-256, and every one is the same byte for byte. The machines had different processors; the same texts come out with and without gmpy2.

## Texts

The box lemmas, the covers, the theorems that join the charts, and 326 certificates of three further charts were written by other programs or by hand. They go out as they are: 890 MB of plain text, 42 MB packed.

## Compiling

Lean 4.35.0 with Mathlib 56a005855ea1, options `--threads=1 -DElab.async=false`. About 55 seconds a file on the average, 2,200 processor hours for all. No module reads a data file or starts a program while it compiles.
