# Certified boxes of region C and leaves with a small `e`, as texts

This folder names 20,911 Lean modules that go out as texts, because the texts are short: 2.7 GB plain, about 0.5 GB packed for all of them. `texts.list` holds the names, one a line, sorted.

## What the statements say

* An *end* is an end of a curve of solutions (`UnscaledCell147CurveEnd`). Its *gauge point* (`RG.gaugePt`) collects its scaled data: the block of the bodies 1, 2, 3 and 5 with the mass ratio m2/m1, the outer data, the scaled mass m0, and `rK` = m4/m0. `zetap` is the quotient `D4_5 / D0_5` of these data. *Mono* is the sign class of `GBCore.MonoAt`.
* `RG.RestBoxKillAll B`, here "`B` is killed": for positive masses there is no end with its gauge point in `B`, given the facts that were collected before (the premises of `GBR9.Red9At`, which ends in `False`). Isosceles ends (`AnyIso`), the ends of `MonoACond` and ends with equal cubes (`EqCubesAt`) are left out; other files treat them.
* A *record* is one certified box: a rectangle for two parameters and a box for the twelve unknowns of a chart. Its *root blocks* are the blocks that belong to the zeros of the chart's equations in this box (in two normal forms, `rawRR` and `recSetC`).
* `CellK Z c r`: killed are the Mono gauge points in `Z` with `rK` from 1/20 to 1 whose block is a root block of the record `c` with its parameters in the rectangle `r`.
* `LeafCloseM T s` and `LeafCloseHM T s`: in the same sense there is no Mono end with its block in `s`, now with the ends with equal cubes included. The first one is for the masses with m0/20 <= m4 <= m0 and m0 + m4 <= T (m1 + m2 + m3 + m5), the second one for those with T (m1 + m2 + m3 + m5) <= m0 + m4 and (m0 + m4)/20 < m4 <= m0.

## How the families hang together

Region C is a part of the plane of the mass ratios m2/m1 and m3/m1. The tiles in which these records are needed have m2/m1 at least 4 and m3/m1 from 20 to 400, larger than m2/m1. The records stand in lists; `L00507` in a name is the number of the line, and each record is one group of files.

* `DHCLBR.L<n>` (chart `CLbr_k0`, 4,071 records): `C0`, `C1`, .. hold the cells into which the rectangle of the parameters is cut, each with a `CellK` for `zetap` other than 1. `Rec` proves that the cells cover the rectangle (`cov`) and joins them (`kill_ne`): the root blocks of the record are killed for `rK` from 1/20 to 1 and `zetap` other than 1, in the class Mono.
* `DHCHZ.L<n>` treats the same 4,071 records at `zetap = 1`: `killE` for `rK` from 1/20 to 1, `killS` for `rK` from 0 to 1/20. In 3,029 files the points are split into classes and each class is excluded, 1,034 files do so with finer cells, and 8 files, for the records beside isolated solutions, join three slabs. `killE` and `kill_ne` together close the record for `rK` from 1/20 to 1; `RCFAR` takes this step and gets `LeafCloseM` and `LeafCloseHM`. The rest, `rK` below 1/20 with `zetap` other than 1, is not treated in this folder.
* `DHCLWR.L<n>` (307 records) and `DHCLWM.L<n>` (137 records) come from two lists of records in the chart `CLwr_k12`. `B0` holds the facts of the tube over the box, `C0_0`, `C0_1`, .. the cells, a few in each file, each with a `CellK` for every `zetap`. `Rec` proves that the cells cover the rectangle, and `leaf`: `LeafCloseM` and `LeafCloseHM`, for every `T`, for the sign partners (`negSet`) of the root blocks. It has one premise, `hEq`: the ends with equal cubes are closed. That is a theorem of another file; `DHCLWRS` puts it in.
* `DHSE.KX` belongs to another place, where the quantity `e` is small. Each of the 5,580 files treats one certificate of a single root. The kernel evaluates the test `killX` for both signs, and it accepts: a tree cuts the box of the certificate into small boxes, and each of them is excluded by sizes or by a short program in `e`, or it holds no point that is needed. `DHSE.CloseL1.cert_inKW` says what follows from the two answers: the blocks of the certificate over the needed points, and their sign partners, lie in the closed set `KW p` of their class. The name is that of the file from which the certificate is taken, with the number of the certificate at the end.
* The seven modules `DHSE.<Name>` with two parts are written by hand: the test of a small box, and what follows when it accepts. Four more of this kind stand in the library.

## The texts

Every text is held against the published list of SHA-256 sums of the Lean texts for the shorter closing text: 20,911 of 20,911 equal. The heads of the texts name the programs and makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

What Lean reads while it compiles such a file: only its imports. No data file is read, no program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

How our files were compiled: the four families of region C with `lean -R ROOT -o OUT FILE`, one thread (`LEAN_NUM_THREADS=1` in the environment) and no further option; `DHSE` with `--threads=1 -DElab.async=false --tstack=4194304`. The files of region C are not cheap for Lean: the 1,742 files of `DHCLWR` took about 630 processor hours together, and one record of `DHCHZ` took from a quarter of an hour to about one hour in our samples. `DHSE.KX` is cheaper, a little over a minute a file on average.
