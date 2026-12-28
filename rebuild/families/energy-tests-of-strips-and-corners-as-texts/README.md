# Tests on boxes of strips and corners, as texts

4,717 Lean files of the package `EKP3`, named in `texts.list`, one a line. 4,711 of them belong to input 33 (`D3ASM1.LastThmR23`), six short ones to input 3. All go out as texts.

## What a file of input 33 says

Four bodies have the masses `1, m1, m2, m3`. `Z10 ρ u` says that the ten complex numbers `u` satisfy the ten equations of input 33 at the masses `ρ = (m1, m2, m3)`; every limit of central configurations that input 33 excludes gives such a solution. Files made before (`PK2.<box>`) hold certified boxes: a small box of three parameters of the masses, and over it a tube `T` round one solution. A file here takes one such tube, or several, and proves for each

    theorem leafQ : ∀ y ∈ SReg psi0 usv0 T, Z10 y.1 y.2 → EKL1.LeafQ y

that is: at every solution `y` in the tube one of the four conditions of `EKL1.LeafQ` holds. From each of them follows `KillAt3`, an obstruction against such a limit (theorem `EKL1.killAt3_of_LeafQ`). `leafBox` says the same with the hypothesis `1 ≤ m1 ≤ m2 ≤ m3`; the older files have only this form.

The condition that is proved is

* the first one, `TriHoldQ`: the energy inequality in its three rotations, or
* the second one, `T1P`: a sum over the four bodies that would have to be zero at such a limit is not zero, for any choice of the signs in it (files `SQ`, and a few smaller boxes in `SB`).

Numbers proposed by a program stand in the file; Lean's kernel computes the tests with them, in whole and rational numbers (`decide +kernel`).

| files | number | boxes | parameters and test |
|---|---|---|---|
| `EKP3.SH.K_*` | 1,559 | 16,468 | strip chart; energy inequality, one test for the whole box |
| `EKP3.TMI.K_*` | 1,810 | 1,810 | strip chart; energy inequality, sharper test with polynomials over the whole box |
| `EKP3.SB.K_*` | 127 | 127 | strip chart; the box cut into smaller boxes, one test on each |
| `EKP3.SQ.K_*` | 740 | 24,940 | strip chart (22,826) and corner charts (2,114); second condition |
| `EKP3.CH.*` | 151 | 151 | corner charts; energy inequality |
| `EKP3.CHW.*` | 204 | 204 | corner charts with `W = v e om` in place of `v`; energy inequality; `m1` may grow without bound in a box |
| `EKP3.SHV.*` | 84 | 84 | strip chart with `V = v u^(1/3)` in place of `v`; energy inequality; `m1` may grow without bound in a box |
| `EKP3.SHVT.*` | 12 | 12 | the same chart, the box cut into smaller boxes |
| `EKP3.TMIE.*` | 24 | 24 | boxes of the chart of `PK2.KPT0RowsE`; energy inequality, the sharper test |

The strip chart: the masses `1, m1, m2, m3` are divided by their sum. Then `u^4` is the share of `m2`; `u^6 s^2` and `u^6 s^2 v^2` are the shares of the masses `1` and `m1` (type 0) or of `m1` and `1` (type 1); `m3` is the rest. In the corner charts `u = e^3 om` and `s = 1 + e^12 si`, with `om = 1` (chart 1) or `si = 1`, `si = -1` (charts 2+ and 2-), so that a box may reach the corner `e = 0`. (Definitions: `EKX1.PKStripV1`, `EKP3.CornerKillV1`, `KWB1.CornerW`, `KWB1.StripV`.)

## The six files of input 3

`EKP3.LinkS1`, `LinkS2`, `LinkS3`, `LinkP1`, `LinkP2`, `LinkB1` have only the first word of the name in common with the others. They were written by hand and hold general lemmas: how the exclusion of one solution (`S`), or of a group of three solutions (`P`, `B`), over a box, proved in the words of one part of input 3, becomes the exclusion in the words of another part.

## Texts

Every text was held against the published SHA-256 list before it was packed: 4,717 of 4,717 equal. Nothing was changed in them. They lie in one pack, `part_00.tar.zst` (12 MB, unpacked 138 MB), with `TEXTS.tsv.zst` beside it: module, SHA-256, pack. No file reads or starts anything while Lean compiles it; it needs its imports only. The heads of the files name short words for programs and makers of that time; they have no further meaning.
