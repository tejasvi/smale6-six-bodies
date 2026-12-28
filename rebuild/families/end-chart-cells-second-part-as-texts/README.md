# Cells and trees in the end charts, second part: 9,106 files as texts

These files belong to input 33. They are given as Lean texts, not by a program: 6,246 files `R3CKS.*`, 62 files `HPBE.J*` and 2,798 files `LBHCB1.*` (list in `names/small-files.zst`). The larger part of `HPBE` and of `LBHCB1.TIPB` is written by the program of the folder `trees-of-end-chart-cells`.

## What the files say

**`R3CKS.<tree>c<number>`**: up to 10 boxes of masses in one chart. For each box `D` holds the certificate: Taylor polynomials of the ten unknowns around the centre (`cenSt`), an approximate inverse of the Jacobian (`ySt`) and the radii, as whole numbers. `chk` is the interval test on these numbers, evaluated by the kernel; `o` says that the box is a good leaf (`C147T3.okS8`): over every mass of the box its tube holds exactly one solution of the ten equations `NKTube.DC10.Z10`. **`R3CKS.<tree>T`** joins the boxes along their common walls to one tree; `piece`: exactly one solution over every mass of the root box. There are 2,124 such trees, half of them with at most 15 boxes. The files `R3CKD.*` and `R3CKC.*` show that these solutions have the property that is needed further up.

**`HPBE.J*`**: one small box around a common point of two neighbouring trees of `HPBE`: a tube with exactly one solution over every mass of the box. It serves the joins of the two trees.

**`LBHCB1.TIPB.B01Q*`, `B53C2h`, `B53W2h`, `B71V2h`, `B71W2h`, `LBHCB1.Z71C`**: eleven more trees of the kind that the folder `trees-of-end-chart-cells` describes. **`LBHCB1.TIPB.Z*`**: joins of such trees and their unions. **`LBHCB1.RBd`**: the band of a fold, where two solutions meet: boxes with pairs of solutions (`BX`), joins of neighbouring boxes (`JN`), the band as one tube (`TB`), covers and cuts (`GC`, `FC`), and the union with its facts, `LBHCB1.RBd.FC.FinalB123`: a closed set with the tube facts, locally bounded, and `BOXKIT1.Kill6`.

## Why texts

The search records of these trees are not kept in one place, and the files are small enough together (about 1 GB packed). Every text has the checksum of our list. The first comment of a file names the program that wrote it and its maker in a short form; it is stored in the compiled file and therefore stays.
