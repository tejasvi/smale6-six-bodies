# Trees of boxes in the end charts: one solution over a whole region of masses

This folder writes 36,650 Lean files: the cells and the trees of 150 closed regions, all from input 33. Their names begin with `HPBE.` (24,728 files in 128 trees; charts `Cor0`, `Corm`, `WIIp`, `WIIm`, `WIp`, `WIm` and their relatives, for regions where the sum of two masses is large, with infinite masses as one face of the box) and `LBHCB1.TIPB.` (11,922 files in 22 trees; charts `TR3`, `TC2`, `TC3`, `TV2`, `TW3`).

## What the files say

The equations are the ten equations `NKTube.DC10.Z10` in ten complex unknowns, with three mass ratios as parameters. The unknowns are written in a chart, that is in other coordinates that fit the region of masses. A chart has three real parameters, which are functions of the masses. A **tree** covers one region of masses, a box in these three parameters, by smaller boxes.

| file | content |
|---|---|
| `<tree>c<number>` | the cells: for each box the Taylor polynomials of the ten unknowns around the centre (`cenSt`), an approximate inverse of the Jacobian (`ySt`), the radii (inside `D`), all as whole numbers; `chk`: the interval test on these numbers, evaluated by the kernel; `o`: the box is a good leaf (`okS`), so its tube holds exactly one solution over every mass of the box; `k` (`killedS`): every solution in this tube has the property `TriHoldQ` or `RealQ` |
| `<tree>s<number>` | sub-trees: the boxes are joined along common walls, `chk_ok`; at a wall where two neighbouring tubes do not lie in each other a small cell in between holds both |
| `<tree>T` | the whole tree: `piece`, exactly one solution of the ten equations in the tube over every mass of the root box; `hold`: every solution in the tube has the property `TriHoldQ` (a complex number made of the unknowns and its two rotations by a third of a turn all have a real part below a bound made of the masses), or `real`: every solution in the tube is a real one (`RealQ`: unchanged by a complex conjugation of the equations); `root_eq`: the box, in units of 2^-64 |

`HPB.full_hold` and `HPB.full_real` (module `HPB.FullV1`) take `piece` together with `hold` or `real` and give `HPB.Full`: a closed set of masses, exactly one solution over every mass, and `BOXKIT1.Kill6`, the exclusion of the tube and of its five copies under the symmetries of the equations.

## How to call it

```
bash make.sh HPBE.K3IIpc00 OUT
```

writes the ten files of the tree `K3IIp` below `OUT` in a few seconds. One call always makes the whole tree of the module that is named, from ten files in four seconds to some 2,000 files in half an hour (four processes on a busy machine; .6 seconds a file on the average). The environment variable `NP` sets the number of processes (up to 8 are taken by default), `PYTHON` names the python.

Needed: python 3.13 or 3.14 with **numpy 2.5.3** from the usual wheel (it brings its own OpenBLAS; the last digits depend on it), a C compiler and awk, on a processor **with AVX-512 made by AMD** (tried: server processors of the Zen 4 and Zen 5 kind). See "Same bytes" below. The folder reads nothing from outside.

## How it works

1. `data/cells.jsonl.xz` holds what the search for the boxes left: for every box its centre, its half widths and start values of the ten unknowns. The search itself, which halves boxes until the test passes, is not needed here.
2. For every box Newton's method, the values at the points of a grid, their polynomials, the inverse and the radii are computed (`program/pk2fast_v3.py`, `pk2fast_v4.py`, `endlib_hpb_v*.py`), and the test is done in whole numbers exactly as Lean does it later (`program/pk2k_v3.c`). `program/rows/` holds the equations of each chart. A box whose property test fails is halved once more.
3. The boxes are joined to a tree (`fgrrb1_tree_glue_v*_copy.py`), walls that need it get a cell in between, and the texts are written (`emit_hpb_v*.py`; for the tips `tip_writer_v*.py`, which runs `emit_hpb_v13.py` with the tests of the tip charts and then gives the names of the final modules, `*.awk`, and the faster form of the tree proof, `fast_tips_v1.py`).

`data/trees.tsv` has one line for each tree: name, kind, writer, chart, search records, cells a file, leaves a sub-tree, the property (`hold`, `re` and `im` for the two kinds of real solutions), the module with the numbers of the region, the root box, other settings, the kind of last digits, a last step. Several editions of the writer are kept because the texts were made with them; the edition is named in the first comment of a tree file. `data/instances/` holds only the numbers of the regions that the writer reads. For 120 of the boxes of the tree `HPBE.Z1401B7BC` the search record is lost; their certificates are not computed but read from `data/recorded_Z1401B7BC.jsonl.xz`, which was made from the Lean texts, and for the same reason their start values in `cells.jsonl.xz` are only the constant terms of these certificates.

## Same bytes

The certificates are floating point results rounded to whole numbers, so every last digit of numpy counts. The original files came from three kinds of processors, and `data/trees.tsv` says for each tree which one: `b` is an Intel processor with AVX-512, `d` a processor without AVX-512, `a` an AMD processor with AVX-512. `make.sh` sets OpenBLAS and numpy so that one AMD machine with AVX-512 gives all three. With another version of numpy the last digits can differ. On an Intel processor with AVX-512 the 22 trees of kind `a` come out with other last digits, without a message (one tree tried: 57 of 93 files). On a processor without AVX-512 the 12 trees of kind `d` come out right (three whole trees tried, 2,262 files, all the same), but for the 138 trees of the kinds `a` and `b` `make.sh` stops, says that the writer ended with a fault, and writes no text.

Lean accepts files with other last digits all the same (1 of 1 tried, with the digits of an AMD processor without AVX-512, and the two files above it hold); files of one tree compare numbers with each other, so write all files of a tree on one machine.

Every one of the 36,650 texts was compared with our list after the writers had made it: all the same, with python 3.14 and a GNU C library 2.43 built for x86-64-v3 processors (Ubuntu 26.04, architecture amd64v3). Built for all x86-64 processors, as in most systems, the C library rounds `hypot` in another way, whatever its version, and then some files come out with other last digits. On a plain Debian 13 (python 3.13.5, C library 2.41) 25 files were drawn by lot: 23 were the same, one was not finished after 20 minutes, and one was other, `HPBE.CZ1371Wc56`; in its tree 51 of 111 files are other there. `rebuild.py` of this release asks for such files once more with `files/same_digits.c` in front, which gives the digits of the library on which the texts were made; with that file in front all 36,650 texts were written on Debian 13 too, and all were the same.

A few trees also write files that the proof does not use; they are not in our list (at most 50 in one tree).

The first comment of the files names the program that wrote it and its maker in a short form; this comment is stored in the compiled file and therefore stays.
