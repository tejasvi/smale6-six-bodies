# Packed trees of boxes with exact tests

This folder writes 6,416 Lean files, 4.2 GB: all modules `P77Pack.*`. They stand beside the 39 statements; the modules `P77E3.._AllOk_..`, `P77E4.._AllOk_..` and `P77E5.._AllOk_..`
of the library take their lemmas `sub_0`, `sub_1`, .. and put them together to whole regions.

## What the files say

All of them belong to one small system of equations (`P77ShortData` in the library): two real parameters `vr` and `y`, a complex number `u`, a real number `tau > 0`,
and the square roots `A1, B1, A4, B4` of the four distances that occur, with a choice of signs. For most values of `rho = vr^2` and `x = y^2` the system has no solution at all,
and that is shown by boxes: the region of the four real numbers `vr, y, Re u, Im u` is covered by boxes in several charts, and for each box there is a tree of halvings
with a test at the end of every branch.

| modules | files | statement for each of their boxes `B` |
|---|---|---|
| `E5C2.U0S..`, `U1AS..`, `U1BS..`, `U2S..`, `U3S..`, `U4S..`, `U5S..`, `CH1LoS..`, `CH1HiS..` | 3,117 | `OKV3 cm d0N d0D rB1 rB4 rA4 B mask` or `OKU5V3 ..`: there is a tree `t` with `checkE5Cart .. B mask t = true` (`checkE5U5 ..`). `cm` is one of four charts for `u`, `mask` holds the cases of signs that are left, one bit each; the tree has numbers at its ends |
| `E3.BlowS..`, `E3.ZmS..`, `E3.OuterS..` | 816 | there is a tree `t` with `checkE4TreeBlowV2 .. B t = true`, `checkE4TreeBlowV2b ..`, `checkE4TreeCartV2 ..` and the like; `rho` and `x` between 1/125 and 1/16 |
| `E4.CartS..`, `E4.ExtS..` | 420 | the same with `checkE4TreeCartV6`, `checkE4TreeExt`; `x` between 1/16384 and 1/16 |
| `E5.H3S..`, `E5.ExtS..` | 177 | the same tests; `x` between 1/16 and 1 |
| `E5B1A4.RingS..`, `N2CS..`, `OutzS..`, `CollS..`, `CornS..`, `V2eS..` | 1,886 | the same with `checkE5RingTreeCone_v2`, `checkE5TreeBlowN2C_v1`, `checkE5TreeBlowV2e`: near the place where two of the distances vanish together |

The files themselves say only that such trees exist. That the answer yes excludes a solution of the system in the box is proved once for each test, in the library (for the first
line of the table: `P77E5C2BridgeAnalytic_v2.e5Tile4ChartOk_sound`). All bounds are whole numbers, and every test is computed in Lean's kernel (`by decide +kernel`): a wrong
tree or a wrong number would make Lean refuse the file, so nothing in this program has to be believed.

## How to call it

```
bash make.sh P77Pack.E5C2.U1BS003 OUT          # one file, up to half a minute
LANES=8 bash make.sh all OUT E3 E4 E5. E5B1A4  # the 3,299 files that are written from stored trees, some seconds
LANES=8 bash make.sh all OUT                   # all files, 4.2 GB, about six hours of one processor in all
bash make.sh list FILE OUT                     # the modules named in FILE
```

It needs Python 3 (nothing beside its standard library) and, for the names with `E5C2`, a C compiler for x86-64 that knows `__int128` (`gcc` or `clang`, or the one named in
the variable `CC`). It reads nothing outside this folder.

## How it works

**`E5C2`** (`program/cells.c`, `program/wide.h`; `data/boxes.xz`, 56 KB). Stored are only the 7,474 outer boxes of the 3,117 files, each with its chart and its mask. The program runs the
search again: at a box it tries the tests from the cheap one to the dear one; if a test settles every case of the mask, the eight or ten numbers that Lean wants for it
(inverse square roots at the centre of the box, in units of 2^-32) are written down; otherwise the settled cases may be taken out of the mask, and the box is halved in the direction in
which the distances vary most. The arithmetic is that of the tests: affine forms with four slopes and an error bound in whole numbers. The cuts into pieces `c0`, `c1`, .. follow
from the number and the weight of the tests, so they are not stored either.

**All others** (`program/trees.py`; `data/trees`, 2.2 MB). Their trees hold no numbers but the sides that are halved and a word at the end of every branch: `l`, `l7`, `l9` (a test), `p` (the box is
left out), `n A B` (a test with two numbers). They are stored, one letter a node, with the outer boxes; the boxes of all pieces are computed by halving. The search that found
these trees is not part of the folder.

## Same bytes

All 6,416 texts were written with this folder and compared: every one has the SHA-256 of the list of the sources. For that run `cells.c` was compiled by the gcc 14.2 of
Debian 13, against its C library 2.41; a first run with gcc 15.2 and the C library 2.43 gave the same. Under a bare Debian 13 with its own Python 3.13.5 and compiler, 110 texts drawn from
all 23 kinds of names came out right.

The numbers in `cells.c` are whole numbers of 128 bits, and longer ones where an exact test needs them (`wide.h`). Doubles are used for the choice of the direction,
for a quick look whether an exact test is worth while, and for the stored inverse square roots; the square roots are written out step by step, so the last digits
hang neither on the C library nor on the processor.

## Compiling

Lean 4.35.0. The files import one module each, `P77E5C2Glue_v3`, `P77E5C2GlueU5_v3`, `P77E4CoreGlue_v4`, `P77E4CoreGlueCart_v6`, `P77E3S36GlueBlow_v2` and others of that kind, which need nothing of Mathlib;
the modules `E5B1A4.RingS<n>` that are split into four import their parts `_a` to `_d` too. They read no data file and start no program. The options of the command line were not collected; `MAP.tsv` has
the usual one with a question mark. A file takes up to an hour of one processor.
