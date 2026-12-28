# Joining files of the trees of boxes near u = infinity

This folder writes 7,605 Lean files, 3.6 GB: `UG..` (6,956), `UI..` (583), `UT..` (65) and `UinfPTopN4`. They belong to input 1. They search nothing: they put 2,311,460 boxes,
each of them settled in one of the modules `UK<slab>_<number>`, together to one statement about one large box, `UinfPTopN4.uinfP_slot`, which `NSTopFinalUinf_v8` uses.

## What the files say

The points are the configurations of the D form (`NSDFormPoint` in the library) near `u = infinity`, in six real coordinates (`xUP`): `tau, psi, rho, s, Re omega, Im omega`, with `mu2 = s^-6`,
`1/u = 150 rho^3 tau^3 e^(i psi)` and `P = rho omega`. A box is given by twelve whole numbers, the ends of its six sides in units of 2^-40. The statement about a box `B` is `KillUP4 B`:

> no such point with `1/2 < |omega| <= 1` has its coordinates in `B`, except points of the region `OutUP4`, which other files treat.

The first box is `0 <= tau <= 1`, `pi <= psi <= 2 pi` (a little larger), `0 <= rho <= 0.02`, `1/2 <= s <= 1`, `-1 <= Re omega, Im omega <= 1`. It is halved three times (`s`, `Re omega`, `Im omega`); the
eight parts are the slabs `000` to `111`.

| modules | files | statement |
|---|---|---|
| `UG<slab>_<number>` | 2,267 | `uroot_<u> : KillUP4 U_<u>` for one or more units `u`; a unit is a box of the slab with a tree of its own. For each piece `m` of the tree the file takes the answer of the kernel from the module that holds it (`<m>.c0`), makes `root_<m> : KillUP <m>.R` of it, and joins the pieces along the tree. A unit with more than 500 pieces is joined in several steps |
| `UG<slab>_<number>_s<k>` | 4,689 | `root : KillUP4 ROOT`, such a step: a part of the tree of one unit |
| `UI<slab>_<number>` | 583 | `uroot_<u> : KillUP4 U_<u>` for up to 40 small units; their trees stand in the text, and the kernel runs them there |
| `UT<slab>_<number>`, `UT<slab>_S` | 65 | `root : KillUP4 ROOT` for a part of the slab, and for the whole slab |
| `UinfPTopN4` | 1 | `root : KillUP4 ROOT` for the first box, and `uinfP_slot` |

At 215,679 ends of the units, and at some ends of the slab trees, no piece is needed: the box lies in the hole that other files treat (`holeLeaf4`, with a test `by decide` in the text).

That the halves cover a box, and that a list of pieces settles the whole tree, is proved once in the library (`TreeUV2.treeChunk`, `TreeUV4.treeChunk4`). That a list is the one of the tree, and that a
box of the list is the box of the piece, is computed by the kernel in these files. A wrong tree would make Lean refuse the file, so nothing in this program has to be believed.

## How to call it

```
bash make.sh UG000_00608 OUT        # one file; some seconds, since the numbers of the files are counted from the beginning of the slab
LANES=8 bash make.sh all OUT        # all files, 3.6 GB, ten seconds
LANES=8 bash make.sh all OUT UT UI  # those whose names begin so
bash make.sh list FILE OUT          # the modules named in FILE
LANES=8 bash make.sh sums OUT       # no texts, only their SHA-256
```

It needs Python 3 (3.8 or later) with its standard library and reads nothing outside this folder. Every text is compared with its published SHA-256; the end code is 3 if one differs.

## How it works

Everything follows from the trees: the boxes by halving, the numbers of the units and pieces by counting, the parts that stand in one file from two limits (500 pieces, 800 parts of a slab).

* `program/joins.py`: from the trees to the texts; the letters are described at its head;
* `program/write.py`: the commands above;
* `data/<slab>.xz`: the two limits, the tree of the slab, the trees of its units, the numbers of the small units, and for each file `UG..` the modules `UK..` that hold its pieces;
* `data/first.txt`: the three first halvings and the first box;
* `data/new_sums.tsv.xz`: module, SHA-256 of the text that was compiled, SHA-256 of the text as this folder writes it (see "Neutral head").

The search that found the trees is not part of this folder. Which piece stands in which module `UK..` is not computed either: the lists of imports are stored.

## Neutral head

The first line of each text, a plain comment, was written anew for this release; behind it the texts are the ones that were compiled. Tested for all 7,605: with the old line put back each text has the
SHA-256 of the text that was compiled. The number of lines is the same, and the compiled files do not hold such a comment.

## Compiling

Lean 4.35.0. The options are in the texts. A file reads nothing but the modules that it imports: `NSVUVTree_v4`, `NSVUPPack6_v1`, `NSO2WPackGlue_v2`, `NSO2WPackGlue_v3` of the library, `UinfPTopN4` also
`NSVUVAsm_v4`; the modules `UK..` that hold its pieces; and the joining files below it. It starts no program.
