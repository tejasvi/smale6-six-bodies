# Trees joined from their certificates

This folder writes 79,728 Lean files, the modules `AnnHkL1r<n>G_..`, `AnnHkL2r<n>G_..`, `AnnHwL..G_..` and `AnnH2L..G_..`. They are used in input 1, below `NSTopFinalP02_v10` and `NSTopFinalP06_v16`.

## What the files say

A **tree** (there are 8,652) covers one box in five real parameters. The box is cut again and again; at the end stand small boxes that are done by a direct check, or that lie as a whole where the premise `hR0` or `hR1` below takes them.

The **certificates** of a tree `T` stand in the files `T_0`, `T_1`, .. They come as texts, not from this folder: 1,516,939 files `AnnHkL..`, `AnnHwL..`, `AnnH2L..` without the letter `G`, the only input from outside (`INPUTS.tsv`). Each one holds a box, a tree of cases and the list of the smaller boxes that are left over, its children, and Lean's kernel has checked that the list is right:

`cert_c<k> : treeCheck .. box_c<k> <mask> tree_c<k> = (true, [children])`

The files of **this** folder join them, from the smallest boxes up to the root:

| theorem | content |
|---|---|
| `ok_c<k>` | the box `c<k>` is done: its certificate is right and every child is done |
| `root_T` | therefore the whole box of the tree is done, in the last file of the tree |
| `corner00_T` .. `corner11_T` | four inequalities between explicit numbers, also in the last file: for the four corners `(y, z)` of the tree's rectangle the point `1 + y + iz` (in the families `pm` and `mm` `-(1 + y + iz)`) lies in the disc of the premise `hMu` below, even with `r - 1` in place of `r` |

"Done" is the statement `KillOKA Reg box`. It speaks of the solutions `p` (type `NSDFormPoint`) in the **territory** of the family (`InStripA`: the set `TargetZb` of the family without the points where `lamZ = 0`). Five real numbers give the place of such a point, the last two are the real and the imaginary part of the complex number `Yv p`. The statement says: whenever these five numbers lie in the box, `p` belongs to the set `Reg`.

`Reg` stands for any set of solutions. Every theorem `ok_..` and `root_..` has the same six premises; the modules that use the trees supply them:

| premise | content |
|---|---|
| `hst : StageZ`, `hcs : StageZCut` | two facts on the calculation behind the certificates: where a solution is, its last tests cannot succeed |
| `hLB` | `Reg` contains the points of the territory with `|lamZ| > 1/24` |
| `hMu` | and those for which `1/Q` lies outside the disc with the centre `(cx + i cy)/2^24` and the radius `r/2^24`; `cx`, `cy`, `r` are three whole numbers that belong to the tree |
| `hR0` | and those with `|Yv p| <= 3` |
| `hR1` | and those with `|Yv p| > 16`, in the trees `AnnHwL..` with `|Yv p| > 32` |

The files of one tree: `TG_g0_0` to `TG_g7_0` hold up to eight parts of about equal size, which can be compiled side by side; a part with more than 3,000 boxes goes on in `TG_g0_1` and so on; `TG_0` holds the top.

## How to call it

```
bash make.sh AnnHkL2r6343G_0 OUT      # one tree, a tenth of a second (the example tree: its certificates are in example/)
bash make.sh AnnHkL1r0G_0 OUT         # any other tree: its certificate files AnnHkL1r0_0.lean, AnnHkL1r0_1.lean, .. have to stand in OUT
bash make.sh --all OUT                # all trees whose certificate files stand in OUT; for all 8,652 about 20 minutes and 50 GB of text
python3 program/join.py --list        # the names of the trees
```

The certificate files come from the folder certificates-of-trees-in-five-parameters: `bash make.sh AnnHkL1r0 OUT` there writes those of one tree, `bash make.sh all OUT 64` all of them (20 GB); then the call here with the same OUT. For 46 trees by lot both calls were made one after the other: 482 of 482 files have their sum in `data/SUMS_OF_THE_TEXTS.tsv.zst`.

If a certificate file is missing, the program says which tree it could not write and writes nothing for it.

## The program and its data

`program/join.py` (Python 3, only the standard library, whole numbers only, so it gives the same bytes on every machine). It reads the boxes, masks and children out of the certificates and works out the order and the parts.

`data/corners.tsv`: four whole numbers for each tree, `y` from, `y` to, `z` from, `z` to, the sides of its rectangle in units of 2^-40. They stand in no certificate. The three numbers of the check that do stand in the certificates follow from them; this was recomputed for all 8,652 trees.

`data/forms.json`: the fixed wordings for the three pairs of signs (`pp`, `pm`, `mm`) and the two widths of the root box (16 and 32).

`example/`: the certificates of the smallest tree, so that the samples can be made without anything else.

## What does not repeat

Nothing: every text comes out the same, byte for byte. **Neutral head**: the first two lines, a plain comment, have been written anew for this release; from the third line on the texts are the ones that were compiled, all 79,728 of them compared. The comment keeps its two lines, so every declaration stays at its place. The checksums of the texts with the neutral head stand in `data/SUMS_OF_THE_TEXTS.tsv.zst` (module, SHA-256).
