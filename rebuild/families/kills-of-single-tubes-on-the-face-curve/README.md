# Kills of single tubes on the face curve

These are texts, not a program: 20,778 Lean files of the package `P1WZ`, 0.76 GB plain and 64 MB packed (3.1 KB a file). `texts.list` names them, `MAP.tsv` says what each kind states, and each text has its SHA-256 in the list of the Lean sources.

## What the files say

The solutions of the equations near one curve, which the heads call the *face curve*, are enclosed in *tubes*: over a small box of three real parameters, polynomials as centre and radii around them. The tubes stand in the package `FCF.Box`; `c0`, `c1`, .. number the tubes of one box. Most of them are shut out by general tests elsewhere. This package holds single tubes that needed a test of their own.

A name is `P1WZ.<chart>.<box>` with one of these ends:

* `_n<number>` (also with `s`, `t` or a word like `LAn40v1` behind it): the tube of this number is shut out, that is, every solution inside it is excluded (`KT (FaceKillW ..)`, theorem `c<number>`). The proof is a tree of halvings of the box. Each leaf is closed by the kernel in one of three ways: the ratio of the masses m5 / m1 is not real there; or the conjugate solution excludes it; or, for each lift of the solution, one of four further tests holds (`LeafKindE`).
* `_n<number>_q<number>`: a piece of such a tree, one kernel step a branch. `_d`: the tree and the numbers that its pieces share.
* no end, `_z`, `_p<number>`: several tubes of one box, shut out by the conjugate solution alone.
* `_g<number>`: several tubes of one box, a tree for each.
* `_b0q<number>` and `_b0`: one very large tree in 164 pieces, and the file that joins them.

The packages `FCKS_c<nnn>` use the theorems.

## Where the numbers come from

The trees were found by programs that their heads name (`axf_mix_v5.py` and others); these are not in this folder. The texts hold everything that Lean needs.

## What Lean reads while it compiles such a file

Only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1. The options were not collected: the usual one stands in `MAP.tsv` with a question mark.
