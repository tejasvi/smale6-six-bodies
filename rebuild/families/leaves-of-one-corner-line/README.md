# Leaves of one corner line

These are texts, not a program: 4,860 Lean files, 0.13 GB plain and 3.9 MB packed (0.8 KB a file). `texts.list` names them, `MAP.tsv` says what each kind states, and each text has its SHA-256 in the list of the Lean sources.

In two texts one word of a comment was made neutral, so their SHA-256 is another one than in that list: `L19.A2SideKV1` (the comment at the head, which Lean keeps in the compiled file) and `L19.A2PtV1` (a plain comment, which leaves no trace there). The table beside the packs has the sums of all texts as they are.

38 more files of the package `L19` stand in the common library and are not listed here: `BaseV1` and `SideV1` of all twelve tubes, `TabV1` of nine of them, and `A2HV1`, `CD.FormV1`, `CD.HclrV1`, `ExprV1`, `SqrtCV1`.

## What the files say

The number behind `C` is one of twelve tubes of solutions in one chart of the equations (030, 031, 034, 035, 038, 039, 042, 043, 046, 047, 050, 051). For each tube the files prove what the texts call its *cone leaf*: a test that settles all solutions of the tube over its open boxes, for every end mass. `L19.C<nnn>.SideV1` states it (theorem `leaf`).

The proof is a tree of halvings over a real coordinate, called kappa in the texts, and over two of the box coordinates.

* `K` files test the smallest pieces, one kernel test a piece: either for both signs, or that the piece is empty.
* `G`, `S` and `PV1` files join the pieces to subtrees, and the subtrees to a part or a tree.
* `Tab` and `TabV1` files hold the forms of the tube as literal numbers, so that all pieces over the same place read them instead of computing them again.
* `P` and a row of 0 and 1 is one part of a tree that was too large for a few files; each digit is one halving.
* `A2` files hold the general definitions and theorems.

## Where the numbers come from

The files were written by small programs that their heads name. These programs are not in this folder; the texts hold everything that Lean needs.

## What Lean reads while it compiles such a file

Only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1. The options were not collected: the usual one stands in `MAP.tsv` with a question mark.
