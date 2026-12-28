# Boxes of strips beside a pole, closed for every sum of the outer masses, input 3

These are texts, not a program: 1,303 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what such a file states. All of them stand below `RCSA1.Slice.FillLV16`.

## Size

Measured on 913 of them: 1.8 GB plain, 0.72 GB packed at the fastest level; that is 2 MB plain and 0.8 MB packed a file in the mean. The others were not measured.

## What a file says

Beside a pole of the parameters a cell is described by a kit: polynomials in three real parameters from which all positions follow, once a root X of a quadratic equation is chosen. Some boxes of such a cell stay open when the cell is treated as a whole. `C1LT.<set>_<number>` closes one or a few of these boxes, for one of the two roots.

* `lineT_<box>` (T : R) is the result for a box: `RLF1.LeafCloseDXrG T` of all solutions of the kit over the box with the chosen root, for every real number T. It says that every heavy mixed end of the class whose gauge point lies there is closed; heavy is m4 >= 19 m0 together with m0 + m4 >= T (m1 + m2 + m3 + m5), and since T is any real number the second condition falls away. The predicate is defined in the library module `RLF1.ClassLeafV1`.
* `leafT_..` and `nodeT_..` are the pieces, when the box had to be cut, and their joins by halving.

A piece is proved in two steps. First one test in integer arithmetic, evaluated by the kernel (`decide +kernel`): every solution of the kit over the piece lies inside one certified tube of a file `TCP..`. Then both sides of this tube are closed for every T, by the files `C1MS..`, `CB2MS..` or `C1XS..` that the text imports.

## Where the numbers come from

A program wrote the texts from the list of open boxes, the kits and the tubes; its records are not part of this folder, so the texts take their place. Nothing in them was searched: the tubes were found before, in the files `TCP..`.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comments that Lean stores name the short name of a maker and of a program.
