# Records at a corner: programs and leaves, 12,636 files

These are texts: 12,636 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below the theorem `RCSA1.Slice.FillLV16` (input 3).

## What a file says

A record is a box in three real parameters near a corner of the domain, together with a certificate that over each of its points the equations have exactly one solution in a box of the unknowns (`GCertOKQ`). These files show for such records that the ends which belong to them are closed (`RLF1.LeafCloseDXrG`): every end of one class and one window whose base point lies in the set of the record closes. Each of these theorems has a premise (`hbu`), which the file that uses it has to prove: at the points of the record three expressions of the chart are not zero.

* `CRRC1.PE191UAML0` and its like: a straight-line program is given as a list of steps; each file proves what one output of it means as a formula in the masses and the unknowns. The kernel follows the program step by step.
* `CRRC1.MIXL_..`, `CEQL_..`, `HYBL_..`, `MPL_..`: the program is run over a small box in integer arithmetic with error bounds, and the chosen sign conditions on its outputs hold on the whole box. One file holds six to eighteen such tests, or those of forty records.
* `CRRC1.MIXB_..`, `CEQBU_..`, `MPB_..`: `close_<record>` puts the tests of a record together into that statement.
* `CRRC1.SUBK_..`, `SUBG_..`: records that do not pass as a whole, cut into four.
* The other files hold the programs, their tables and the lemmas between a test and its statement.

## Where the numbers come from

The boxes and certificates of the records come from other files of the proof; a program chooses for each record the kind of test and the cut into small boxes, in floating point, and writes these files. The choices are not derived, so the texts themselves are given here.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
