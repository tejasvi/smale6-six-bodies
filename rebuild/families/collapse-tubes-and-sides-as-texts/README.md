# Closed sides of tubes of two bodies that fall together, input 3

These are texts, not a program: 6,372 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below `RCSA1.Slice.FillLV16`. The tubes themselves, the files `TCP..`, are written by the program in the folder `tubes-of-two-bodies-falling-together`.

## Size

Measured on all of them: 284 MB plain, 105 MB packed at the fastest level; that is 45 KB plain and 17 KB packed a file in the mean.

## What a file says

A tube is one solution of the equations of a chart for two bodies that fall together, over a box in three real parameters: for every point of the box the equations have a solution whose real and imaginary parts lie within stated radii of six centre polynomials, and only one.

`C1XS.<tube>` closes one of the two sides of such a tube, or both. The sides `A` and `B` are the two signs of a square root in the positions. Closed means: every heavy mixed end of a curve of solutions, of the class of the tube, whose gauge point lies on the side is closed. Heavy is m4 >= 19 m0 together with m0 + m4 >= 10^4 (m1 + m2 + m3 + m5). The statement is `TOGPK.Join.QC`, that is `RLF1.LeafCloseDXrG (10 ^ 4)`, defined in the library module `RLF1.ClassLeafV1`. The box is cut into parts, and each part has one reason: the size of the first or of the second equation at the end, or an angle or a sign of a ratio of two masses that has to be a positive real number. A part that is closed by an angle or a sign is closed without the condition on m0 + m4 (`P<k>.leaf`). The theorems are `side` (both sides by one argument), `sideA`, `sideB`, and `tset` for the whole tube.

The names `C1XS.TC_..` belong to the tubes of `TCP..`, the names `C1XS.R0O..` and `C1XS.C<number>mix..` to tubes of other files.

## Where the numbers come from

They were searched. A program tried the reasons on the box of the tube and halved a part where none was found; the numbers of the tube came from its own file. The records of this search are not part of this folder, so the texts take their place.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof. The searches used Python 3 with numpy.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Stored heads

The head comments that Lean stores name the short name of a maker and of a program, some of them a date and the number of the input.
