# Trees at the limit of one chart: the other files, as texts

These are texts, not a program: 11,505 Lean files of input 35. `texts.list.zst` names them, `MAP.tsv` says what each kind states, and
each text has its SHA-256 in the list of the Lean sources. The trees themselves, 259,682 files with names `AL2E3ZP..`, are written by the program in the folder
`trees-at-the-limit-of-one-chart`.

## What the files prove together

The reduced equations of a symmetric configuration (`KiteSol`) have two real parameters, 0 < x2 < x3, two real masses and complex unknowns, among them W2 and W3. At one of
their ends W2 and W3 go to infinity together and W3/W2 tends to a number that is neither 0 nor 1. There a chart takes over, with a small
parameter h and six unknowns Y: W2 = 1/h^2, W3 = Y0/h^2, and the other unknowns are h Y1 to h Y5. At h = 0 its equations are the limit problem.
The files treat boxes of (x2, x3), and for each box:

* `..ZP<box>c<column>_s<part>` and `..ZP<box>c<column>` (the other folder): a tree over a column of the box. It shows that every solution Y of the limit equations lies in the tube of the
  box or in its mirror image.
* `..B<box>V1`: so over the whole box this end does not occur, or every solution of the limit equations lies in the interior of one compact set.
* `..KF..`: a solution with small h in the closed tube lies in its interior. `..SPUW..`, `..PF..`, `..HR..`: the part of the space that the tube with small h covers (the piece)
  has what the cover needs, and the zeros outside of it stay bounded. `..IN..`, `..OUTCW..`: at single points of the parameters, which zeros lie in the piece.
* `..XK_<box>`: for small h no solution of the reduced equations with parameters in the box lies in the tube.

The tubes themselves are the modules `WE3P<box>`, another family. The numbers in these files come from a search in floating
point; nothing of the proof rests on it.

## Size

450 MB plain, 41 MB packed, most of it in the 366 files `..KF..D`.

## Compiling

Lean 4.35.0 with `--threads=1`; some of the files were compiled with `-DElab.async=false`, for the others it was not noted. The files read no data file.

## What was compared

Every one of the texts was read out of its pack and has the sum of the list.

## What does not repeat

The head comments name the programs that wrote the files and their makers; they are stored in the compiled files and stay as they are.
In one file, `AL2E5MFinal_v1`, two words of the comment before the last theorem were taken out; the comment is stored in the compiled file, so text and compiled file
of this one module have other sums than in the lists. Statement and proof are untouched.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 11,505 files 773 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
