# Boxes at the reference mass

The files `RefA2Gc1.*`, `RefA2G1.*`, `RefA1H1.*` and `RefA1H2.*`: parts of the count of all zeros at the reference mass.

* 4,159 files of `RefA2Gc1` and `RefA2G1` are written by the program of this folder: 8.1 GB of text out of 0.2 MB of tables.
* 2,072 files of `RefA1H1` and `RefA1H2` are texts, not a program; `texts.list` names them.

What else stands under these names was written by hand or is read by very many files, and is in the library.

## The search over the first unknown (`RefA2Gc1`, `RefA2G1`)

One class of light pairs is looked at at a time: `Q1..`, `Q0a..`, `Q0b6..`, the last two digits are a pattern of cube roots of 1. The first unknown x0 runs over a tree of squares below a root square.

* `QK.Q<class>.F<k>`, `.G<k>`: heavy leaves of this tree. In such a leaf x0 lies in one square and the other unknowns lie in discs: a domain is seven discs, for mu, for R12 and R13 (squares of two distances), for w and for three factors P with P^2 R^3 = 1, and three marks that say whether the sign of such a P is fixed. One step takes the first domain of a queue and makes its discs smaller by the equations, again and again; then it drops the domain (no zero there), puts it back in two, four or eight parts, or keeps it as a piece that is looked at afterwards. A theorem says that the search, begun at this state, comes to that state within so many steps; the last one ends with an empty list. A printed state holds all domains that wait, so these texts are long.
* `QK.Q<class>.R<square>p<k>`, `.B<row>_<k>`: lighter leaves and whole root squares, several in one file, checked in one go; `.R<square>`, `.BB..`: a root square joined from its leaves; `.HK`: all root squares of the class.
* `RefA2Gc1.Q0aV1`, `Q0b6V1`, `Q1V1`, `HA2..`: the zeros of a part of the region lie in the charts of these classes, and the joins.

The discs are whole numbers, centre and radius in units of 2^-96, and every state follows from the first one by the functions of the checker. `program/disc_search.py` has these functions, each under the name that it has in the Lean modules; `program/make_file.py` writes the lines around the numbers.

* `data/leaves.tsv.xz`: one line a file (3,542), one entry a leaf: class, root square, square below it, kind of leaf, steps between two printed states.
* `data/small_texts.xz`: the other 617 files, 8 MB, as they are.

`bash make.sh MODULE OUT` writes the text of one file. It needs python3 (3.8 or newer), nothing else, and takes between half a second and eight seconds a file. There is no floating point in it, so nothing depends on the processor or on a library. It reads nothing from outside this folder (`INPUTS.tsv`: none).

All 4,159 files were written again and compared: 4,156 are the texts that were compiled, byte for byte. In the other three (`RefA2Gc1.HA2AsmV1`, `HA2AsmV2`, `HA2GlueV1`) some words of the comment were taken out (neutral head), statements and proofs are the same; `data/new_sums.tsv` gives the SHA-256 of these texts as they come out here, and beside it the SHA-256 of the text that was compiled.

## The texts (`RefA1H1`, `RefA1H2`)

* `RefA1H1.R1b1z.*`, `R1b1w.*`: a box of the region next to a heavy body without a zero. The certificate is a tree: a cut (one inequality gives one variable a better bound) or a split of the box in one variable, until every part is empty. It is checked in pieces.
* `RefA1H1`, the other names: the same for the other parts of the region, and the joins.
* `RefA1H2.R1d.*`: the deepest part of the region. Every zero there lies in one of eight known cells.

About 50 MB packed.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
