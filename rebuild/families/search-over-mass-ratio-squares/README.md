# Search over squares of the second unknown

The files `RefA2D1.*`, with the small groups `RefA2D1h1.*`, `RefA2D1T.*` and the part files `RefLead1T.*Q<k>` cut from them: the covers near the degenerate point at the reference mass.

The six unknowns are x0, mu, x1, t, w and Lam; mu = Db / Da is the quotient of the area coordinates of the two light bodies, a complex number and not a ratio of masses, as the name of this folder might suggest.
A cell fixes a square of x0, a band for the absolute value of mu and two cube roots of 1. In the cell mu runs over a tree of squares. For every leaf of this tree a depth first search
goes through pairs of squares of two further unknowns: a piece without a zero is dropped, any other piece is cut into four. When the stack is empty, the leaf holds no zero outside the known ones.
A leaf can take many thousand steps, too many for one theorem. So the search is cut into segments of 30 steps (300 in the oldest files), and each theorem says: from this stack the search comes to that stack.

| names | what it is |
| --- | --- |
| `RefA2D1.CBX.<cell>.<square>.G<leaf>_<k>`, `H<leaf>_<k>` | file number k of a leaf, up to 20 segments, each checked by the kernel |
| `....L<leaf>` | all segments of the leaf together: the leaf is done |
| `....S<leaf>`, `X<leaf>` | a small part of the tree checked in one go |
| `RefA2D1.CBX.<cell>.<square>` | the cell: its tree with all leaves, and the cover that follows |
| `RefA2D1.KB`, `PDX`, `PDI`, `PD` | cells of an older search over the first unknown, joined from their leaves |
| `RefA2D1.KBH`, `PDIH`, `PDXH`, `PDH` | the heavy leaves of that older search, segment by segment, with the discs of every printed state (see below) |
| `RefA2D1.CB`, `Inv`, `Census`, `Asm`, `Heavy`, `HDFinalV4` | written by hand: the checkers, their soundness, the last joins; they stand in the library |
| `RefA2D1h1.Part`, `RefA2D1T`, `RefLead1T` | dear theorems of the first group in files of their own |

## The program

`bash make.sh MODULE OUT` writes the text of one file. It needs python3 (3.11 or newer), nothing else. One file takes two to eight seconds, nearly all of it for reading the tables; a heavy leaf takes from half a second to five seconds. It reads nothing from outside this folder (`INPUTS.tsv`: none).

A stack is the piece on top and the later siblings of every level above it. So the path from the root to the piece on top gives the whole stack: one digit a level,
0 to 3 = child of a cut of the first square, 4 to 7 = child of a cut of the second one. The tables keep these paths, `program/search_files.py` writes the squares out again.

* `data/leaves.tsv.xz`: one line a leaf (17,847): cell, leaf, form, segments a file, number of segments, form of the joining file, number of steps, notes on single files, and the paths after every segment.
* `data/steps.tsv.xz`: files whose theorems are proved step by step (or in steps of 3 or 5): the paths in between, or one letter a step (x = piece done, a, b = first or second square cut).
* `data/forms.jsonl`, `data/leaf_forms.jsonl`: the text around the numbers, 94 and 8 forms.
* `data/texts.xz`: the files that follow no form, two of them written by hand; their stacks are paths too, between ⟪ and ⟫.
* `data/parts.xz`: in the same way the single steps of the dearest theorems, `RefLead1T.<cell>.<file>P<theorem>_<part>` (with `S` and `U` for finer cuts), and the 165 files that join them.

All 212,278 files that this program covers were written again and compared: 212,274 are the texts that were compiled, byte for byte. In the other four (`RefA2D1.CBX.E12b2.R0910Q00`, `Q01`, `Q10`, `Q20`) a word of the stored comment was made neutral (neutral head), statements and proofs are the same. `data/new_sums.tsv` gives the SHA-256 of these four texts as they come out here, and beside it the SHA-256 of the text that was compiled; only line 5, a comment, differs.
Of the part files `RefLead1T.*Q<k>` 165 were cut once more afterwards (`data/parts_not_here.txt`); these and the single steps below them are the 8,810 files of `data/parts.xz`.
Nothing depends on the processor or on a library: there is no floating point in it.

## The heavy leaves

7,219 files (`RefA2D1.KBH`, `PDIH`, `PDXH`, `PDH`), 15.6 GB of text. Here x0 lies in one square, and the other unknowns lie in discs. A domain is seven discs, for mu, for R12 and R13 (squares of two distances), for w and for three factors P with P^2 R^3 = 1, and three marks that say whether the sign of such a P is fixed. One step takes the first domain of a queue and makes its discs smaller by the equations, again and again; then it drops the domain (no zero there), puts it back in two, four or eight parts, or keeps it as a piece that is looked at afterwards. A printed state holds all domains that wait, so these texts are long.

The discs are whole numbers, centre and radius in units of 2^-96, and every state follows from the first one by the functions of the checker. `program/disc_search.py` has these functions, each under the name that it has in the Lean modules; `program/heavy_files.py` writes the lines around the numbers.

* `data/heavy.tsv.xz`: one line a file, one entry a leaf (14,597): setting (masses, band of the absolute value of mu, two cube roots of 1), square, steps between two printed states, and for the kept pieces the boxes of the census that they use.
* `data/boxes.tsv.xz`: the 732 boxes of the census that occur.

88 of the files were cut into parts: `D` the definitions, `S<n>` one state, `T<n>` one segment, and the file itself puts them together (3,126 files `RefA2D1.KBH.C12b4.*`). A part takes as long as its whole leaf.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
