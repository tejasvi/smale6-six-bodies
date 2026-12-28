# Trees over boxes with a determinant test

A program with its tables. It writes 201,744 Lean files of nineteen packages `WSPSR..` byte for byte; `MAP.tsv` has one line for each kind, and every name
fits exactly one line. They stand below `P3A1R1.Row1V8`, `SPSROW0.R0X.RowP_A` and other rows beside the 39 inputs.

## What the files say

A region in four coordinates (the places of two bodies in the plane, the two others stand at 0 and 1) is cut into boxes of whole numbers over 2^24 or 2^30. For a
box there is a tree, and the kernel computes the check of the whole tree: `∃ t, checkDomTree 1 (box) t = true`, or `checkDet8Tree`, `checkDet9T3Tree` and others of
the same family; `ExistsDomBoxes` says it for a list of boxes. In a tree

* `split` halves the box along one coordinate, `contractDzDet` goes over to a smaller box that holds every point of the box at which a certain determinant is 0;
* a leaf is a box on which one of these tests has the wanted answer, with enclosures by linear forms: a distance is larger than 1 (`leafO`), the determinant is
  not 0 (`leafDzDet`), the multiplier is at most 1 (`leafDzLam`), signs contradict each other (`leafDzSign`, `leafPhiRef`), one weight is larger than the sum of
  the three others (`leafRefT1`), or each of 128 sign patterns is excluded or belongs to an 8 x 8 matrix that can be inverted on the whole box (`leafDet8`,
  `leafDomDet8`).

`Comb..`, `Row..` and the like put the statements of many such files together to larger boxes. The packages `WSPSR0C`, `5C`, `13C`, `13R0`, `15C`, `1C`, `1SB`
have trees of an older kind (`V2Tree`, `RTree`).

## The program

A leaf holds some hundred up to some thousand numbers, and every one of them follows from its box: enclosures of inverse powers of the distances, of the multiplier,
of the masses, of square roots, and approximate inverses of the matrices. They were computed by a program that searched the trees; `program/whole24.py` and
`program/whole30.py` are its functions for that, one for each scale, and `program/leaves.py` puts a leaf together. So `data/` keeps only the boxes of the statements, the
shape of every tree, the kind of each leaf and the few choices that the search made (which pair of rows gives the multiplier, which body is the
reference, which sign patterns are left). The search itself is not here: nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/<its path>.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many |
| `make_many.sh` | `bash make_many.sh NAMES OUT [LANES]`: the texts of all modules in the file NAMES, one name a line, in one call |
| `program/texts.py` | a whole text and its short form; what each mark means stands at its head |
| `program/leaves.py`, `whole24.py`, `whole30.py` | the numbers of a leaf, and the ways to write them (plain, packed into numbers of 48 or 56 bits a field, packed into words of 4096 bits) |
| `program/floats.py` | roots, powers and complex numbers in plain double steps and whole numbers |
| `program/print_texts.py`, `program/make_data.py` | writing the texts; how `data/` was made out of the finished texts |
| `data/<package>.zst`, `data/index.tsv.zst` | the short forms, and for every module its place and its SHA-256 |

Needed: `python3` (3.8 or newer, nothing beside its own library) and `zstd`.

## The same on every machine

The search took powers, roots and angles from the C library, whose last digit differs from system to system. Here they are computed in whole numbers and rounded
correctly, everything else is `+ - * /` on double numbers in a fixed order, so every machine writes the same text. Kept as they stand in the text are the trees of the
older kind, 3,354 of the 4,314,245 leaves (two rare kinds, `leafT3` and `leafFoldM2`, and eight others), and the numbers in 44,044 of the 799,141 theorems that narrow a
box.

## Tested

Every one of the 201,744 texts was written out of these tables by this program, with python 3.13.5, and has the SHA-256 of the list of the Lean sources.

## Size and time

37.5 GB of texts become 219 MB, more than half of it the packages with trees of the older kind. One text takes about a second; all 201,744 took four and a half minutes
on 64 processors.

## Compiling the texts

Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads no data file and starts no program. Most files have no comment; where there is a head `/- .. -/`, it names
the file and its boxes.
