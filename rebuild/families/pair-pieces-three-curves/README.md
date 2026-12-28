# Pieces of the covering near three curves (41,048 files, `NPPC1.c2`, `NPPC1.c3`, `NPPC1.c5`)

## What the files say

Along three curves in the parameter space (`c2`, `c3`, `c5`) the zeros of the class systems come close to a dividing curve or to each other.
There the covering is made of 4,677 small boxes in `w`, `q`, `t`. Each box is one piece, 8 or 10 files with the box in their name (`w7222d8192` = 7222/8192; two
numbers with `x` between them = the two ends of an interval):

* `L0` to `L4`: up to 24 certificates each, for single zeros. A certificate is one long number in hexadecimal digits: root, first derivatives, approximate inverse
  and its derivatives, a shift of degree three, radii and rectangle. `KT4X.cA` is the whole test of such a number.
* `P00`, `P01`, ..: certificates for two zeros that meet or nearly meet, taken together.
* `LU`, `UD`: the boxes as numbers, the dividing curve as a sign condition, and a tube for the auxiliary quantity `U`.
* `Piece`: puts them together. Every certified zero is excluded by a sign, no two are the same, and they carry the full weight 120, singles one, pairs two.

## How the texts are made

`bash make.sh MODULE OUT` writes `OUT/<path of the module>.lean`; `bash make_many.sh NAMES OUT` writes all files named in the list NAMES (one name a line) on all processors.

A text consists of a frame and of the numbers of its certificates. The frame is the text with a mark in the place of every certificate of a single zero; long lines that occur in many files stand once in
`data/lines.xz`. For each of the 553,976 certificates of the files `L0` to `L4` the tables keep the root at the middle of its box (14 double numbers), 14 radii and 14 small numbers (the
half-widths of its rectangle minus the plain formula `half_widths` in `program/forms.py`). **Everything else in a certificate is computed** from the seven equations of its class (`data/equations.json.xz`),
from its box (file `LU` of the same place) and from the root (`program/branch.py`, `program/series.c`): the slopes, the Taylor coefficients by Newton's method on truncated polynomials, the inverse matrix, and its
slopes by centred differences. The other files (`P..`, `LU`, `UD`, `Piece`) stand in the tables as they are, folded up.

`data/NPPC1.xz` is a chain of blocks of up to 1,500 files, 68 in all, 157 MB together (3.8 KB a file); `data/index.json` names for each block its first module, its place, the sizes of its seven parts and the number of its files. Each part is an xz
stream of its own: names, forms and lengths; frames; roots; radii; small numbers; bounds (empty here); corrections (empty here). The numbers are stored as planes of bytes, written as hexadecimal digits, see `block` in `program/write.py`.

## Same bytes

All 41,048 texts were written out of this folder by its own program and have the SHA-256 sums of the list; and once more with
`program/series.c` compiled for a processor without fused products (that step in software): again all the same.

The numbers are found in double precision, and our files were made with the matrix routines of a numerical library whose last digits depend on the kind of processor. Each file `L0` to `L4` carries a letter:
`S`, made on processors with AVX-512 (17,375 files), or `H`, made on processors with AVX2 only (6,010 files). `program/series.c` writes out the steps of both kinds one by one, with fused products only where the
library had them, so **every processor gives the same bytes**. numpy is used only for exact steps on whole tables (rounding, shifting, sorting into place).

## Where the numbers come from

They were searched: Newton steps from known solutions to the middle of the box, an approximate inverse and a polynomial shift in double precision, rounding,
then radii that pass the test. Where a box was too large it was cut. The search is not part of this folder, it keeps its result. Lean tests every number anew, so it does not matter how it was found.

## Versions and time

Written with Python 3.14.4 and numpy 2.5.3 on AMD processors (Zen 4 and Zen 5). The program needs Python 3.11 or later, numpy and a C compiler (`cc`, or its name in `CC`; or a compiled library, see `library` in
`program/branch.py`), and reads nothing outside of this folder. A file `L0` takes about 0.6 s alone, within a long list about 0.05 s of one processor.
Lean 4.35.0, options `--threads=1 -DElab.async=false -Dweak.linter.all=false`. A piece of single zeros takes Lean about 6 minutes in all, one with pairs about 13. The files read nothing
but their imports and start no program.

## The head of the texts

The comment at the head of each text names in one short word the writer of the program that made it. It has no other meaning and stays, because Lean stores this comment
in the compiled file. Another 4,417 files of this family (`NPPC1.c5x`) come out of another program and stand in another folder.

The single steps in `program/series.c` stand in the order in which the free libraries OpenBLAS and numpy take them; the file begins with their notices and licences (BSD).
