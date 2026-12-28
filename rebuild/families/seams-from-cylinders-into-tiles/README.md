# Seams from cylinders into tiles

This folder writes 31,575 Lean files: `HpLB4.PSeamI.<seam>.*`, `HpLB4.Cyl.*`, `HpLB4.Xfer.*` and a few of their neighbours, and the large files of
`HpLB4e.PSeamI.<seam>.*`.

## What the files say

Around a curve of solutions lies a cylinder: a list of boxes A_0, A_1, .. in x, s and one complex coordinate q, each with a tube that holds the solution
over the box. The cylinder ends at a face s = s0; behind it the solutions are held by tiles, boxes in two real parameters with a tube of their own. A seam
says: on the face, for x between XA and XB, a solution in the cylinder or in its mirror image lies in the tube of one of the tiles (theorem `hcyl` of the
module `All`).

* `T<n>`: for each box A_j a theorem `lx_j`: A_j goes over into the tiles as a whole (`leafOkS_direct`), or it is cut into parts (at most four in these
  files), and each part has a tube of its own that fits to A_j and goes over into the tiles.
* `F<n>`: forty parts of the boxes with larger trees of cuts. For a part the file defines the tube (`f<j>_<i>`: a quadratic polynomial in the four variables
  for each of six unknowns, an inverse matrix, two radii, six weights), and the kernel evaluates the test `fineOkS` (`by decide +kernel`).
* `G<n>`: puts the parts of the larger trees together.
* `Base`, `J`, `K`, `KCov`, `All`: the lists of tiles, bridging tiles where the two sides do not meet, and the seam as a whole.

## How to call it

```
bash make.sh HpLB4.PSeamI.h00_XH00pE.F3 OUT      # writes OUT/HpLB4/PSeamI/h00_XH00pE/F3.lean
```

It needs `zstd` and Python 3 with numpy (`PYTHON=..` names the interpreter), and it reads nothing outside this folder (`INPUTS.tsv`: none). An F file takes
a few seconds of one processor, a T or G file less. Python 3.13 has a fused multiply-add; older versions compute it with fractions, which is much slower.

## What is computed and what is data

`data/seams/<seam>.json.zst` holds, for 63 seams, the face, and for each box A_j that is cut its middle and half widths, the solution over its middle,
the weights of the six unknowns, and the tree of cuts: one letter a cut (halves in x, Re q or Im q), one digit a part (how often its outer radius is
doubled until it fits to A_j). All numbers of a tube are computed (`program/leaf.py`): the solution over the middle of the part by Newton steps from that of
the part above, the quadratic prediction, the inverse matrix, the radii; then the tests of the Lean function are repeated in whole numbers
(`program/models.py`), because their answer decides which of three forms the certificate takes.

`data/texts.tar.zst` holds the other 4,506 files as texts: definitions of the cylinders, small files, and five seams of an older form.

## Same bytes

All 27,069 files that the program writes were written again with it (942,178 tubes) and compared by SHA-256 with the files of the proof: all are the same.

Eight of the stored texts (`HpLB4.WallT1.*`, `HpLB4.WallT2b.*`) have a neutral head: the path of a file was taken out of a comment, which stands in the
compiled file too.
`data/new_sums.tsv` holds the SHA-256 sums of the published text and of this one for these eight; all other files have the published sum.

## The processor

The numbers hang on the last digits of small linear systems (six rows, complex), and a linear algebra library solves them in an order that depends on the
processor. `program/linear.py` writes out the two orders in which the files were made (form 0: processors with AVX-512, form 1: AVX2; the seam says which
one), so that every processor with AVX2 and fused multiplication (most since about 2013) gives the same bytes. numpy is used for sums and products of arrays
only; on a processor without these instructions its products of complex numbers are rounded twice, and then the files F and most files T come out with other
last digits. `make.sh` does not say so: compare with the published SHA-256. The order is that of OpenBLAS 0.3.34, found by comparing numbers.

## Versions

Lean 4.35.0. Made with Python 3.14.4 and numpy 2.5.3.
