# Tubes on trees of tiles

`bash make.sh MODULE OUT` writes the Lean text of one of 54,668 modules of input 35 to `OUT/<its path>.lean`, byte for byte as it was compiled: 44,979 of the
names `CTKE.` and 9,689 of the names `OH2R15.`. 21 further modules `CTKE.` stand in the common library.

## What the files are

A kite of four bodies is described by two real parameters (x2, x3) and seven complex unknowns, which are a zero of seven equations; its two free masses
M2, M3 follow from them. A solution is *in scope* if 0 < x2 < x3, M2 > 0, M3 > 0 and M3 (x3 - x2) < 2 x2 (`InScope`).
One zero is followed over a rectangle of the two parameters. The rectangle is cut into halves again and again; the pieces are the tiles.

* **Certificates** (`.S000`, `.S001`, ..): up to 32 tiles each. A tile holds a cubic polynomial for the zero, an approximate inverse of the derivative, two
  radii and seven weights, all as whole numbers in units of 2^-80. The kernel computes the test `checkTileG` on them. By the library a tile that passes has
  exactly one zero in its tube over every point, and this zero has real W2, W3 (its first two unknowns) or comes from no solution in scope.
* **Trees** (`.Tree000` or `.Tree`): the tiles of the rectangle, the seams between neighbours, and the theorem `tube_ok`: `ValidTubeIS4`, four facts about
  the tube over the whole rectangle (closed; finitely many zeros over each point; every point of the box near one of its zeros belongs to it; each of its
  zeros has real W2, W3 or comes from no solution in scope).
* **Saved texts**: the same theorem for the mirror image of a tube (`.Sig`, with `.SigZ000`), a tube restated with its box in numbers (`.Match`), parts of
  trees (`.Sub000`), 657 tree files `CTKE.` that are put together in another way, most of them with several trees in one file, 177 tree files `OH2R15.` of
  folders with several trees, and one tube whose unknowns are scaled (`.Sc` with its 16 files of tiles).

## How they come out

`data/CTKE.tsv.zst` and `data/OH2R15.tsv.zst` have one line for each tree, or for a file of tiles that belongs to no single tree: the box, the shape of the
tree, the zero at the centre of every tile (IEEE doubles in hexadecimal digits) and few corrections of whole units in the last place. All other numbers of a tile follow from its box and
that zero: `program/sheets.py` computes them in double precision by fixed steps (`program/linear.py`: products and inverses of small matrices) and in whole
numbers; `program/deep_trees.py` knows the forms of this family. The 6,815 saved texts are printed from
`data/CTKE_more.tar.zst` and `data/OH2R15_more.tar.zst`; they hold no numbers that were searched, but for the 16 files of the scaled tube. The zeros themselves came from a search in floating point numbers that is not part of this folder.

`python3 -I -B program/all.py OUT LANES` writes all files at once and holds each against `data/CTKE_sums.tsv.zst` and `data/OH2R15_sums.tsv.zst`, the SHA-256
of every text as it was compiled; `OUT.tsv` in place of `OUT` writes only the sums.
`make.sh` compares too: if a text comes out otherwise it says so and ends with code 3.

## What it needs

Python 3 and, before Python 3.14, the program `zstd`. No numpy, no network, no Lean, nothing outside this folder. `PYTHON=/path/to/python3 bash make.sh ..`
names another Python. Before Python 3.13 it is some three times slower.

The numbers were first computed with the library numpy, on processors with AVX-512 and on others; the last digits of the two differ. Every line of the table
says which kind it was, and `linear.py` goes the single steps of that kind, so they come out on every computer.

Tried: in a bare Debian 13 (Python 3.13.5) this folder wrote all 54,668 files on an AMD processor, eight hours of one processor together, and all are equal
to the compiled ones; the 44,979 of `CTKE` were written on an Intel processor as well, with the same result. A single file takes one to three seconds.

## Code of others

`program/linear.py` follows, written anew, the order of the operations of OpenBLAS, LAPACK and numpy (BSD licences). `program/hypot_glibc.py`, eight lines, is taken
from the GNU C Library (LGPL-2.1-or-later). The licence texts lie beside these files.

## Compiling

Lean 4.35.0. The options were not collected; `MAP.tsv` has the usual ones with a question mark. The files read no data file and start no program.
