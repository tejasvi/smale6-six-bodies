# Tight enclosures of certified roots over finer grids

50,322 files of five packages (`MAP.tsv`), all used in input 3. A *certificate* encloses one solution of the six (or twelve) equations of a chart over a rectangle of two real parameters. That enclosure is wide. The files of
this folder divide the rectangle into a grid of K x K small boxes and enclose the same solution over each of them again, now tightly: by a polynomial of degree two in the two parameters for each unknown, with a radius.

* `K03HGK3.Tight<kind>.<chart>.L<n>.R<i>`, 42,517 files: row i of the grid over the certificate n, one theorem `tight_<k>` for each small box (i, k). `..R<i>C<k>` holds a part of a row, from the column k on. K is 1, 4, 8, 16, 32,
  64, 128 or 256 (179,855 small boxes in all). In a few files the second side is cut into halves, quarters or eighths of the boxes of a coarser grid, with whole numbers as ends.
* `K03HGK3.TightBL.<chart>.L<n>`, 4,681 files: the 16 x 16 grid out of the 4 x 4 grid of the same certificate, 256 theorems a file. The polynomials are the ones of the larger boxes, cut down to the small ones.
* `K3TB.TightBK4..`, 676 files, `DHTUBE.T<K>..`, 1,593 files, `RBCL.TightB..`, 680 files, and `CORECL.TightBK256..`, 91 files: rows of grids of the same kind for the certificates of other parts of the proof (10,471 small boxes). 24 of them
  (`RBCL.TightBU128V16`) have 128 rows and 16 columns.
* `K03HGK3.TubeCells..`, `K03HGK3.TubeKill..`, 84 files: a tube round a curve cut into cells, and the test that each cell is free of solutions of the wanted kind. These 84 lie here as stored texts.

62 of the 50,322 names stand in the library too, with the same text.

## How to write a file

    bash make.sh K03HGK3.TightBK4.S1.L08844.R00 OUT        one module
    bash make_many.sh NAMES OUT                            all modules named in the file NAMES (one a line), on all processors

Needed: Python 3.8 or newer, nothing else: no numpy, no compiler, no network. Whole numbers only, so every processor writes the same bytes. Several calls may write into the same OUT at the same time. A single call takes half
a second to a second; all 50,322 files together take less than two processor hours.

## What the program does

`program/write.py` writes the text of a module byte for byte as in the list of the Lean sources. All numbers are whole numbers over 2^80.

1. `data/files.xz` says for a module which certificate it belongs to, the grid, the row, the columns, and for each small box how many Newton steps the text has (one digit a box: 1, 2 or 3).
2. `data/certificates-<list>.xz` holds the certificates: the centre and the half widths of the rectangle, the centre of the solution, its slopes in the two parameters, and the radii. A number written `m^e` is m times 2 to the
   power e.
3. Over a small box the certificate gives the first enclosure (`X0`). For each step the program computes the slopes of the equations over the enclosure (`program/equations.txt`, equal parts written once), the inverse of their
   matrix as a linear function of the parameters, to the nearest 2^-80 (`Y0`, `Y1`, ..), and the enclosure after the Newton step (`X1`, `X2`, ..). The products are rounded down and the radii up as the kernel does it when it
   checks the step.
4. The rest of the text follows from the names. The comment at the head has one form for each edition of the program that wrote the texts first (`program/heads.txt`).

`write.py -sums FILE` writes no text and prints `module TAB SHA-256` for all of them; `write.py -list` prints the names.

## Data

`data/` holds everything (8 MB); there is no other input (`INPUTS.tsv`: none). Lean reads no file and starts no program while it compiles such a module.

## What was checked

Every one of the 50,322 texts was written by the program of this folder, and its SHA-256 is the one of the list of the Lean sources. With one digit of one certificate changed, exactly the files of that certificate come out
otherwise.

The stored comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning.
