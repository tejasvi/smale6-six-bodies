# Cells joined into sheets (input 33)

`bash make.sh MODULE OUT` writes the Lean text of one module to `OUT/<its path>.lean`. `bash make_many.sh NAMES OUT LANES` does it for a file with module names, or for all with the word `all` in place of the file, `LANES` processes side by side; for many modules this is much faster, because the tables are read once. The folder writes the 6,331 modules `EJ1GJ.*`: 2.2 GB of text, 4.3 MB here. Needed: bash and Python 3, nothing else.

## What must be there first

The 4,218 modules named `F` hold numbers of cells whose certificates are other files of the proof. They import them, and the program reads them below the same `OUT`: 5,932 modules `PEGC.L..` (written by the folder `cells-in-escape-coordinates`) and 23,081 modules `ENDCOV1E..` (written by the folder `packed-cells-on-fifteen-charts`). `bash make.sh MODULE -` lists the ones that a module needs: twelve on the average, at most a hundred. If one is missing the program names it and writes nothing for that module. The other 2,113 modules need nothing but this folder.

`samples/` holds seven finished texts, one of each kind; for the `F` text among them, `EJ1GJ.U2.NcF0001`, the texts that `bash make.sh EJ1GJ.U2.NcF0001 -` lists have to be there first.

## What the files say

Near one face of the region of masses the zeros of the system are followed in coordinates in which zeros that run to infinity stay finite. A cell is a box of three parameters together with one zero of eleven equations over it. Its certificate says that at every point of the box a tube, a box around a polynomial centre, holds exactly one zero. Five sets of parameters ("charts") are in use. The files here join such cells, also cells of different charts, into sheets. `P0`, `P1`, `U2`, `M0`, `M1` are five zones, each with its own numbers for the cells.

* **`F<n>`** (and `NbF<n>`, `NcF<n>`, .., `X0F<n>`: cells that were taken up later): up to 100 cells. `def D<k> : CD` holds the numbers of cell `k`: a code of the coordinates, its region of masses (six whole numbers in units of 2^-40), middle and half widths of the box, 22 outer and 22 inner radii, and some points of the box, each with the values of the 22 polynomials of the centre (eleven real parts, eleven imaginary parts, in units of 2^-64). `theorem K<k> : CKD F T D<k>`: these numbers belong to the certificate, and over the region the tube holds exactly one zero, for which three linear inequalities hold. The kernel computes the comparison and the test for the inequalities.
* **`C<n>`** (`NbC<n>`, ..): up to 300 contacts. `theorem C<a>_<b>`: at one stated point of the masses the cells `a` and `b` hold the same zero.
* **`G<s>`**: the list of all cells of sheet `s` and of their regions. `Gj0`, `Gk0`, .. are lists that grew out of an older one.
* **`S<s>_<n>`**: one slab of a sheet, all regions that meet an interval of the coordinate x, cut to it. The tables of the file settle every pair of regions whose hulls meet: by a contact, or through a third region at an exact common point. `theorem S<s>_<n> : SlabF ..`: in the slab any two cells of the sheet hold the same zeros wherever they meet.
* **`T<s>`**: the slabs together: the cells of the sheet are one part with exactly one zero over every mass, and the three inequalities hold at all zeros. **`U<s>`**, **`W.._<n>`**: the same with the strip up to the face of the region. **`V`**: 18 contacts through a third cell.

They stand below `D3ASM1.LastThmR23`.

## How a text is made

Everything is computed with whole numbers and fractions; no floating point is used.

* **Cells** (`program/sources.py`). Stored are the module and the place of the certificate, the region, and the form of the sentence. Box, radii and polynomials are read out of the certificate. The four numbers `g := ..` belong to the interval of x of the box; they are stored once for each of the 5,419 intervals.
* **Contacts** (`point` in `program/regions.py`). Stored is the pair of cells. The point is a short common point of the two regions by a fixed rule with one of four settings; the first setting holds for all but 68 of 577,301 pairs; 57 of these need another setting, for 11 the point itself is stored. The values of the polynomials there are exact, rounded to units of 2^-64. 133,788 of the pairs belong to contacts that the proof does not use, but their points stand in the `F` files; 14 more points are stored for themselves.
* **Lists** (`order`). Stored is which cells belong to a sheet. The list is ordered by halving again and again across the widest coordinate.
* **Slabs** (`slab`). Stored are the two ends and the pairs that are settled by a contact, in their order. Hulls, common corners, the 4.7 million rows through a third region and the lists of neighbours are worked out again.
* The 81 modules `T`, `U`, `W` and `V` are stored as texts (`data/texts.tar.xz`).

Which cells and contacts to take came out of a search in floating point that is not in this folder. It is not needed to read or to check the files: Lean checks all of them.

`data/sentences.txt` has the 43 forms of the theorems `K<k>`, with places for the numbers of the cell, its module, its place there and the four numbers. `data/<zone>.xz` has one column a line, name TAB numbers (`+` before the name: differences; `=`: words); `class Zone` in `program/texts.py` reads them.

## Which bytes come out

The texts are the same byte for byte as in the list of the Lean sources, all 6,331. The first comment of a file names the program that first wrote it; Lean keeps it in the compiled file and it stays as it is. The program uses no floating point and no library besides Python's own, and the one place where the order of a set of two numbers matters is written out (`two` in `program/regions.py`), so the processor and the version of Python make no difference. Tried with Python 3.13.5 (all 6,331 files) and 3.14.4 (326 files by lot, all kinds).

One module takes a few seconds, most of it for reading the tables; all 6,331 together took between 33 and 49 minutes of processor time.

## Code of others

None.
