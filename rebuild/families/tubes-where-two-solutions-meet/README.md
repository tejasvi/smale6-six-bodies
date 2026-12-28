# Tubes in which two solutions meet

This folder writes the 51,423 Lean files whose names begin with `HpH2TF`. They belong to input 35 (theorem `H2bP2FinalV1`). Every text comes out byte for byte.

## What the files say

The six-body equations are reduced to seven equations in seven complex unknowns with two real parameters `x2`, `x3`. Along some curves in the plane of the parameters a solution meets one of the solutions in which all bodies lie on a line (known in closed form, up to three signs). Close to such a curve no box holds a single solution. So a box of the plane that such a curve crosses is covered by leaves of two kinds:

* a **fold leaf**, at the curve: one certificate encloses both solutions together;
* a **pair leaf**, away from the curve: one tile encloses the first solution, a second tile the one in closed form.

Lean checks every certificate with integers at scale 2^80 (Krawczyk tests with Taylor polynomials), and then that neighbouring leaves fit along their common sides. The union of the enclosed sets is then a valid tube over the whole box (theorem `tube_ok`, predicate `HpG354L.TubeMasterV1.ValidTubeIS`): it is closed; over every point it holds only finitely many solutions; a solution inside it stays inside when the parameters move a little within the box; and every solution in it has the property `KillPredRealWInScope` (WORDS.md): a configuration in the range that the proof treats, whose solution lies in the tube, has real W2 and W3. There are 847 tubes with 1.9 million fold leaves and 2.4 million pair leaves.

One tube `HpH2TF.<name>` consists of these files:

| file | number | content |
|---|---|---|
| `S<k>` | 8,649 | the tiles, 600 in a file |
| `F<k>` | 15,042 | the fold certificates, 128 in a file |
| `L`, `QF` | 847 each | the lists of the files `S` and `F` |
| `Q_<g>` | 12,361 | parts of the splitting tree with at most 640 leaves, with the test of all their sides |
| `QD`, `QS<k>` | 832 and 11,127 | the upper nodes of the tree, and in each file `QS` the common side of the two halves of one of them |
| `QR<i>` | 24 | for one large tube: the references of the leaves are in range |
| `Q` | 847 | the whole tree |
| `Tube` | 847 | the theorem `tube_ok` |

## How to call it

```
bash make.sh HpH2TF.C9889r325.S0 OUT                             # one file
python3 program/write_module.py --tube C9889r325 OUT 8           # all files of one tube, 8 processes side by side
python3 program/write_module.py --names C9889r325                # the names of the files of a tube; without a name: of all tubes
```

It needs Python 3.13 or later and nothing else: no numpy, no compiler, no special processor. (An older Python, tried from 3.9 on, gives the same texts, but five to ten times slower, because the operation "multiply and add with one rounding" is then done with fractions. So does a C library that rounds this operation wrongly on a very old processor; the program looks.) A file `S` takes about ten seconds of one processor, a file `F` three seconds, the others less than a second (some seconds for the tree of a large tube). All files together take about 35 hours of one processor and give 60 GB of text.

Nothing is read outside this folder, and no other text is needed. While Lean compiles these files it reads and starts nothing.

## Why the digits are the same everywhere

The certificates were found with numpy. Their last digits depend on the linear algebra library behind it (OpenBLAS), which takes other routines on processors with AVX-512 than on those without. Both forms were used; the table of a tube says which one. `program/plain_matrices.py` writes out what the library does for these small matrices, in both forms, in single operations with double precision (inverse, linear system, products, and one least squares problem whose matrix is always the same). So every processor gives the same digits.

## The data

`data/<name>.xz`, one table for each tube, 150 MB together. It holds the box and the leaves, and for every pair leaf the first solution at the centre with all its digits. The second solution has a closed form, and a fold certificate needs only box, radius and signs. Beside that the tables hold the weights of those tiles that do not pass with the plain ones, and corrections of single numbers. The corrections are there because some numbers of a tile are 0 in exact arithmetic and hold only rounding noise, and this noise depends on digits of the first solution below 2^-80, which the texts do not hold. The format is described at the head of `program/tube_data.py`.

The last file of each tube has a stored head that names its maker by a short name; it stands in the table, because the text needs it for its sum.

## The program

* `program/write_module.py`: the command above
* `program/tube_text.py`: the texts of all files, from the leaves
* `program/tube_data.py`: reads the tables
* `program/cert_numbers.py`: the numbers of a tile and of a fold certificate, with a copy in whole numbers of Lean's test, which chooses the radii
* `program/plain_tile.py`: the equations, their series on a small rectangle, and Newton steps
* `program/plain_matrices.py`, `program/least_squares.json`: the linear algebra, and the factors of the one fixed matrix

## Tests

Every one of the 51,423 files was written from this folder with Python 3.13, and its SHA-256 sum is that of the published list; 3,000 of the files `S` were also written with Python 3.14. The files of 42 small tubes were also written on a processor of another maker, and some of them with the instructions FMA, AVX2 and AVX-512 switched off in the C library: the same bytes.
