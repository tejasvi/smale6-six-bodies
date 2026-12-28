# Tubes along the face curve that are closed on their own certificates

A program with its tables: it writes the 175,893 Lean files whose module names begin with `ANFU.`, each byte for byte as it was compiled.

    bash make.sh ANFU.F1AG1t.FCw05yAG1k173d0 OUT
    python3 program/write_text.py --all OUT 32            all files, 32 at a time

## What a file says

A tube is a certified branch of solutions of the equations in one chart (six complex unknowns over a box of three real parameters): over every point of the box there is exactly one solution within given radii of six polynomials. The tubes themselves stand in the files `FCF.Box.<chart>.<tube>`; one such file holds several of them, `c0`, `c1`, ... The file `ANFU.<chart>.<tube>` closes them, one theorem for each:

    theorem c<number> : TF ..

`TF` (`ANFL.Tube.TF`, in the charts AG5b and C2G5b `TF5`) says: for every point of the box whose first two parameters are positive, and for every solution of the chart equations there that lies inside the tube, one of the alternatives in the list of the chart holds (`Alt`), for the solution itself and for its partner under the change of sign. The proof is a test in whole numbers along two trees that stand in the text: an inner node halves the box in one of its three directions, a leaf names the alternative that is tested on the whole part. The files `FCK..` put these theorems together for a whole cell.

162,052 of the files decide on the certificates that belong to the tubes. The other 13,841 also hold finer certificates, of higher degree, for the same box: `f<number>_X` (six polynomials, the centre), `f<number>_Y` (an approximate inverse of the Jacobian matrix), `f<number>_rR`, `f<number>_rI` (radii), the check of this certificate `f<number>_ok`; the theorem `c<number>` then also contains the proof that the finer tube lies inside the first one. 13,476 of them close one single tube (their names end with `_f<number>`), 365 hold up to twelve finer certificates beside the simple ones. (Tubes that need finer certificates for parts of the box stand in the folder `kills-of-tubes-with-finer-certificates`.)

## What the program does

* `program/certificate.py` computes a finer certificate over a box from a point near the branch: Newton steps to the solution, the solution and the inverse of the Jacobian matrix as power series, radii. All in double precision, rounded to integers over 2^64. Nothing in it has to be trusted: Lean checks every certificate with exact integers (`checkE`). The same file as in `kills-of-tubes-with-finer-certificates`.
* `program/write_text.py` finds the entry of a module and puts the numbers into the text.
* `data/charts.json`: the equations of the charts as straight-line programs.
* `data/entries/`: for every module its text, with a mark in place of the long numbers of a finer certificate, one letter for the setting (below) and the numbers from which each of these certificates starts: box and middle of the tube. 5,000 modules in a file, sorted by name; `data/entries.tsv` has the first name of each.

The trees and the choice of the finer certificates were found by a search in floating point; its results stand in the texts, the search is not in this folder.

## What does not repeat to the byte everywhere

The last digits of the finer certificates depend on the order in which the library for linear algebra adds up. Two kinds of processors were at work, so an entry has a letter:

| letter | variables, set before Python starts | files |
|---|---|---|
| a | `OPENBLAS_CORETYPE=SkylakeX` | 11,032 |
| c | `OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512` | 2,809 |

The program sets them itself. Letter `a` needs a processor with AVX-512; without one the program says so and writes a text with other last digits. One such text, written on a processor without AVX-512, was compiled: Lean accepted it, and our file directly above it as well (1 of 1 tried). In 41 of the 14,611 finer certificates the radii in our files are others than the program finds; there they stand in the text.

The other 162,052 files hold no such numbers and need neither numpy nor a special processor.

## Checked

All 175,893 texts were written by this folder as it stands (`--all`) and compared with the list of the files that were compiled: 175,893 equal, none different. Tried with Python 3.14.4 and numpy 2.5.3 (the wheel with its own OpenBLAS), Debian 13, AMD processor with AVX-512. The command `zstd` has to be there.

## Time

A file without a certificate of its own takes a tenth of a second (opening its table), a finer certificate one to three seconds on one processor; all files together some eight processor hours.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Options: `--threads=1 -DElab.async=false`.
