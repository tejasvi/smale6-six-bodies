# Tubes of solutions beside the inner zero curve of d35

This folder writes 21,566 Lean files: the modules `RCSQ.Box.<frame>.<cell>`, `RCSQ.Kill.<frame>.<cell>` and `RCSQ.Row.<frame>.<cell>`, 7,188 of each kind, and `RCSQ.Frame.NZ3V1` and `RCSQ.Frame.NZ7V1`; the two other frames `NZ1V1` and `NZ5V1` are in the library. The files are used in input 3, below the module `CoreTopFinalV41`.

## What the files say

Near a curve in the parameters rho2, rho3, s on which the solutions with d35 = 0 lie, two charts describe the solutions of a system of six equations: the frames `NZ1` and `NZ5` with the six complex unknowns a2, 1/d25, d35/d25, d12, d13, d23/d25, the frames `NZ3` and `NZ7` with a2, d25, d35, d13/d35, d23/d35, d12. A frame writes rho3 = rc(rho2) + x ra(rho2) and s = 1 - y rb(rho2) with three polynomials rc, ra, rb, so x and y take the place of rho3 and s.

* A **Box** file holds one to several certificates, each over a small box of the three parameters. Its theorem `c<i>_tube` says: over this box there is a continuous family of solutions, each of them is isolated, a narrow tube around the family contains no other solution, and each unknown stays in a rectangle that is written down (`c<i>_T`).
* The **Kill** file of the same name proves for each of these tubes that every solution in it with 1/d25 not 0 (in the third chart: d35 not 0) meets a criterion with which the files above rule it out, and its sign partner too (`ANFL.K2P`, in the third chart `ANFL.K3P`).
* The **Row** file puts both into the form in which the cover above asks for them (`FaceJ.RowN`, in the third chart `FaceJ.RowN3`): at every place of a given box of the parameters at which rho3 lies between two bounds and s is large enough there is a solution with its unknowns in given rectangles, and it meets the criterion unless 1/d25 (d35) is 0.

## How to call it

```
bash make.sh RCSQ.Box.NZ5.QE30x69n0 OUT     # one file; a Box file takes some seconds
bash make.sh --all OUT                      # all files
bash make.sh --list                         # only the names
```

It needs Python 3.8 or later and the program `zstd`. With python-flint a Box file is written about three times faster (5 seconds in place of 15); without it the same bytes come out. Nothing is read outside this folder (`INPUTS.tsv`: none).

## Where the data come from

A certificate is a box, a centre (six polynomials of degree 7 in the three parameters), the inverse of the matrix of derivatives (36 polynomials of degree 5) and six radii. They were found by a search in double precision; nothing about them has to be believed, Lean checks every certificate. As texts the files take 5 GB, nearly all of it coefficients.

`data/boxes.tsv.zst` holds for each certificate only the box, the twelve constant terms of the centre, the radii, and one sign for each coefficient. `program/series.py` predicts the coefficients from box and constant terms by the iteration that found them, written out in single operations, so that every computer predicts the same; the signs say where and by how much a coefficient differs from the prediction (`program/certificates.py`). Everything else in a Box file, the magnitudes, the final radii, the rectangles, follows by exact integer arithmetic (`program/tube_text.py`). The Kill and Row files are forms with numbers.

## Same bytes

All 21,566 texts were taken apart into these tables, written again from them by this program and compared with the published list of SHA-256 sums of the Lean texts: every one is the same. The 7,188 Box files hold 28,744 certificates; the tables take 63 MB. Afterwards the finished folder wrote all 21,566 texts a second time, and every one again had the published sum.

The heads of the files name the programs and the makers that wrote them first, in short names without any other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean --threads=1 --tstack=4194304 -DElab.async=false -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`: Box, then Kill, then Row. The large stack (4 GiB, `--tstack` counts in KiB) is what our own runs had; whether a smaller one is enough was not tried. While Lean compiles such a file it reads only the files that it imports and starts no other program.
