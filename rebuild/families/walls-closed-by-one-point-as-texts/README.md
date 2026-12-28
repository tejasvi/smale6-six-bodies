# Walls closed by one point: as texts

163 modules, `K03T2...` (106) and `K03T4...` (57), of input 33 (theorem `D3ASM1.LastThmR23`); all names in `texts.list`.

The space of masses is cut into pieces, and over each piece the solutions are enclosed by certified cells. Two pieces that touch have to carry the same solution through their common wall. Each of these files proves it for one pair of pieces, by way of one mass point of the wall: it holds a small certificate of a solution at that point (`K`, checked by `decide +kernel`), shows that the point lies in a cell of the first piece and in a cell of the second, and that the discs of the certificate lie inside the discs of both (`inA`, `discA`, `inB`, `discB`). The theorem `w0` puts this together: over all masses that the two pieces have in common, every solution that lies in the one lies in the other (`Wall`).

They were printed by a program out of lists of pairs and points that a search had found. They are few and short, so they go out as they are.

## Size

12 KB plain a file, 0.6 MB packed together. All 163 texts were held against the published sums: 163 of 163 are the same.

## Compiling

Lean 4.35.0, with the imported files on `LEAN_PATH`. The options in `MAP.tsv` are those of the maker's script for files of this kind, with a question mark, because we did not compile them again. The files read no data file.
