# Small files on zeros of type two, as texts

These are 76 texts, not a program. `texts.list` holds their names, `MAP.tsv` the patterns. Each text has its SHA-256 in the list of the Lean sources. Together they take 376 KB plain and 12 KB packed. They belong to input 33.

* `T2C.B_<label>V1`, `T2C.D_<label>V1` (72): over a region `B` or `D` of masses, one zero of the system, named by its label (two digits, a 0 and three signs `m` or `p`): over every mass of the region the tube set of this zero holds exactly one zero.
* `T2C.BD1GV1`: the 36 zeros of type 2 over the region `BD1`, in the form that the join of the pieces takes. `T2C.HSV1`: the rows of the regions as lists of half planes, and that each region lies where the pieces stand.
* `T13C.CB.PEV1`, `T13C.CB.pKtnV1`: two charts next to a corner of the mass region: the equations, the maps to the ten unknowns and back.

## Why texts

They are too few and too small for a program. A script wrote the 72 region files from a table of labels.

## What Lean reads while it compiles such a file

Only the imported modules.
