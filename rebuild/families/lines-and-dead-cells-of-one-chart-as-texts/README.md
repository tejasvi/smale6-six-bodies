# Lines, dead cells and sign tests of the strips of chart S1, as texts

5,017 modules `MPC1..` whose Lean texts go out as they are; `texts.list` has all names. The other 41,192 files of the package, the slabs over the tube cells, are written by the program in the folder `slab-kills-of-one-strip`.

## What the files say

A *strip record* is a certified family of roots of the equations over two parameters (chart S1), cut into tube cells. For one record and one side the closing file puts together, cell by cell, that every gauge point on it with a real ratio r_K = m4/m0 from 1/20 to 1 lies in a set that is *killed* (`RG.RestBoxKillAll`: every end of a curve of solutions whose gauge point lies in the set satisfies `GBR9.Red9At`, three kinds of ends left out): either the slab files kill every slab, or the whole cell dies at once.

| names | number | content |
|---|---|---|
| `MPC1.Asm.S1`, `Asm.S1T` | 1,811 | one record, one side (R = the record, N = its partner set): the cover (`boxCoverR`, `boxCoverN`) out of the slab files, for points with a property that forces eps = 1; `S1T` = the trimmed records near the run-off end |
| `MPC1.Asm.S1D` | 626 | up to 16 sides at once, of records on which every cell dies at once |
| `MPC1.Asm.S1M` | 74 | one cell of a strip tile and one side: its solutions in the sign class Mono, and their conjugates, are covered by killed sets |
| `MPC1.Gen.SignP` | 1,619 | one record: cells that are killed for every slab, because one value of the chain has the wrong sign |
| `MPC1.Gen.T1D`, `T1D2`, `T1D3H` | 853 | up to eight records: cells, finer cells or half cells on which the relations and a real quotient of two entries exclude each other |
| 34 general files | 34 | the form of a slab kill for the charts S1, S2 and S3 and both sides, the covers of a cell by leaves |

They were printed by small programs out of lists of lines and cells; as texts they are thin, so they go out as they are.

## Size

1.8 GB plain, 24 MB packed (sorted by name, zstd with a window of 128 MB): the lines 2.3 MB, the dead lines 3.1 MB, the sign tests 2.2 MB, the dead cells 16 MB.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. While they are compiled the files read nothing but their imports.

## Stored heads

In the head comments (`/-! .. -/`) of the ten files of `names/general_files_head_changed.xz` a folder name in front of the name of the program that printed them is left out; nothing else is changed, the number of lines is the same. So these ten texts have another sum than the ones that were compiled, and their compiled files differ from ours in that one comment only.
