# Cells, joins and closings at the run-off surface: as texts

22,782 modules of the package `EndS3sJT` of input 33, all names in `texts.list`. They treat the masses near the escape
surface S(1;2,3), where solutions run off: three branches of zeros on the one side of the surface (names with `P`), their
three partners on the other (names with `M`). `EndS3sJT.E3RegP` and `EndS3sJT.E3RegMW` say in plain words which masses are
meant.

These are texts, not a program: each file with its SHA-256 in the list of the Lean sources. `MAP.tsv` says what each kind
of file states.

## How the files hang together

1. `E3C.E3..` holds some small boxes of the parameters each, packed into large integers. The kernel decodes them and checks
   on every box that there is one zero in a tube.
2. `DE..G#` turns these cells into list cells with whole-number boxes, `FE..G#` excludes each of them as a common solution.
3. `JE..J#` and `QE..Z#` say which neighbouring cells hold the same zero, over a common box or at a common point.
4. For each of the six zones, `E3HPG.P0` to `P2` and `E3HMG.M0` to `M2` hold the tree of the boxes and the check that the
   linked cells cover the region; `P0z` to `M2z` gather joins and exclusions and close the zone.
5. `E3GroupP` and `E3GroupM` say the result for the three branches together.

The side `M` also reads the cells `CK1E3M`, and all files read the kit `S3sCov`; both are in other parts of this release.
Seven small files are written by hand (last line of the map); all others were written by programs out of a search.

## Size

2.15 GB plain, .59 GB packed (zstd, long window, files of one kind side by side), measured on all files.

## Neutral head

Five files had a line in their stored head that named an hour. It is left out, the number of lines is the same:
`EndS3sJT.E3GroupP`, `EndS3sJT.E3RegP` and `EndS3sJT.E3HPG.P0z.Fin`, `P1z.Fin`, `P2z.Fin`. `neutral_heads.tsv` has for each
the sum of the stored text and the sum of the text given here. Their compiled files differ from ours in this one comment;
statements and proofs are the same.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. The files read no data file and start no program.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 22,782 files 18,287 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
