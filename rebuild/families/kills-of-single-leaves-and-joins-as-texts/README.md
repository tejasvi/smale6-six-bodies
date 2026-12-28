# Leaves that the sign test leaves open, one by one, the joins of the sign tests, and one corner, as texts

11,644 modules of input 3 (8,522 of the package `RT0A`, 3,122 of `RTQK`) whose Lean texts go out as they are, in place of a program.
9,978 of the 10,323 modules `RT0A.Sg.K` with the sign tests themselves come out of the program folder `kills-of-leaves-without-real-masses`; the 345 of the first days are here.
`texts.list` has all names, one a line, sorted; `MAP.tsv` has the kinds with their numbers and one sentence for each; `names/` holds the
two lists that no pattern describes. The definitions and general theorems of the two packages stand in the library.

## What such a file says

A chart describes configurations near a double collision, a root of the chart is one branch of solutions, and the place of the root is cut
into leaves, small boxes of masses with one certified zero each (the certificates stand in other packages, `C143L1.E4.L..`).

* `RT0A.Sg`: over most leaves a quotient of two masses of the solution is never real (a real part of one quantity of the chart, computed from the numbers of the leaf, stays positive). The
  files `Sg.K` hold these tests, some leaves to a file; `Sg.Rw` puts the leaves of a root together, `Sg.Mx` does it for roots with a few leaves left open and names them.
* `RT0A.ON`, `ONP`, `ONB`, `OND`, `SX`, `SXR`, `ST`, `K2`: the leaves left open, one by one. Such a theorem says: if the leaf is certified, then every point of one class whose block lies
  over the leaf (theorems `can_..`) or over its mirror image (`par_..`) is killed, for the outer coordinate between 1/20 and 1. The proofs use certificates in other coordinates, size tests of
  the two end relations, or a sharper cover shared with other parts.
* `RTQK`: the leaves at one corner, in blown-up coordinates. `D` and `m` files hold certificates as whole numbers, `K` files the tests on the pieces, `J` files
  the leaves put together from their pieces.

The proofs are computations in Lean's kernel (`decide +kernel`) on the numbers that stand in the files.

## Why texts and not a program

Some ten small programs printed them, and the texts are small: 5 KB a file as packed.

## Size and packs

Sorted by name, with a long window: one pack, `part_00.tar.zst`, 54 MB, 5 KB a file; plain 0.92 GB. `TEXTS.tsv.zst` beside the pack has module,
SHA-256 of the text as it stands in the pack, and the pack.

## Versions and options

Lean 4.35.0 with the Mathlib of this release. Options of the command line: `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files
while it compiles such a file, and starts no program.

## Heads

The stored heads (`/-! .. -/`) name the program that printed the file; they stay as they are, so the texts have the sums of the list of sources, except
six: in `RT0A.Q3W.CvV1`, `CvV2`, `CvV3`, `ExV1`, `HiV1`, `HiV2` the place of a program was taken out of the stored head (same number of lines, nothing else
changed). The theorems of these six are the same, the stored head and with it the sum of the compiled file are not.
