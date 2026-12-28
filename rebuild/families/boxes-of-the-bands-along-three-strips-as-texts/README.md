# Boxes of the bands along three strips, and their joins: as texts

26,461 modules of input 3 (names that begin with `CoreS1h1.`) whose Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. Two further modules with this beginning (`CoreS1h1.Lib.LiftM..`) stand in the
common library, and the 4,777 thick files `CoreS1h1.Gen..` have a program of their own.

## What the files say

Three strips `S1`, `S2`, `S3` of the space of the ends of curves of solutions are cut into lines (`L05283N`, ..), every line into
bands and band cells, and these into boxes.

* **Boxes** (`W<k>.S<n>..`, `T..`, `K..`): `RestBoxKillAll B` for the pieces of one band cell: no end of a curve of solutions with
  positive masses and the facts listed in `GBR9.Red9At` has its point in `B` (`Red9At` leads from these facts to `False`), apart
  from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. This sentence stands in the files `W..WM`,
  `TZ..` and `K..`; the other files with these letters hold the tests of the pieces. The points of `B` have a real positive ratio
  m4/m0. What they have besides differs from file to file: in `W..WM` the sign class "Mono" (`MonoGP3n`, a premise) and one of the
  labels that the file names; in `TZ..` |d45/d05 - 1| < 1/2 (`zetaNear1`); in `K..` this does not hold, and the file takes as a
  premise that the labels of such points are among those that it names.
* **Joins** (`J..`, `Glue..`, `Side..`): the files `J..` put the boxes of one band together. `Glue..` and `Side..` say: for every point
  of the class "Mono" (`MonoGPn`) with the facts of `GBRestQ.CoreGP` on a line, or on a side of a strip, there is a box `B` with
  `RestBoxKillAll B` that holds the point.

## Why texts and not a program

The numbers in the files are the result of a search in several steps (choice of the cuts, of the leaves and of the degrees), with
several editions of the programs. The search was not repeated here.

## Size

About 10 GB plain. Sorted by name and packed with `zstd -19 --long=27` about .6 GB: 27 KB for a box in the mean (up to 17 MB plain),
1 KB and less for a join. Measured on 640 boxes in 16 runs of neighbours spread over the whole list, and on 244 joins.

## Stored heads

In four of ten texts a comment (`/-! .. -/`) names the program that wrote the file together with the folder in which it lay. Mostly
it is the first one. There are five forms; in each of them
the folder, the part in front of the name of the program, has to go out, and only the name of the program stays: the same number of
lines, nothing else changed. A search over 17,792 of the texts found no other path and no address, machine or hour.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. While Lean compiles these files it reads no data file and starts no program.
