# Own-root records: exclusion tests, as texts

13,561 modules of the family `N3BOwnKS`, whose Lean texts go out as they are, in place of a program. They belong to inputs 24 to 27 and are used by the theorem `NPSOWN1.NPSClosedV1` on one region of the parameters (12 boxes by `NPCOWN1.FILL.StageNPCV13`).

`texts.list` has all names, one a line, sorted. `MAP.tsv` has one line for the family.

## The names

`N3BOwnKS.N3B_s19o128_r1_002.s19o128_r1_b43264.q14`: family, a folder of boxes (slab 19 of 128, root 1 of 3, folder 2; a few names have `N3_` and slabs of 512), the box, and, only where the module of a box was too long for one file, the part. The module without `.q` imports all its parts.

## What the files say

An own-root record (`N3BOwnR`, another package) is a certificate over one cell of a box. It holds a certified root and a list of tubes. Each tube encloses one class of zeros of the equations over the whole cell. A file of this family shows for the records of one box that the zeros in these tubes are excluded.

For every cell there is one block:

| name | content |
|---|---|
| `sdl`, `sd` | start values for the test, packed as pairs of integers |
| `ms` | which form of the test is used, for each class |
| `ls` | certified lower bounds, for each class, in units of 2^-60 |
| `sn` | a lower bound that belongs to the whole record |
| `kill_all` | the kernel evaluates one test over all classes that are kept |
| `kill_get` | the answer for each class |

A class that is not kept is held by another record; the merged cells (`N3BOwnMS`) say by which.

## Why texts and not a program

The numbers of these files follow from the numbers of the records `N3BOwnR`. A program that writes them would have to read those records first, which are more than ten times as large. The texts hold every number that Lean checks.

## Size

Measured on 10,031 of the 13,561 texts, sorted by name, packed with `zstd -9 --long=27`: 158 KB a file (933 KB plain, up to 12 MB), about 2.1 GB for all.

## Compiling

Our files were compiled with one thread and `-DElab.async=false`. On 257 files of harder boxes one file took 4 minutes in the middle and 16 minutes at most, and up to 13 GiB of memory. Lean reads no other files while it compiles them.

## The stored heads

The comment at the top of a file names the short name of a maker and the program that wrote it. These lines stay as they are, so every text has the published SHA-256.
