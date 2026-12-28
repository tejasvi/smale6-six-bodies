# Regions without an end, by sizes: as texts

15,505 modules of input 3, all names in `texts.list`: 11,719 of the package `VCBS` and 3,786 of ten smaller packages whose
names begin with `VCBS`. The 86 general modules they stand on (`VCBS.<Name>` with no further point, and `VCBSPL.FaceWHV1`)
are in the library and not in this list.

Each file takes one part of a region that a certificate describes, runs a test in integers over its small boxes
(`by decide +kernel`), and proves what follows there for an end. The texts were printed by a few dozen small programs out of
lists of certificates that a search had found. They are small, so they go out as they are; the programs are not needed.

## Size

Measured on 1,259 of the files (all of `VCBSST`, `VCBSGR2`, `VCBSGR3`, `VCBSGS`, `VCBSKC`, `VCBSGB2`, `VCBS.HF2H`, `VCBS.B`,
`VCBS.C`, `VCBS.HV`): 30.8 MB plain, 1.45 MB packed (sorted by name, long window); the largest kind takes 33 KB packed a file.
The other 14,246 were not measured. Compiled and packed, a file of `VCBS` has about 51 KB, all of them together .6 GB, so the
texts stay far below 2 GB.

## Checked

The 1,259 measured texts have the published SHA-256 of their module, every one of them.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. The files read no data file and start no program. The stored heads name a
maker, a program and a day; they are unchanged.
