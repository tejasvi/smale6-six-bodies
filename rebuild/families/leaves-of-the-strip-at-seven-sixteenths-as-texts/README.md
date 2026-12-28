# Leaves of the strip at 7/16: as texts

26,391 modules of the package `K35H7M6` of input 33, all names in `texts.list`. They treat one strip of the parameters, the
one at 7/16, in two charts: `S716C` with the parameters `h`, `Lp`, `v`, and `S716L` with `nu`, `z`, `kap`.

These are texts, not a program: each file with its SHA-256 in the list of the Lean sources. `MAP.tsv` says what each kind
of file states.

## How the files hang together

1. A leaf (`S716C.B#.<list>.L#`, 23,521 files) is one small box. It holds the numbers of a contraction with second-order
   polynomial models, packed into one integer, and the kernel checks a few inequalities about them. `S716LLeaf` holds four
   leaves of the second chart in each file.
2. `SM.B#` puts the leaves of one part of the strip together: facts for every leaf, inclusions of neighbouring tubes, gaps
   between others, and the check that the boxes cover the part. `SM.B#.Top` closes it.
3. `SLG` and `SLD` do the same for the branches of the second chart, `SLM.KR#.Top` closes them.

The chart files and kits (44 names `K35H7M6.S716C...`, `S716L...`, `PNF...`) stand in the library.

## Size

1.85 GB plain, .54 GB packed (zstd, long window, files of one kind side by side), measured on all files.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. The files read no data file and start no program.
