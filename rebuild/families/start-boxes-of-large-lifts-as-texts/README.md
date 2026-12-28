# Start boxes of large lifts, and lifts over the shared certificates: as texts

27,043 modules of input 3 whose Lean texts go out as they are, in place of a program. `texts.list` has all names, one a line, sorted;
`MAP.tsv` splits them by package. None of them stands in the common library (eight names of the same packages do and are left out here).

## What such a file says

A stored certificate describes one solution of a chart of the equations over a small box of parameters. The solution has two lifts, A and B.
Each theorem `kill` of these files has the closing statement `RG.RestBoxKillAll` for one lift over a box: every end of a curve of solutions
whose point lies over the box satisfies the relation `Red9At`, apart from three cases that are treated elsewhere. There are two kinds.

- `P1H2SRA`: the whole box of the certificate at once, with the certificate that all files share (`MixTMCensus..`). A file holds one lift or a few.
- all others: the box of a large lift was cut into start boxes. A file holds from one to about forty start boxes of one lift, each with a
  certificate of its own and its own theorem `kill`. Other files (`CS1..`) put the start boxes of a lift together again.

Where one start box was too long for one file it is cut into parts: `E<n>` has the statement, `E<n>q<m>` hold parts of its computation,
`E<n>d` (and `E<n>d<m>x`) the definitions that the parts share. The proofs are computations in Lean's kernel (`decide +kernel`).

## Why texts and not a program

They were written by a few short programs that print the results of a search (trees of boxes, and one fresh certificate for each box) as
Lean text. The results of the search are about as large as the texts, and the texts hold every number that Lean checks.

## Size

.85 GB packed in one pack, 12.2 GB plain (sorted by name, zstd level 16 with a long window): 31 KB a file on the average; `P1H2SRA` 8 KB,
`PHX..` 41 KB, `PHXD..` 43 KB.

## To compile them

Lean 4.35.0, Mathlib at commit 56a005855ea1. One file: `lean --threads=1 -DElab.async=false -o OUT.olean FILE.lean`, with the compiled files
that it imports on `LEAN_PATH`: the library, the certificates `MixTMCensus..` for `P1H2SRA`, and for cut boxes first `E<n>d<m>x`, then
`E<n>d`, then `E<n>q<m>`, then `E<n>`. From half a minute to about forty minutes a file, 3 to 17 GB of memory. While Lean compiles such a file it
reads only the files that it imports and starts no other program.

## Stored heads

The head comment (`/-! .. -/`) of 15,070 files (`PHX..`, `PHXD..` and the whole cut boxes with their shared definitions) named the program and the
folder in which it lay, in brackets; these brackets are left out, the number of lines stays ("stored head changed" in the map). The other heads name
only the program and the short name of its maker and stay as they are. Nothing else of the kind stands in the comments or in the code.
