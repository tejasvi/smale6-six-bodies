# Lifts of core certificates that are excluded: as texts

119,841 modules of input 3 (all names that begin with `E0RS.`) whose Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. None of them stands in the common library.

## What such a file says

A certificate describes one root over one box of parameters; a root has two lifts, A and B. Each theorem of these files names a
certificate and a lift and states that this lift is excluded over the whole box: `DeadB` in somewhat more than half of the files, `KillR` in most others, `RG.RestBoxKillAll` in a few (in a draw of 96 files 54, 40 and 2). The proof
is a computation in Lean's kernel (`decide +kernel`) on the numbers that stand in the file. A file holds one lift or up to some dozens.
The files are used by the covers of the core cells (`HVRKM`), and through them by `CoreTopFinalV41`.

## Why texts and not a program

They were written by about ten versions of a few small programs that print the results of a search (trees of boxes) as Lean text.
The programs are short; what they read are the search results of several hundred runs, and these are scattered or gone. The texts
hold every number that Lean checks, and they fold up very well.

## Size

Packed, a file takes 2 to 25 KB, most files less than 4 KB. Measured on the packs in which they lie now (the mixed ones hold other
files too, so their sizes are upper bounds; 10,533 of the names lie in small packs that were not measured):

| part | files | packed |
|---|---|---|
| first part, sorted by run | 37,873 | .13 GB |
| second part, printed again from the compiled files | 17,255 | .04 GB |
| third part | 13,653 | .06 GB |
| fourth part, mixed | 33,357 | at most .36 GB |
| fifth part, mixed | 7,170 | at most .28 GB |

All together take about 1 GB at most, well below 2 GB.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. Half a minute to five minutes a file, 3 to 7 GB of memory,
some up to 32 GB. A file reads nothing but the modules that it imports: the library and the modules with the numbers of the certificates.

## Stored heads

The head comment of a file (`/-! .. -/`) names the program that wrote it and the short name of its maker; it is part of the compiled
file and stays as it is.
