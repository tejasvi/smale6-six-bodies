# Records, trees and cells of several inputs: as texts

27,141 modules of nineteen small and middle families whose Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. `MAP.tsv` has one line for each kind; every name stands in exactly one of them. 76 further names of these families stand in the common library and are not counted here.

## What the files say

| names | number | used in | content |
|---|---|---|---|
| `MonoAsmBR<n>G<n>` | 5,903 | input 3 | groups of small records of certified roots, each one excluded for the wanted labels |
| `LK1E`, `LK1FAR` | 573 | input 3 | tight records of certified roots excluded over cells of the third parameter; `LK1FAR`: for every label but one and points of the sign class Mono |
| `MO4C` | 1,289 | input 3 | roots of one region sorted by signs, with trees of boxes and their covers |
| `NPA1` | 3,940 | inputs 24 to 27 | leaves of a cover in three parameters |
| `N3BChildBQ` | 71 | inputs 24 to 27 | smaller records inside one box of a cover (the like of them, `NPCG2ChildH`, are written by the program in `records-with-own-roots-over-parts`) |
| `NPCN0P`, `NPMPF1M<n>` | 5,178 | inputs 24 to 27 | pieces of covers with light records, tubes and pairs of roots |
| `NSB0` | 902 | inputs 24 to 27 | boxes of a cover with their tiles joined |
| `MBI` | 61 | inputs 24 to 27 | equations of a chart as programs of steps, and identities |
| `MFI1XK0H`, `MFI1XRFH`, `MFI1XRNH` | 795 | input 33 | which tiles of a cover touch each other |
| `NSO2VGZx..`, `NSO2VH5U0w..` | 4 | input 1 | the start of a family of strips |
| `LEP2_` | 7,064 | a theorem beside the inputs (`RealCurve.C25OrbM5Final`) | parts of covers of chart domains |
| `L77E2W1`, `L77E2W2`, `L77E2W3` | 1,361 | a theorem beside the inputs (`P6WD.HDW15V34`) | cells of a cover with their trees |

## Why texts and not a program

These are many different kinds with a few files up to some thousands each. Most were written by programs out of search results; the programs and the results were not collected family by family. The texts hold every number that Lean checks.

## Size

The compiled files of these families have 9 GB packed. The texts themselves were not measured; in other families of this kind, where they were, they took a half of that or less.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. A file reads nothing but the modules that it imports. Four files are large: `NSO2VGZx0DFBaseSound_v5` and its three neighbours have about half a gigabyte compiled.

## Stored heads

Where a head (`/-! .. -/`) stands in these texts it names the program that wrote the file, its maker and sometimes the day. The heads are kept, because the compiled files hold them.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 27,141 files 23,141 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
