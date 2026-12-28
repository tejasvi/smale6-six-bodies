# Far charts, loop calculation and pairs of roots: as texts

200,894 modules of input 3 whose Lean texts go out as they are, in place of a program. `texts.list` has all names; `names/` has
the same names by kind, one list for each line of `MAP.tsv`, whose last field says what such a file proves.

They were written by more than a dozen programs. Most of them read certificates that a search had found (sets of roots, trees of
boxes, records of cells); the search results of many of them are gone or lie scattered, and the texts hold every number that
Lean checks. 234 further modules of the same names stand in the common library and are not listed here.

## Size

Every one of the 19 kinds is below 2 GB packed. Measured on 131,532 of the files where they lie now (mixed with others, so
these are upper estimates for these kinds):

| kind | files measured | packed |
|---|---|---|
| `Y5PR` | 25,757 of 25,757 | .47 GB (12.5 GB plain) |
| `MINEEB` | 19,560 of 44,025 | .14 GB (13 GB plain) |
| `RCKitL2` | 13,214 of 22,030 | .10 GB |
| `JointRB1` | 25,507 of 29,748 | .04 GB |
| `JointRB2` | 5,241 of 18,664 | .21 GB |
| `HVRF` | 16,396 of 16,844 | .18 GB |
| `F2NK` | 14,991 of 15,519 | .94 GB |
| `H13TK` | 764 of 785 | .76 GB |
| `HCTW`, `HCMT`, `HCK.` | 5,330 of 7,162 | 1.2 GB |
| `CLEBN1`, `EBSL`, `HCL143`, `PCWW.X` | 4,772 of 9,690 | .07 GB |

The rest of these kinds, and `RCKitL1`, `HCL2`, `HCPZ10`, `F2HL`, were not measured; from the counts all 19 together come to
some 5 to 7 GB.

## Compiling

Lean 4.35.0. The options were not collected; `MAP.tsv` has the usual one with a question mark. While Lean compiles these files,
no data file or program is known to be read; this was not looked at kind by kind.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 200,894 files 199,354 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
