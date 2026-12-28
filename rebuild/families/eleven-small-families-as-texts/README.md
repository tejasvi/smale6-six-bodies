# Eleven small families as texts

These are texts, not a program: 158,759 Lean files of eleven packages (`texts.list`). Ten of them stand below statement 33 of the 39 (`D3ASM1.LastThmR23`), the package `C143T3H1` stands below a closing file beside the 39 statements (`CaseIpB2SliceFinalTop_v14`). Every text was held against the SHA-256 of the list of the Lean sources, all 158,759 were right. `MAP.tsv` says what a file states.

| package | files | what it is about |
|---|---|---|
| `C147LBH1` | 79,291 | leaves of coverings in charts with a small second mass: certificates in packed form, and their tests |
| `CYC4END1` | 46,642 | the ends of a cyclic family: tiles with one solution, which has the property `TriHoldQ` (`T..`, theorem `leaf_kill`), joined to one solution over the whole end |
| `S7AL` | 11,138 | overlapping leaves of two coverings carry the same solutions |
| `HA1PB1` | 7,740 | 175 parts of a region of one chart that hold no solution: inequalities that follow from the equations there (`FactsCom..`, `FK..`); in each of four cases of two signs a certificate that they cannot all hold, cut into chunks that the kernel tests (`C..`), and the contradiction (`FX..`, theorem `excl`); 12 files put the parts together |
| `T0SP` | 5,572 | a chart round a double solution |
| `C143T3H1` | 2,446 | trees of boxes for the charts of one region round a triple of masses |
| `C146T1H3` | 1,612 | cells with records of tubes, joined to pieces |
| `CN1P` | 1,529 | certificates of leaves for patterns of cube roots of unity, and what they give together |
| `TMHWL` | 1,443 | light certificates for the cells of a far wall |
| `PBTS` | 918 | a section covered by tubes round a pair of solutions |
| `C146T1H5` | 428 | exactly one solution at an exact triple of masses, where two pieces meet |

## Where the numbers come from

The certificates were found by programs that search a centre, an approximate inverse and radii for each box and round them to whole numbers; the kernel then only checks. The coverings were found by halving boxes until a test closes them. The texts hold everything that Lean needs; no file reads anything but its imports while it is compiled.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. Files that need special options set them themselves; with which options of the command line the files were compiled is not known to the author of this page: the question mark in `MAP.tsv`.

## What does not repeat to the byte

In 43,107 files a comment named an inner place, a date or a name; there a neutral word stands now, with the same number of lines, and no word of code was touched. Comments do not enter the statement or the proof. `data/new_sums.tsv` gives for each of these files the SHA-256 of the published text and of the text as it was compiled; the other 115,652 texts are the ones that were compiled, byte for byte.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 158,759 files 152,037 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
