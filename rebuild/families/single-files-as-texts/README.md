# Single files of families that a program writes

87,139 modules, as Lean texts. They belong to families whose other files come out of the program folders of this release. For these files the program gives another text than the published one, or none, or its record was changed after it had written them; the last column says which, and the page of the program folder says more. `texts.list.zst` has the names, `MAP.tsv` one line for each line of a program folder from which they come.

| program folder | files here | why they stand here |
|---|---|---|
| `boxes-without-a-root` | 12,761 | the program cut the box in another way, or put another word into a comment, or gave no text in time or only near its time limit |
| `cells-of-the-mass-ratios` | 879 | two cells that do not come out the same in every run |
| `pair-lift-kills` | 24 | two jobs whose files come out otherwise |
| `sheets-over-two-parameters` | 2 | the program writes an older copy, which Lean does not accept |
| `tiles-by-following-the-roots` | 279 | files of seven pieces: one closing file was cut into parts afterwards (8), the others come out otherwise |
| `tiles-interior` | 73,193 | the program wrote them once, but the record of most of them was changed afterwards |
| `tubes-round-one-zero` | 1 | comes out otherwise under Python 3.13, as published under Python 3.14 |

All texts have the SHA-256 of the list of sources, but for comments that were made neutral (`compare.*.tsv.zst` gives the sum of every text as it goes out). Lean reads no other file and starts no program. The options stand in `MAP.tsv`.
