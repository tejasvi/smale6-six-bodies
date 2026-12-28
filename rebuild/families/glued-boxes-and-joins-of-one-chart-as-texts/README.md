# glued-boxes-and-joins-of-one-chart-as-texts

20,238 modules of the package `S0LX8A`, all of them, as Lean texts. `texts.list` has the names, `MAP.tsv` the kinds with their numbers and one sentence for each.

They put finished cells together. A cell is a small box of masses with one certified zero over it (or two, near a curve of double zeros); the cells themselves stand in other packages (`PK2.S0P2CQ..`, `PK2.S0P2QP1..` and the like). Here cells become glued boxes, glued boxes are joined to their neighbours, and the joined boxes become one family over a region of masses. There are eight such families: one for a region with four zeros and slices along three curves of double zeros, and seven smaller ones (`CB1396`, `CB1399`, `CB1400`, `CB1403`, `CB1409`, `T62`, `RC1382`).

**Why texts.** All together they are 950 MB plain and 52 MB in one pack (sorted by name, long window), so the texts are shorter than the tables of the programs that wrote them. Nearly all were written by programs; 65 (`CQ`, `PF`, `PZH`, `T9O`, `QLast..`) were written by hand.

**Compiling.** Lean 4.35.0. The files that a program wrote were compiled with `--threads=1 -DElab.async=false`, the folder of the texts given as root (`-R`), so that the module has its full name. For the files written by hand the options were not all noted, therefore the question mark in the map. Lean reads no other file and starts no program while it compiles any of them. The largest text has 3.9 MB.

**Sums.** 20,232 texts have the SHA-256 of the list of sources. In six files one bracket of the stored head comment named the place of a table of numbers; it now says "a table of discs", with the same number of lines and nothing else changed. The theorems are the same, the stored comment and with it the sum of the compiled file are not. The six new texts:

| module | SHA-256 of the text |
|---|---|
| `S0LX8A.SD.EA` | `1d8663303fefdf1bf97794280cecc9de36ba45f2d06d3b15f4c581660e281002` |
| `S0LX8A.SD.EB` | `c4bad0a233a01cfef09019bcff9b9d576f0a7a5a6059b957f2f948285ba83a2f` |
| `S0LX8A.SD.J1X` | `7a9010cd6f434f8cc0215b356d420c2965299949f5c18c74d9532fdd3b2aa91a` |
| `S0LX8A.SD.J1Z` | `15916f70d2066c14f59211e94aed5679affa33b23cdd07e5ce673015ec5b9468` |
| `S0LX8A.SD.J2X` | `b0cf4041f583a486783ea17bc7e0d5f92d2d982ce3e0cd75eaee9ba5e1f6a0f3` |
| `S0LX8A.SD.J2Z` | `aa1237b469bc83080af818acd88eca530faec3abd5d910e879ee4f411f292848` |

**Stored heads.** The other heads `/-! .. -/` name at most the program or the maker of the text; they are part of the compiled file and stand as they were.
