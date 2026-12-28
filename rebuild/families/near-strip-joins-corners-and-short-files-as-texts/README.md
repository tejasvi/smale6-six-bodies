# near-strip-joins-corners-and-short-files-as-texts

20,364 modules of the package `N3BH1`, as Lean texts. The 3,374 number files of its twelve-class boxes (`E2..RecV1` and `PE..RecV1`) are not here: the program in the folder `class-records-from-box-and-root` writes them. `texts.list` has the names, `MAP.tsv` the kinds with their numbers and one sentence for each. 96 further modules of the package stand in the common library and are not listed here (the numbers of the corner tubes `CT..DataV1` and `CV..DataV1`, the boxes `E2.SmW..` and `E2.SpW..`, and the leaves `PL..`).

They belong to a thin strip of masses in inputs 24 to 27, beside a face, where the solutions near one far root are followed in charts. `LZ` and `W` hold the boxes of the first chart system, `E2` the boxes of the expansion of the second pair, each for one far root; `J` joins one box of each kind over a box of masses. `PE`, `PW` and `PJ` do the same in labels, and `CT`, `CV` close the corner tubes. The joins are used by `N3BOWN`, and all of it by `RCCOV1P.UK.FinalV1`.

**How a box is made up.** One box and one far root are one large file and some short ones: `..RecV1` holds the certificates as numbers (104 class records and one record of the u-tube, or the records of the expansion), `..Ch<k>V1` the tests of the certificates that the kernel computes, `..Sep<k>V1` the separation of the tubes, and `..V1` puts them together.

**Size.** 3.7 GB plain, 290 MB in one pack (sorted by name, zstd with a long window). Nearly all of it are the 116 files `LZ..RecV1`, the certificates of 104 classes in hexadecimal digits.

| what the file says | files | MB | largest, bytes |
|---|---|---|---|
| one far root over one box of the expansion of the second pair, in one of three charts: the test of the records that the kernel computes (Ch..), the separation of the tubes (Sep..), and the facts of the box put together (V1) | 12984 | 42.8 | 7731 |
| one far root over one box of the first chart system: 104 class records and one u-record as numbers (RecV1), their tests (Ch..), the separation (Sep..), the facts of the box (V1), and its family of tubes where the corner tubes are killed by their certificates (ZV1) | 2824 | 3361.1 | 29410947 |
| one box of the first chart system joined with one box of the expansion of the second pair: over the joint box the tubes of both hold all solutions near this far root | 3268 | 238.9 | 75068 |
| one far root over one box of the expansion of the second pair, in labels: the tests, the separation and the facts of the box, as in E2 | 512 | 1.7 | 7729 |
| one box in labels joined with one box of the expansion of the second pair (JLB, JUB: `pieceT`, under the premise `hK` that there are 120 tubes), and the same with the records of the W part, which fill them up to 120 (WLB, WUB: `piece`, without a premise) | 256 | 8.8 | 42364 |
| the W part of one box of the first chart system: its records (RecV1), their tests, one kernel check a record (ChV1), and the facts that the join uses (DataV1) | 348 | 89.6 | 858595 |
| the W part of one box in labels: its records, their tests, and the bound of the last key | 12 | 3.5 | 876818 |
| one corner tube of a box of the first chart system: the test of the parent and of the child tube (BV1, FV1), the symmetry of the parent (SV1), and the kill at every zero of the plain tube (ZV1) | 160 | 0.2 | 3384 |

**Compiling.** Lean 4.35.0 with `--threads=1 -DElab.async=false`, the folder of the texts given as `--root`. Lean reads no other file and starts no program while it compiles any of them. The largest text has 29.4 MB.

**Sums.** Every text has the SHA-256 of the list of sources; nothing was changed.

**Heads.** The heads `/-! .. -/` name the program that wrote a text and the record file it was written from. They are part of the compiled file and stand as they were. There are no other comments.

