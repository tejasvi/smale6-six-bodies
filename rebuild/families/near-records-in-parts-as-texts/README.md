# near-records-in-parts-as-texts

48,341 modules of eight packages, as Lean texts: `texts.list` has the names, `MAP.tsv` the kinds with their numbers and one sentence for each. They belong to inputs 24 to 27, to the boxes near a root of the limiting equation where no single record held all 120 classes of solutions, so that the box was put together from several records.

| package | files here | what its records hold |
|---|---|---|
| `NF2D` | 2455 | whole boxes in which some classes were left to other records |
| `NF2E` | 704 | the same, with another set of classes left out |
| `NF2G` | 11913 | families of classes on a smaller box, with a wider disc for the last unknowns |
| `NF2H` | 553 | the same, with a third set of classes left out |
| `NF2S` | 8814 | families of classes on a smaller box, the ninth and tenth output scaled |
| `NF2T` | 2575 | whole boxes with all 120 classes in one record, the ninth and tenth output of one kind scaled |
| `NF2X` | 11427 | families of classes on a smaller box |
| `NFV` | 9900 | pairs of classes that come close to each other |

**How a record is made up.** One record is one large file `..RecV1` with the certificates as numbers, and some short ones: `..Ch<k>V1` the tests of the certificates that the kernel computes, `..Sep<k>V1` the separation of the tubes, and `..V1`, which puts them together and states a theorem `piece`. In the 103 files of `NF2T` this is a piece of the covering as it stands. In the 10,751 of the six other packages `NF2..` it has the premise `hK`, that the record has 120 tubes; their records have fewer, so there `piece` says nothing by itself, and the files that join several records make the piece. For the packages with whole boxes there are two more, `..KTV1` and `..UJV1`. The large files `..RecV1` are not in this folder: the program in the folder `class-records-from-box-and-root` writes them.

**Size.** 111 MB plain, 5.0 MB in one pack. The largest text has 172 KB.

**Compiling.** Lean 4.35.0 with `--threads=1 -DElab.async=false`, the folder of the texts given as `--root`. Lean reads no other file and starts no program while it compiles any of them.

**Sums.** 41,496 texts have the SHA-256 of the list of sources. The other 6,845, all of the kind `..R1V1` or `..R2V1`, have a neutral head: the published head has the name of the record file with the name of one of our folders in front, and these words are left out here (nothing else was changed, the number of lines is the same). `data/new_sums.tsv` has for each of them the SHA-256 of the published text and the SHA-256 of the text as it stands in the pack. Lean stores the head in the compiled file, so the compiled file differs there too; names, statements and proofs are the same.

**Heads.** The heads `/-! .. -/` name the program that wrote a text and the record file it was written from. They are part of the compiled file and stand as they were, but for the 6,845 neutral ones.
