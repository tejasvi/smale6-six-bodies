# Pairs of solutions over whole cells: the files that join their certificates, as Lean texts

16,410 files of the proof were put together from compiled files, their parts (folder `assembled-files`). This folder covers 1,708 of the parts: files that join the certificates of a close pair of solutions, or of a group of such pairs, over a whole cell of the masses. None of these names is in the list of the 152,435,735 files of the proof, because the kernel read them inside of the assembled files. Whoever wants to make an assembled file again needs them.

The certificates that they join (`GP3F.KG2`, `KG3`, `KG4`, `KR2`, `KS2`, `KC2`) are written by the program of the folder `pairs-that-come-close`; what such a certificate says is explained there. A joining file holds the boxes of the cell, the tree of halvings with a test that the boxes cover the cell, and the theorem over the cell: `pair` and `pairB` for one pair, `group` for a group.

| files | number | content |
|---|---|---|
| `GP3F.QR3` | 1,433 | one pair, direct form of the member data |
| `GP3F.QS3`, `GP3F.QS3W` | 60 | one pair, the same form with sharper norms; `QS3W` over a part of its cell |
| `GP3F.QC2` | 107 | one pair, member data as polynomials |
| `GP3F.QG2`, `GP3F.QG3` | 64 | groups of pairs on common boxes |
| `GP3F.QG4`, some `GP3F.QG5` | 34 | eight groups that take some certificates from an older group of the same pairs, three of them as `QG5`, one of these cut into the parts `A`, `F<k>`, `D`, `L<k>` |
| `GP3F.KG4.c377_k2_3_g0_f09c8c61` | 5 | one certificate each, placed by hand for the last boxes of a group |
| `GKQB` | 5 | one region pair each: every block of the pair over its region lies in the set `HDFIN.KW two`; the folder `closings-of-pairs-on-regions` says what that means |

* `texts.list`: the names, one a line. `names/mixed_groups.txt`: a list that the map names.
* The texts are as they were compiled, 1.1 GB plain, but for the comment at the head of the 1,600 files `QR3`, `QS3`, `QS3W` and `QC2` (*neutral head*): a bracket with names of our own was taken out of its one line, nothing else is changed. Lean keeps this comment inside the compiled file, so the compiled file of such a text has another sum than the one in `assembled-files`; its definitions and theorems are the same. The sum of every text as it stands here is in the table of its pack.
* They were written by programs from tables of many runs; the texts hold all numbers, so neither the programs nor the tables are needed.
* While Lean compiles such a file it reads only the files that it imports and starts no other program.
* What a part imports, and the SHA-256 of its compiled file: folder `assembled-files`, `data/sums_and_imports_of_parts.tsv.zst`.
