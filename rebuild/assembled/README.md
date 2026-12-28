# The files that were put together from compiled files

16,410 of the 152,435,735 files of the list have no Lean text of their own. A program put them together out of compiled files, their parts: 5,089,217 in all, between 1 and 30,683 for one file. Each part has a Lean text
or a program that writes it, like any other file of the proof; the map says which.

Why this was done: Lean opens every file below a theorem when it reads the theorem. The five million parts serve one step of the proof only, and with them each reading of that step would have had to open five million
files more.

An assembled file holds every declaration of its parts, unchanged and under its own name, and nothing else. The parts themselves are not below the theorem any more. The kernel has read every assembled file once more, with the results of the calculations taken as stated; the calculations themselves were done when the parts were compiled.

## How one is made

1. Compile its parts. `data/parts.tsv.zst` names them; what lies below a part stands in `data/sums_and_imports_of_parts.tsv.zst`. Put the compiled parts and the files below them into one folder: Lean looks for a file only in the first folder of its
   path that holds the first part of the name, and says of a file in another folder that it does not exist.
2. `bash make.sh MODULE OUT LIB` writes it to `OUT/<its path>.olean`. `LIB` is the folder with the compiled parts. With the word `check` behind it the result is compared with its parts, declaration by declaration.
3. Its published sum is that of the form in which the files are kept: `store --sum` with its load address, see the folder `stored-form`.
4. If a part comes out with other bytes on your machine (Lean stores a warning together with the path of the text, for instance), the assembled file has another sum too. Then `content.sh` of the folder `content-sums`, asked for the assembled file,
   says whether it holds the same declarations as ours.

`planted/test.sh` shows in some seconds, with three small parts, that the program works on your machine, and what it refuses.

## The programs

* `program/assemble.lean` reads the parts in the order of the list and writes one compiled file. The order matters for the sum, not for the content. A theorem that several parts hold under the same name with the same
  statement is written once (Lean writes the equation lemmas of a definition into each file that needs them). Anything else that stands in two parts stops the program. The lists of the axioms used, which Lean stores
  beside the theorems, are kept, so that `#print axioms` reads them as before.
* `program/check.lean` compares such a file with its parts: every declaration with name, statement, value or proof, term by term; no declaration more, none less; every import of a part accounted for. It does not compare the name under which the file is stored, nor imports beyond those of the parts: the sum shows them.

Neither of them asks the kernel. Whether an assembled file is right is decided by the kernel when it reads that file.

## The tables

* `data/files.tsv.zst`: file, the name under which Lean stored it, its imports in their order, and the parts of other assembled files that its own parts import (part=file).
* `data/parts.tsv.zst`: file, its parts in their order.
* `data/sums_and_imports_of_parts.tsv.zst`: part, SHA-256 of the compiled part as Lean wrote it, its imports without Lean and Mathlib.

For 7,218 parts one line of the comment at the head of the text was changed for this package: 5,617 files `GP3F.KR2`, `KS2`, `KC2` and `QRP` (folder `pairs-over-whole-cells`), 1,600 files `GP3F.QR3`, `QS3`, `QS3W` and `QC2` (`joins-of-older-pairs-as-texts`), and U0BP.GS.C1001k1b3 (`parts-of-pairs-as-texts`). Lean keeps such a comment in the compiled file, so these parts come out with another sum than the one in this table. The assembled file holds no comments and is the same: tried with one small part under two heads, two sums for the part, one for the assembled file.

## Size, time and memory

The 16,410 files take 940 GB together. 188 of them are larger than 1 GB, three larger than 10 GB; the largest, X12HM.c380_2_b9bca4cd with 30,683 parts and 8,214,652 declarations, has 20 GB. Their compiled parts need more room than the files themselves.

Measured on a file with 107 parts (13,123 declarations, 54 MB as written, parts 164 MB): 2 seconds of processor time and 0.7 GB of memory, of which Lean alone takes 0.45 GB. The parts are mapped into memory, not copied; the new file is built in memory before it is written,
which took some two times its size. No large file was made again with this program.

## How it was checked

* The tables were made from the records that were written when the files were put together. Held against the account of the whole proof they name the same 16,410 files and the same 5,089,217 parts, each part in one file only,
  with the same sums (first 16 digits). Of the 8,767,371 imports from one part to another part of the same file none points to a part that stands later. The imports of all 16,410 files are those that follow from their parts.
* 45 files of all three kinds were put together again from their compiled parts by the program here: 40 X12HR with one part each, four X12HC with 6, 6, 7 and 21 parts, and one X12HM with 107 parts and 9,436 definitions. All 45 have
  the sum that was noted when they were first made, and in the kept form all 45 are the published files, byte for byte.
* The imports in the third table were read out of the compiled parts. For 75 parts they were missing there and were taken from their Lean texts. For one part, GKJ.c355_k1_1_g0_4d38c1bc.H0, eleven imports were added because its
  file has them and no other part asks for them. 15,923 parts of seven kinds were compared with the import lines of their Lean texts: the same.
* The texts of the parts were made as a reader makes them. In a bare Debian 13 without network, `rebuild.py` was asked for six of these files (X12HC.c200_2_b6fbe27c and five X12HR) and wrote every text below them, out of a draft of this package alone:
  15,591 parts of eleven assembled files and 12,930 other texts. All 15,591 are the texts that were compiled, byte for byte; of the others 12,655 are, and 275 have the changed comment that the list of the texts gives for them.
* Five of these files were also made from Lean texts alone, 344 texts and the 58 files below them: Lean compiled the texts, `make.sh` put the files together, and all five have the published sum. The five were chosen, not drawn by lot; four of them have a single part, one has 107.
* `planted/test.sh`: nine questions with known answers, among them five that must be refused or must give another result.
* Version 1 of `make.sh` took the line of another file for the 941 files in `names_corrected_in_v1.1.txt`; see "Corrections" in the README of the repository. The look-up of the corrected script was asked for all 16,410 names, and each gets its own line in both tables. With it all 941 files and 300 files drawn at random from the 16,410 were put together again from their compiled parts: `check.lean` says `SAME` for each, and each has the published sum.
