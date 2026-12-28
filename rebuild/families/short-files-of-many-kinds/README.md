# Short files of many kinds

8,014,369 Lean files in 42,142 kinds: tiles, certificates, joins and lists of cells of small families, each kind with its own small writer. They are given as texts: a program for each kind would be longer than the texts, because files whose names stand side by side differ in a few numbers only and fold together to a few kilobytes and less.

* `MAP.tsv`: one line, all names (`names/all.names.zst`, one module name a line, sorted).
* `KINDS.tsv`: one line a kind (first part of the module name, every run of digits written `#`): number of files, the statements among the 39 inputs whose proof needs them, a theorem above them, what such a file says, and one file of the kind as an example. The sentence was written from that example or from the closing files of the kind; other files of the same kind can be steps to it: numbers, tests, parts of a proof. The sentences were found from files drawn by lot and from the form of the names, not by reading every file, so a single file can say something else. Where the files of a kind are of several sorts, the line gives how many of the files drawn by lot (2 to 20) are of which sort. `?` stands for small kinds without a description, 2,998 kinds with 8,486 files.
* `texts.list.zst`: the names again, for the program that takes the texts out of the packs.

Every text has the SHA-256 that the published list of Lean sources gives for its module, unless the table of sums beside the packs names a text whose stored head comment was made neutral; then the code is the same and only that comment differs.

A file is compiled when the files it imports are there; the import list of every file stands in the published list of modules. `MODULE` `A.B.C` lies at `A/B/C.lean`.

## Kinds of which only a part stands here

309 kinds have given a part of their files to other folders. The sentence in `KINDS.tsv` speaks of the whole kind. In sixteen of them, 94,926 files, the files that stay here say something else (8 to 30 files of each were drawn by lot and read):

| kind | files here | what they say |
|---|---|---|
| `C1PK` | 46,223 | what the census reads off one tube: rectangles that hold its values over the box (`rect`, `rectCI`), that its place lies in the hull of one slot (`CluEvW`), or that one side of it is closed (`RLF1.LeafCloseDXrG`) |
| `H#TriSeam`, `C#NrTriE#` | 14,906, 5,007 | for three solutions that come close to each other: one exact point of the masses that two neighbouring tubes share (`ptL`), and the kernel's tests there of certificates for the three together (`checkTriKrawG`, `checkTriEncl`) and for one of them (`checkAnchorT`, `checkTight3`) |
| `S#L#WE` | 5,047 | two neighbouring leaves hold the same solution, in both directions (`CPair`), by a check in whole numbers at common points (`ptRaw`); a few files hold leaves with their exclusion (`T1P`) |
| `MF#C#` | 4,645 | the kernel's tests of pieces of one side of a tube (`lQ`, `lZ`, `lI`, `lJ`; `l` and `r` in the names of the theorems stand for the halves of the cuts); about one file in ten puts them together to the statement of the kind (`leaf`) |
| `MWC#` | 4,329 | what joins the cells of these sheets: lists of cells (`Piece`), that two cells hold the same solution (theorems `q_<n>_<m>`), and that near their zeros the sheets have no others (`OpnF`, `OpnA`) |
| `C#ARH#` | 3,785 | length and ranges of a list of pieces (`hlen`, `hpos`, `hHS`); in part of the files what one piece gives: an analytic curve of zeros, its facts and its exclusion (`AnParS`, `FactsS`, `KillPO`) |
| `GbP#DCApexW`, `GbP#DCApex` | 2,873, 1,725 | the boxes and the trees that these tests read, as data; no theorem |
| `TKC` | 2,866 | a group of such boxes: the box of the group is closed, from the tests in other files (`BoxClosed_TQTPNa`, `BoxClosed_TKNa`) |
| `E#ESC` | 1,139 | the passage between two neighbouring boxes: a zero of the one lies in a stored box of the other (`hzwB`, `hzwF`), or a stored box holds a zero (`hasZero`) |
| `C9E93` | 1,105 | the kernel's tests for this passage: in which tiles of the one cell the zeros of the other lie (`homeX`), one point in its box (`Good`); a few files state the passage itself (`XferP`) |
| `GBIN#NC` | 573 | what the tests of up to 400 such pieces give, one certificate a piece (`PB`) |
| `C#OEsc` | 410 | over one box of two masses the set of the solutions that run off, with the four facts of a tube (`Four`, `tm2h_EscSetFacts`); or a point of the box and a solution there that lies in such a set |
| `F1K1` | 191 | the integers that this stage reads, checks of the first stage, and in about one file in five the test itself |
| `HPS#T` | 102 | trees of cells that pass their checks with the hold test at every leaf (`OkT`, `HoldTr`), and the sheets put together from them (`Piece`) |

## 2,290 texts read data files while Lean compiles them

* 1,757 texts `AkD1..` take one long whole number out of a file (`natfile% "data/..bin"`).
* 533 texts `W1XHN7F..`, `W1XR2B..`, `K35EWB..` give a command of the proof (`#hn7_emit5`, `#v2k_xm_emit`, `#v2k_jp1000_emit` and others) a list of hints: which known statement fits which entry.

The pack and the two tables also hold the files of 602 texts `S1_64_..` (602 rows `data/S1_64_..` of `data_files.tsv`, 602 rows of `changed_texts.tsv`), which take one long whole number out of a file too. These texts do not stand in this folder any more: all 712 texts of that family stand in the folder `checks-with-one-number-slab-each`, which lays the number file beside each text; `rebuild.py` makes them there, and the sums for comparing are those of that folder. Their rows here can be passed over.

The kernel checks what comes out of the files like everything else; a wrong number or hint could only make a test fail.

The files lie in a pack of their own, `short-files-of-many-kinds.data-files.tar.zst` (its size, sum and address stand in `packs.tsv`, those of every file in it in `data_files.tsv`). The path in the text is a relative one, seen from the folder in which Lean is started. `rebuild.py` unpacks the pack there; by hand: `zstd -dc --long=27 short-files-of-many-kinds.data-files.tar.zst | tar -xf -` in the folder that holds the first folders of the module names. Some commands also write a report while they run; its place `data/logs/..` is in the pack as an empty file, so that the folder is there. In twelve lists of hints a fifth column with remarks, which no command reads, is replaced by a dash.

In the texts as they were compiled the path was another one. The path is changed, and nothing else in the code; `changed_texts.tsv` gives for each of these modules the SHA-256 of the text in the published list, that of the text in the pack, and what is changed. The path does not enter the definitions and proofs of the compiled file.

Tried with the finished packs: 61 texts drawn by lot (20 `AkD1`, 20 `S1_64`, 21 with lists of hints) were compiled with nothing but their files of this pack beside them. Every one gave the imports, the statements and the proofs of the file of the proof; where the path had become shorter, only stored columns of words differ.
