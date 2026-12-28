# Joins between two unions of cells

Two families of certified cells may cover the same masses. Each group of files `R0J.<row>` takes two such families ("unions") and proves that they hold the same solutions wherever they meet. The statement stands in `R0J.<row>.J`; 192 groups are here.

The way, as the files go:

1. all pairs of parts with a common mass are listed, every other pair is shown to have none;
2. the pairs fall into connected pieces; in each piece one mass is tested, by a small disc around a solution in each of the two parts;
3. from the tested pairs a walk with exact checks reaches every pair of the list;
4. pairs that hold different solutions at a common mass are named in the statement.

These are texts, not a program: 20,617 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. Small programs wrote them, 32 are named in the stored heads.

## Size

6.2 GB before packing, 0.60 GB packed: one pack `part_00.tar.zst`, sorted by name, zstd with a long window (`zstd -d --long=27`), read back and compared text by text. `TEXTS.tsv.zst` beside the pack names every module with the SHA-256 of its text.

## What Lean reads while it compiles such a file

Nothing but the imported modules. No file reads a data file or starts a program.

## Heads

The stored heads name the program that wrote the file and its maker by a short name. In two files, `R0J.HF.A` and `R0J.HF.B`, a few words that did not belong into the head were taken out; the number of lines is the same (neutral head, stored head changed). `data/new_sums.tsv` holds for both: module, SHA-256 of the published text, SHA-256 of the text as it was written (the one in the list of the Lean sources). All other texts have the sum of the list.

## Versions

Lean 4.35.0 with Mathlib at commit 56a005855ea1.
