# Short files around the records of far roots: as texts

This folder names 107,502 short Lean modules of the package `NF2M` that go out as texts, 88 MB packed. `texts.list` holds the names, one a line, sorted; `names/` holds the same names by kind, one list for each line of `MAP.tsv`. They stand below inputs 24 to 27 of the closing theorem.

## What is here and what is not

The package covers a part of the masses by 3,427 boxes; a box has one or two far roots, 4,674 in all. For each far root there is ONE large file, `..R<root>RecV1`, the record: the numbers of 108 classes of tubes and one more over the box, about 29 MB of text. These 4,674 records are NOT in this folder: they go out as a program that writes them from the name of the module, in a folder of its own, which says how many of them were written again and compared.

Around each record stand the short files that are listed here:

* `..R<root>Ch<k>V1`: the kernel runs the test of some single tubes of the record over the box, and it answers yes;
* `..R<root>Sep<k>V1`: the kernel runs some rows of the test that the tubes lie apart from each other;
* `..R<root>V1`: these tests together (`chunk_all`, `tubeU_ok`, `side_ok`, `sep_ok`, `sepS_ok`, `hks_ok`);
* `..R<root>KTV1`: a table of the keys of the same tubes in short whole numbers, with the test that it belongs to the record.

The file `..R<root>V1` also states `piece`, a piece of the chart over the box, under the premise `hK : 120 ≤ R.length`. A record of this package has only 108 tubes, so this theorem gives nothing by itself. The package `NF2O` does the last step: it takes a record from here and a partner of 12 tubes from `NF2N`, compares their key tables, and states the piece without a premise.

The name of a box holds its three centres and three half widths, `o` stands for the fraction bar: `B11o128x27o512x1o64x1o128x1o512x1o64` is the box around 11/128, 27/512, 1/64 with half widths 1/128, 1/512, 1/64.

## The pack

| pack | bytes | texts |
|---|---|---|
| `checks-of-far-root-records_00.tar.zst` | 88477282 | 107502 |


`packs.tsv` has its SHA-256, `table.tsv.zst` has module, SHA-256 of the text and pack. The pack is one tar: `zstd -dc --long=27 PACK | tar -xf -` ; inside: the path of the module with `.lean`, sorted by name.

## The texts

Every text was held against the list of SHA-256 sums of the Lean sources when it was taken, and again after the packing. The heads name the programs and makers that wrote the texts and the name of the record; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

What Lean reads while it compiles such a file: only its imports, so the records have to stand first. Lean 4.35.0, Mathlib at commit 56a005855ea1. The options in `MAP.tsv` are the ones all files of this package were compiled with.
