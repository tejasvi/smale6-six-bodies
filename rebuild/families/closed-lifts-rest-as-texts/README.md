# Closed lifts of stored certificates, the last small groups, as texts

These are texts, not a program: 13,478 Lean files in 18 small groups. `texts.list` names them, `MAP.tsv` says what each kind of file states. Each text has its SHA-256 in the list of the Lean sources. All of them stand below `CoreTopFinalV41`; the files `HVRKM..` use them.

## What the files say

Each stored certificate describes one solution of a chart of the equations over a small box of parameters. A file of this folder says for one lift of such a solution (or for a few), for every label and without a premise: every end of a curve of solutions whose point belongs to this lift, anywhere over the box of the certificate, has the property `GBR9.Red9At` or is one of three kinds of ends that other files treat (`RG.RestBoxKillAll`).

## Kinds of files

* 12,588 files `SMUAI..` to `SMUZ..` (12 groups): the box of the certificate is cut into parts, and each part has a finer certificate of its own. A part is closed by the sign of a mass, by a light mass or by the size of a ratio, some parts by trees of rays and ratios. One file holds three pieces, one behind the other: the check that the parts lie inside the stored tube, the parts, and their join to the whole cell. Each piece has its own stored head.
* 651 files `SMSZA..`, `SMSZB..`, `SMSZG..`, `SMSZH..`, `SMSZI..`: the same for long certificates. The certificate is taken apart into factored parts; some are closed by the sizes of the terms, the others by trees of boxes. These are the long texts of the folder, one to forty megabytes plain.
* 239 files `SMQC.G..`: one or a few lifts in a file, closed by the sizes of the terms and by the first end equation, on finer certificates of parts of the box.

Larger groups of the same kinds stand in other folders.

## Size

8.92 GB plain, 1.69 GB packed in eight packs, sorted by name (`zstd` with a long window, unpack with `--long=27`). A text of the first kind takes some 60 KB packed on the average, a long one 1 to 2 MB.

## Checked

Every one of the 13,478 texts was taken out of the saved sources, held against its SHA-256 in the list of the Lean sources, packed, read back out of the pack and held against it once more.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored heads name the program that wrote the file and its maker. They are left as they are, every text is the stored one byte for byte.
