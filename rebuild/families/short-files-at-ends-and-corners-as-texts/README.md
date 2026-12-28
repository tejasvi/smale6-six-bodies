# Short files at the end of a curve and beside a corner

2,860 Lean files in 2 kinds. 2,643 of them, the modules RCN1P, put the trees of the folder trees-beside-the-end-of-a-curve together: for each end of the curve and each choice of signs they show that no solution lies there (input 3). The other 217, the modules T141ZW, are the parts of one tube beside a corner; in 206 of them the kernel checks a packed form, ten hold numbers only (`X1Data..`, `X1LitV1`), and `X1StepV1` puts 16 of the checks together.

* `MAP.tsv`: one line, all names (`names/all.names.zst`, one module name a line, sorted).
* `KINDS.tsv`: one line a kind (first part of the module name, every run of digits written `#`): number of files, the statements among the 39 inputs whose proof needs them, a theorem above them, and what such a file says.
* `texts.list.zst`: the names again, for the program that takes the texts out of the packs.

## Texts that are not the same to the byte

`TEXTS.tsv.zst` beside the packs gives for every module the SHA-256 of the text as it stands in the pack. For 471 of the 2,860 it is the sum of the published list of Lean sources. The others differ from the published text in one place each:

* In 2,380 texts, all of them `RCN1P`, one line of the head comment is shorter: the place and the name of the program that had written the file were taken out. The code is the same. Lean keeps this comment inside the compiled file, so the compiled file holds the shorter line too.
* In nine texts, `T141ZW.X1DataEV1` and `T141ZW.X1DataS0V1` to `T141ZW.X1DataS7V1`, the path of files of numbers is another one, in 62 lines; nothing else is changed. `changed_texts.tsv` beside the packs gives both sums.

## Nine texts read files of numbers

The nine texts just named read 62 files of numbers while Lean compiles them. These files stand in `data-files.tar.zst` beside the packs (162 MB, unpacked 176 MB); `data_files.tsv` names each with its size and its SHA-256. The archive is unpacked in the folder in which Lean is started: the texts look for the files under `data/t141/ktb/x1/`. The path does not enter the compiled file: all nine were compiled once more with this path, and every compiled file was the same as ours, byte for byte.

## Compiling

A file is compiled when the files it imports are there; the import list of every file stands in the published list of modules. `MODULE` `A.B.C` lies at `A/B/C.lean`.
