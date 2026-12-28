# Exact products that read their numbers from tables

117 Lean files (`C116gX.*`, `S1Col.*`, `SmP1.MI.JT09s.CkD0` and `CkD3`). 92 of them read tables of numbers while Lean compiles them: 4,306 tables, 655 MB. This folder holds the texts and the tables; `make.sh` lays them out.

## What the files say

* `C116gX`: products of large polynomials with whole coefficients in up to four variables. A polynomial is one list of numbers; the kernel computes the products (packed into large whole numbers, or value by value at many points). The last files (`X2mGlue`, `XPmGlue`) conclude that the assumptions of one case of the singular sectors contradict each other.
* `S1Col`: collinear configurations of one pattern whose two real coordinates solve two equations carry a negative mass (theorems `ColFalseP`).
* `SmP1.MI.JT09s.CkD0`, `CkD3`: 97 definitions, values of two long computations at checkpoints. That each of them is right is proved in other files (`SmP1.MI.JT09s.Ck0_*`, `Ck3_*`).

## How it is used

`make.sh MODULE OUT` writes the text to `OUT/<path of MODULE>.lean` and the tables it reads to `OUT/data/..` (for `S1Col`: beside the text). START LEAN INSIDE `OUT`: the texts name their tables by a path from there, for example

    bin_list I_f6 "./././data/C116gX/C116gX.X2m/Facts__I_f6.bin"

It needs `bash`, `awk`, `tar`, `zstd` and `perl`, and a second or two. `make_many.sh NAMES OUT [LANES]` does it for many files.

## Folder

* `data/texts.tar.zst`: the 117 texts.
* `data/C116gX.tar.zst`, `data/SmP1.tar.zst`, `data/S1Col.tar.zst`: the tables.
* `data/tables_of_each_file.tsv`: file, table, bytes, SHA-256 of the table.
* `data/new_sums.tsv`: file, SHA-256 of the text that was compiled for the proof, SHA-256 of the text as it stands here.

The packs were made with `zstd --long=27`. Two of the tables are kept as hexadecimal text (`data/kept_as_hexadecimal_text.txt`); `make.sh` turns them back.

## Neutral head, neutral paths

In 88 texts the path of the tables is another one: it is relative now and has the same length (`./` as often as needed), so that every line and column stays. Two texts (`C116gX.X2m.Facts` and `C116gX.XPm.Facts`) name a file also in a comment that the compiled file keeps (stored head changed). `C116gX.X2m.Facts` was compiled in both forms: the compiled files differ in the letters of this path (59 of 912,144 bytes) and in nothing else.

## What Lean reads while it compiles such a file

The tables named above and the imported modules, which stand in the library or in the folders of texts.
