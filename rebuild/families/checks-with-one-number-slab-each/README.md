# Checks that read one slab of numbers each

712 Lean files (`S1_64_T02_G12_V42_C*` 529, `S1_64_T02_G12_V42_JuncV2_J*` 110, `S1_64_WaypointSupp_V44_C*` 62, `S1_64_WaypointSupp_V44_JuncV3_J*` 11). Each of them reads one table of numbers, its slab, while Lean compiles it: 712 slabs, 35,254,592 bytes. This folder holds the texts and the slabs; `make.sh` lays them out.

## What the files say

A slab is one large whole number that holds many small certificates side by side. The kernel computes the test of each certificate, and it is true:

* `.._C*`: theorem `chunk_ok`, the test `checkPoly9V4` holds for every certificate of the slab;
* `.._JuncV2_J*` and `.._JuncV3_J*`: theorems `blk_ok_*`, the test `checkPoly9NestedJuncV2` (`V3`) holds for every pair of neighbouring certificates that the slab names (the certificates themselves stand in the files `.._C*`).

What the tests mean for the polynomials is proved in the library (`GrAPoly9D6V4_2`, `GrAPoly9NestedJuncV2`, `GrAPoly9NestedJuncV3`). The last file above them is `D3ASM1.LastThmR23`.

## How it is used

`make.sh MODULE OUT` writes the text to `OUT/MODULE.lean` and its slab to `OUT/data/..` (for the files `.._JuncV2_J*` beside the text, `OUT/junc_slab_*.bin`). START LEAN INSIDE `OUT`: the texts name their slab by a path from there, for example

    natfile% "./././././././././././data/S1_64_T02_G12_V42/slab_0456.bin"

It needs `bash`, `awk`, `tar`, `zstd` and `perl`, and less than a second. `make_many.sh NAMES OUT [LANES]` does it for many files.

## Folder

* `data/texts.tar.zst`: the 712 texts.
* `data/slabs.tar.zst`: the 712 slabs, kept as hexadecimal text; `make.sh` turns them back into bytes.
* `data/tables_of_each_file.tsv`: file, slab, bytes, SHA-256 of the slab.
* `data/new_sums.tsv`: file, SHA-256 of the text that was compiled for the proof, SHA-256 of the text as it stands here.
* `names/S1_64_with_slabs.txt`: the 712 names.

The packs were made with `zstd --long=27`.

## Neutral head, neutral paths

No head or comment is changed. The 110 files `.._JuncV2_J*` are the texts that were compiled for the proof, byte for byte. In the other 602 the path of the slab is another one: it is relative now and has the same length (`./` as often as needed), so that every line and column stays. That is why the sums differ (`data/new_sums.tsv`).

Every slab was held against the compiled file of the proof: the number that Lean read there is the number of this slab, 712 of 712.

## What Lean reads while it compiles such a file

The slab named above and the imported modules, which stand in the library or in the folders of texts.
