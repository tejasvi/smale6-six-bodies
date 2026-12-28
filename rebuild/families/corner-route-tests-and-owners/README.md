# A corner of the parameters: route tests and owners

For 255 leaves near a corner: to which group of records a point of the leaf belongs.

These are texts, not a program: 7,956 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `P3BC.PAFinalV1`.

## Kinds of files

* 5,656 files `PPAO1\.WP\d+[A-Z]\d+S\d+[A-Za-z0-9]*`: the test that sends the points of one piece to their group of records.
* 2,026 files `PPAO1\.O\d+[A-Za-z0-9]*`: the owners of the groups of one leaf.
* 224 files `PPAO1\.R\d+V\d+`: one leaf: its groups with their tests put together.
* 50 files `PPAO1\.(?!WP\d+[A-Z]\d+S\d+[A-Za-z0-9]*$|O\d+[A-Za-z0-9]*$|R\d+V\d+$).*`: the cover of the corner and the glue between the files above.

## Size

Small texts, 1 to 270 kb before packing.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
