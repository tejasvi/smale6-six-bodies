# A band near two small bodies: half planes and covers

These are texts, not a program: 4,386 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `D3ASM1.Stage.MBV2` and `D3ASM1.Stage.PGV1` and `D3ASM1.Stage.PBV1`.

## Kinds of files

* 3,496 files `PPBN1M\.BH[A-Za-z0-9_]*`: the half-plane lemma of one band or corner piece: its last unknown stays on one side of a line.
* 621 files `PPBN1M\.Cov[A-Za-z0-9_]*`: a block of checks of one covering by boxes, or the covering itself.
* 269 files `PPBN1M\.(?!BH|Cov).*`: pieces, owners and the glue between the files above.

## Size

Small texts, 1 to 270 kb before packing.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
