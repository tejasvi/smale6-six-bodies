# Faces of pieces

For 1,889 leaves of one region: records, their tests, the pieces of the cover and who owns their points.

These are texts, not a program: 31,125 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `D3ASM1.Stage.PBV1`.

## Kinds of files

* 5,182 files `PPBX\.OW\..*`: who owns the points of the pieces of one leaf: the group of records that the covering theorem asks for, with its digits and its test.
* 6,520 files `PPBX\.OC\..*`: in one leaf the records that have to be apart are apart (pairs, widened boxes).
* 8,475 files `PPBX\.OF\..*`: the pieces of one leaf for the cover, with the certificates that exclude a solution on a face.
* 10,364 files `PPBX\.O\..*`: the records of one leaf as data, with their tests and what follows from these.
* 584 files `PPBX\.(?!OW\.|OC\.|OF\.|O\.).*`: the kinds of faces as lists of operations, and glue between the files above.

## Size

Small texts, 1 to 270 kb before packing.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
