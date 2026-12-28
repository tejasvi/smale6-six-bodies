# Strip pieces: long tables of integer records

A piece covers one strip of the parameters by records in integers. The records of a piece are one large file; blocks of them are tested in files of their own.

These are texts, not a program: 97,800 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `D3ASM1.Stage.MBV2`.

## Kinds of files

* 2,286 files `MSTRIP1Q\.[A-Za-z0-9]+RecV\d+`: the records of one strip piece, all numbers integers (some 30 MB a file).
* 65,796 files `MSTRIP1Q\.[A-Za-z0-9]+Ch\d+[A-Za-z]*V\d+`: a block of records of one piece passes the contraction and sign test, decided by the kernel.
* 27,432 files `MSTRIP1Q\.[A-Za-z0-9]+Sep\d+[A-Za-z]*V\d+`: a block of records of one piece is separated from the others, decided by the kernel.
* 2,286 files `MSTRIP1Q\.(?![A-Za-z0-9]+(?:RecV\d+|Ch\d+[A-Za-z]*V\d+|Sep\d+[A-Za-z]*V\d+)$).*`: the strip piece: the blocks joined to one statement about all its records.

## Size

The 2,286 files of records are some 30 mb each and 4 mb packed (three files of a sister package), so some 9 gb for all; the other files are small.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
