# Trees near a root of the limiting equation, and certificates with a very large box

These are texts, not a program: 13,444 Lean files, all generated or special files of the package `RGINF`. `texts.list` names them, `MAP.tsv` says what each kind of file states. The 37 general files of the package (`RGINF.EscTreeV4`, `RGINF.XssLeafV2`, `RGINF.HugeDeadV1`, `RGINF.IsoPieceV1` and others: the tests, and the proofs that a test with the answer yes gives the statement) stand in the library.

## Kinds of files

Near a root of the limiting equation, used in inputs 2 and 3:

* 10,020 files `EscE3C..` and `EscE3IC..`: leaves of two trees over two squares, a chart coordinate near the root and a scale, some eight nodes a file. The kernel computes the test `et4OK` on them.
* 350 files `EscE3G..`, `EscE3IG..`, `EscE3R`, `EscE3IR`: these leaves joined to parts and to the two whole trees, which `RGINF.EscWEscV1` reads.
* 13 files `EscWAC..`, `EscWAG`: the same for a smaller disc, read by `RGINF.EscWV1`.
* 1,154 files `Xss4..`: trees over the boxes of two unknowns in a small disc around the root, in two cases M and P; leaves (`MC`, `PC`), joined parts (`MG`, `PG`, `MM`, `PM`) and the two closing theorems (`KillM`, `KillP`), which `RGINF.TWbV1` reads.
* 199 files `Xss9..` and `Wb8KitV1`: the same over a larger disc, used in input 2 only.

Certificates with a very large box, used in input 3:

* 78 files `HK.S1..`, `HK.S1T..`: for some certificates of the families `TM2GK.ProdR0.b1hinf..`, that nothing of what is looked for lies in the set of the certificate.
* 1,630 files `I106.s<number>L<number>..`: 15 sides of such certificates, cut into 6,400 pieces. `H` holds the certificate, `C<number>` four pieces each, `Side` joins them.

## Stored heads

The first comment of a text (`/-! .. -/`) stands in the compiled file too. In 11,735 texts (all `Esc..` and `Xss..`) it names the folder in which the program lay; a neutral word takes its place, the number of lines stays. These texts have another SHA-256 than the list, and their compiled files another sum than ours; definitions, statements and proofs are the same. The other 1,709 heads name only a maker or a program and stay as they are.

## Compiling

Lean 4.35.0 with one thread and without parallel elaboration (`MAP.tsv`). For the 60 files `Xss4MG..` and `Xss4PG..` Lean prints that an argument of `simp` is not used, and stores this line with the place of the text; their compiled files have another sum elsewhere. A leaf file `EscE3C..` took some 25 seconds and 3.8 GB of memory, a piece file `I106...C..` two minutes and up to 11 GB.

## Size

Plain some 0.6 GB, packed some 0.07 GB for all. Measured on 12,301 of the files, sorted by name with a long window: `Esc..` .4 kB a file, `Xss..` 3 kB, `HK..` 58 kB, piece files some 37 kB.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
