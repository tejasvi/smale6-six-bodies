# Certified tubes, seven packages

These are texts, not a program. `MAP.tsv` names the kinds, `names/` holds one exact list for each kind, and `texts.list.zst` holds all names. Each text has its SHA-256 in the list of the Lean sources.

## What the files say

Most files come in pairs.

* **Certificate:** a small box of parameters and the certified tubes around some of its roots, as long hexadecimal numbers. The kernel computes the tube test on them and it answers yes.
* **Facts:** a short file beside it. It turns the answers into statements: each tube of the certificate file has all the facts of a passing tube.
* **Pair files** (package `QG1BPair`): certificates and facts as above, here for a system lifted to pairs of roots, with its records and the lemmas that lead from a zero of the lifted system to both members of the pair.
* **Families:** the tubes of one certificate file put together into claims for one far root.
* **Discs and hulls:** discs of one key quantity for the tubes of a certificate file, and one hull of all of them.
* **Shared files:** the kinds of tubes and some glue.

## Size

Packed, a file takes about 13 KB in the package `E23K1` and about 42 KB in `NPC5`, by the size of packs that hold almost nothing else. The other packages were not measured; from their compiled files the whole folder should stay near 3 GB.

## What Lean reads while it compiles such a file

The certificate and facts files that were looked at read nothing but the imported modules.

## How they were written

By a program out of stored records of the tubes. The numbers stand in the files themselves. The program is not part of this folder.
