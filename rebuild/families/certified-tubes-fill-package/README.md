# Certified tubes, the package K1FILL

These are texts, not a program. `MAP.tsv` names the kinds, `names/` holds one exact list for each kind, and `texts.list.zst` holds all names. Each text has its SHA-256 in the list of the Lean sources.

## What the files say

Most files come in pairs.

* **Certificate:** a small box of parameters and the certified tubes around some of its roots, as long hexadecimal numbers. The kernel computes the tube test on them and it answers yes.
* **Facts:** a short file beside it. It turns the answers into statements: each tube of the certificate file has all the facts of a passing tube.
* **Families** (names with `FHE`, `FGE`, `FHFAR`, `FGFAR`): the tubes of one certificate file put together into claims for one far root.
* **Discs and hulls** (names with `QR`): discs of one key quantity for the tubes of a certificate file, and one hull of all of them.
* **Shared files:** 28 files that others use.

## Size

Packed, a file takes about 49 KB, by the size of two packs that hold almost nothing else. The whole folder is some 4.3 GB by that measure.

## What Lean reads while it compiles such a file

The certificate and facts files that were looked at read nothing but the imported modules.

## How they were written

By a program out of stored records of the tubes. The numbers stand in the files themselves. The program is not part of this folder.
