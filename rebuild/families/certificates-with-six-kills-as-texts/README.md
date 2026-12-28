# Certificates with six kills in one test: as texts

6,102 Lean files of one family, `SX<number>.s<number>n<number>`, all names in `texts.list` (one a line, sorted). The proof of statement 33 of the 39 inputs uses them, by way of the families `SXE#`, `SXK#` and `M#ST` (a `#` stands for any number), below the module `D3ASM1.LastThmR23`.

## What a file says

Every file holds one certificate `cert`, a list of numbers, and one theorem `cert_ok : checkNK2 cert = true`: the kernel computes the test `NKDSharp.V2.checkNK2` on these numbers and it answers yes. The files `SXE#` draw six exclusions from it (`Kill6`), over the set of masses that the certificate names: for a tube `T`, its two rotations, and the mirror images of these three.

## The texts

One pack of 143 MB (330 MB unpacked), with a table of the sums beside it (`TEXTS.tsv.zst`: module, SHA-256, pack). Every text has the SHA-256 that the published list of Lean sources gives for its module; no comment was changed. `MODULE` `A.B` lies at `A/B.lean`.

## Compiling

Lean 4.35.0. The only import is `NKDSharp.CheckV2`, a file of the library. A file reads no other file while it compiles. The options were not collected for this family: the usual one stands in `MAP.tsv` with a question mark.
