# Boxes without a root: the rest, as texts

43,955 files of the group `CSFRB.*`, `S0EYR.*` and `S0EAB.*` for which the folder `boxes-without-a-root` has no program. What the files say and how they fit together stands there; in short:

* `S0EYR.*` (42,098 files) and `S0EAB.*` (10 files) are parts: no point over the base box `B0` has its root in the disc `U0` (`Ex (PtR ..) B0 U0`).
* `CSFRB.<field>` (1,847 files) is the top file of a field: `ok : HasBox (LeadCoreSU 1) (PinBoxQ ..) (UDiscQ ..)`, some pieces serve the box with the root disc. It imports the parts of its field.
* `CSFRB.WideUPv1` and `CSFRB.WideLOWv1` are no fields: their 45 theorems pass on the theorems `ok` of 45 fields.

These are the fields that the ordinary writers could not close: both roots lie in one disc (names `..._q<n>` and the fields that join them), or the box had to be cut into hundreds of parts, or eight smaller boxes were joined.

`texts.list` names all files, `names/` the two kinds. The texts lie in packs, sorted by name; `TEXTS.tsv.zst` beside the packs gives for each module its SHA-256 sum and its pack. Members are `CSFRB/<field>.lean`, `S0EYR/<field>_p<n>.lean`.

Short names in the comments at the top of the files are names of writing programs and have no other meaning.

Compile the parts first, then the fields `..._q<n>`, then the fields that import those: `lean -DElab.async=false -j 1 --root=<root of the texts> -o X.olean X.lean`, Lean 4.35.0, Mathlib at commit 56a005855ea1. A file reads only what it imports and starts no other program. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
