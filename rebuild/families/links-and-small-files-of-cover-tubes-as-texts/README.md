# Links and small files of cover tubes: 3,782 files as texts

Two kinds of small Lean files of input 33.

## Links (1,868 files `Q<cell><part>N.X<module>T<k>`)

The same tube can stand in two lists of certificates. Its leaf (`LeafG`: the certificate is sound, and over the region of the cover the six kills hold for the tube) was proved once, for the first certificate. A link moves it to the second one:

* `eq_T<k>`: the two certificates agree in all thirteen fields, compared by the kernel;
* `lf_T<k>`: the leaf for the second certificate, by `BulkKillR.leafG_copy`.

`XC<n>T<k>` belongs to the certificate `T<k>` of the module `C<n>`, `XV<n>T<k>` to that of `V<n>`. The finished leaves stand in the folders with the leaves of tubes.

## Light strip cells (1,914 files `Q012IN.*`)

These cells belong to a strip of the slice, for the ratios (0; 1, 2) of the masses.

* `Q012IN.KB.<cell>`: one cell. At every zero of the cell one of three criteria holds, which the files above use: `TriHoldQ` (the energy stays below its bound in all three rotations by a third root of unity), `T1PL` (the test T1 holds at all positions that fit the zero) or `TriHK` (in every rotation the energy test or a second test holds). Some cells are cut into two halves, `.H0` and `.H1`, each with a certificate of its own; the file of the cell joins them.
* `Q012IN.KBB.<letter><number>`: the same for up to sixteen cells in one file.
* `Q012IN.FK.<family>`: a whole family of cells, put together from the files above.
* `InnerV1`, `HalfV1`, `FastV1`, `TreeEV1`, `TreeBSV1`, `TreeBNV1`: the lemmas that these files use.

These are texts, not a program. `texts.list` names all of them, each has its SHA-256 in the list of the Lean sources. The packs lie with the packs of texts under the name of this folder. In three of them (`InnerV1`, `TreeBSV1`, `TreeBNV1`) a clock time in the head comment was taken out.

Size: 0.24 GB, 0.08 GB packed (all files, measured).

Lean 4.35.0. Lean reads nothing but the imported files while it compiles them.
