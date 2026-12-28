# Four families given as texts

366,884 Lean files in 4 kinds. They are given as texts: tiles, their covers and joins, in two families the certificates of single tubes.

* `MAP.tsv`: one line, all names (`names/all.names.zst`, one module name a line, sorted).
* `KINDS.tsv`: one line a kind (first part of the module name, every run of digits written `#`): number of files, the statements among the 39 inputs whose proof needs them, a theorem above them, and what such a file says.
* `texts.list.zst`: the names again, for the program that takes the texts out of the packs.

`KINDS.tsv` has one sentence for each family, and it does not fit every file. More exactly:

* `LBHCL#` (81,860 files): the test is `posTc` (the real part of a polynomial is positive on the box), not `ellOK`. The files `..LeafB..` and `..LeafD..` hold the second and third round of tests on the leaves of the file `..Leaf..` of the same name, and `ellOK` stands there (folder `leaves-of-the-corner-charts`). The page of `corner-charts-unions-and-kills-as-texts` says which polynomials.
* `T#Confine` (257,182 files): 251,174 files compute `posTc`; all of these but the 7,556 files `FamBO..` compute a Krawczyk test on the same leaves as well (`kcheckTE`). 3,508 files (`FamBPB` to `FamBPF`) hold the Krawczyk test alone, for tiny boxes round single points. The other 2,500 (`FamBK..`, `FamBM..`) say for each leaf that no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, lies in its region (`BoxKillF`), in `FamBM..` in images of that region.
* `T2H1` (27,826 files): `leafO3` is the test of the 23,162 files `BRF3LeafP..`; in the 336 files `BRFDLeafP..` it is `leafB`, the same tests with a Krawczyk test of order 2 instead of 3. 4,326 files `PMWC..` belong to 1,442 roots, three files each: records of tubes (`..RecV1`), the kernel's check of these records (`..ChV1`) and the facts on them that the parts above use (`..DataV1`). Two files `IdV1` hold identities between polynomials.
* `E1CF` (16 files): no glued pieces. Fourteen files `WinAT.T..` hold groups of rows of numbers with a test that the kernel computes, `WinAT.All` shows that two chains of these groups cover an interval, and `WinAProgB1` is a list of steps of a computation, with the statement that each value is the value of its expression.

Every text has the SHA-256 that the published list of Lean sources gives for its module, unless the table of sums beside the packs names a text whose stored head comment was made neutral; then the code is the same and only that comment differs.

A file is compiled when the files it imports are there; the import list of every file stands in the published list of modules. `MODULE` `A.B.C` lies at `A/B/C.lean`.
