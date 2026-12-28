# Solutions followed over the region of large masses, as texts

84,374 Lean files of the packages `FarCov` and `EBC3RF`, all below the theorem `D3ASM1.LastThmR23` (input 33). `texts.list` holds their names, one a line, sorted; `MAP.tsv` says what each kind of file states. The other 42,348 files of the two packages, the large certificate files `C0000`, `C0001`, .., are written by the program in the folder `certificates-from-box-and-centre`.

## What these files do together

The masses are m0 = 1 <= m1 <= m2 <= m3. Over a region of masses one solution of the ten equations for central configurations is followed. The region is a box in a chart in which the masses are products of powers of three variables x1, x2, x3. The box is cut into halves until every part carries a certificate: a tube round the solution for which the kernel confirms by whole-number arithmetic that it holds exactly one solution for every mass in the part.

* `C<n>` and `B<n>`, `MB<n>`: the certificates (the small files `B`, `MB` are here).
* `K<n>`, `D<n>`, `Z<n>`, `E<n>`, `V<n>`, `MD<n>`, `S<n>`: for these tubes the exclusion `Kill6`: no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, has its chart point in the tube or in one of its copies turned by a third of a circle or mirrored.
* `Reg`, `Ch<n>`, `Fr<n>`: region, chart and frame of a tree. `P<n>`: subtrees. `T<n>`: the whole tree, with the statement `PieceG`: over every mass of the region exactly one zero of the ten equations lies in the tube, the tube is closed, its zeros are locally bounded, and the six exclusions hold.
* `W<n>`, `X<n>`, `Y<n>`: tubes made wider, points on walls, and the numbers that some exclusions read.
* `EBC3RF.<tree>...`: the same kinds of files for further regions of masses.
* `EBC3RF.PT..`, `PC..`: neighbouring cells of masses hold the same solutions on their common side. `EBC3RF.F08M` and similar: two solutions that meet along a curve of masses. `JFU`, `UJU`, `JRD`, `JDT`, `UPD`, `UPT`: trees of the same solution over neighbouring regions joined to one.

## Where the numbers come from

A floating-point program followed the solutions and cut the boxes until the tests held; other programs searched the bounds for the exclusions and wrote the texts. Nothing rests on these programs: the kernel evaluates every test on the numbers that stand in the texts. The trees were found by search, so a new search would give other cuts; for this reason the texts themselves are given.

## Size

3.3 GB plain, 0.7 GB packed (sorted by kind and name, long window).

## The texts

Every text is held against the published list of SHA-256 sums of the Lean texts for the shorter closing text. The heads of many files name the program and the maker that wrote them; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

What Lean reads while it compiles such a file: only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1. Options of the command line: `--threads=1 -DElab.async=false`.
