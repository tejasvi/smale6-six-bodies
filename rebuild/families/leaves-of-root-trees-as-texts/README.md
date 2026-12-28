# Leaves of the trees over single roots, parts of the assembled files, as Lean texts

16,410 files of the proof were put together from compiled files, their parts (folder assembled-files). This folder covers 73,999 of the 5,089,217 parts; their names begin with C14HS.K. (77,227 other names that begin so are files of the proof itself: folder fold-rows-and-closings-as-texts.)

The proof covers each pair (a cell of masses and one of three classes) with tiles, and each tile holds roots, which are boxes with decision trees. A file here belongs to one root and speaks of some leaves of its tree (theorems `h0`, `h1`, ..):
the blocks of the leaf, `leafImgD2 .. (cf k) (cb k)`, lie in the closed set `HDFIN.KW` of the class: no end of a curve of solutions with positive masses, of this class and with m0/20 <= m4 <= m0, has its block there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. A theorem `cl0` says the same for every set of blocks that the tree of the root leaves open.
Files whose names end in p0, p1, q1, q2, and so on hold single pieces of such a proof, and other files use them. Every one of the 73,999 files is used by another part.

None of these names is in the list of the 152,435,735 files of the proof, because the kernel read them inside of the assembled files. Whoever wants to make an assembled file again needs them.

* `texts.list.zst`: the names, one a line.
* The texts are as they were compiled. They were written by several programs from the decision trees and from tables of many runs; the texts hold everything that Lean needs, so neither the programs nor the tables are needed.
* The comment at the head of a text names the program that wrote it; it is stored in the compiled file and stays as it is.
* What a part imports, and the SHA-256 of its compiled file as Lean wrote it: folder assembled-files, `data/sums_and_imports_of_parts.tsv.zst`.
