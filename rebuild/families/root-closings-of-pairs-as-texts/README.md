# Closings of single roots, parts of the assembled files, as Lean texts

16,410 files of the proof were put together from compiled files, their parts (folder assembled-files). This folder covers 161,113 of the 5,089,217 parts, the names that begin with CLEBN1.HD.K.

The proof covers each pair (a cell of masses and one of three classes) with tiles, and each tile holds roots, which are boxes with decision trees. A tree leaves some sets of blocks open. A file here says for one root or for some roots
that each of these sets lies in the closed set `HDFIN.KW` of the class: no end of a curve of solutions with positive masses, of this class and with m0/20 <= m4 <= m0, has its block there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat.
44,929 files say this for their roots (theorem `cl0`, and further ones where there are several roots); 116,184 files, with names that end in p0, p1, and so on, hold single sides of such
a root (theorems `h0`, `h1`, ..) or, in 37,940 of them, the kernel's tests of pieces of a side (theorems `q0`, `q1`, ..: `ptBT`), and the first ones use them. Every one of the 161,113 files is used by another part.

None of these names is in the list of the 152,435,735 files of the proof, because the kernel read them inside of the assembled files. Whoever wants to make an assembled file again needs them.

* `texts.list`: the names, one a line.
* The texts are as they were compiled. They were written by programs from the decision trees and from tables of many runs; the texts hold everything that Lean needs, so neither the programs nor the tables are needed.
* The comment at the head of a text names the program that wrote it; it is stored in the compiled file and stays as it is.
* What a part imports, and the SHA-256 of its compiled file as Lean wrote it: folder assembled-files, `data/sums_and_imports_of_parts.tsv.zst`.
