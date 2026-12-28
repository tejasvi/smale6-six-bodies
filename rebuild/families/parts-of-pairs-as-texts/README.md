# Parts of the assembled files, as Lean texts

16,410 files of the proof were put together from compiled files, their parts (folder assembled-files). This folder covers 61,974 of the 5,089,217 parts: the tiles of about 1,100 pairs, the files that join the tiles of a pair, and the files that
close what the tiles leave open. The other parts, mostly the roots of the tiles, stand in the folders of their families.

None of these names is in the list of the 152,435,735 files of the proof, because the kernel read them inside of the assembled files. Whoever wants to make an assembled file again needs them.

* `texts.list`: the names, one a line. `names/`: two lists that the map names.
* The texts are as they were compiled. They were written by programs from tables of many runs; the texts hold all numbers, so neither the programs nor the tables are needed.
* The comment at the head of a text names the program that wrote it; it is stored in the compiled file and stays as it is.
* In one text, U0BP.GS.C1001k1b3, a name was taken out of the head comment. Lean stores this comment, so the compiled file of this one part has another sum than the table says. Its declarations are the same, and an assembled file holds no comments:
  the file that holds this part, X12HC.c1001_1_7beccc85, is not changed by it.
* What a part imports, and the SHA-256 of its compiled file as Lean wrote it: folder assembled-files, `data/sums_and_imports_of_parts.tsv.zst`.
