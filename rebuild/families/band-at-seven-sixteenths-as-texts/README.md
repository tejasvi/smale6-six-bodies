# The band around t = 7/16: leaves, their joins and covers, as texts

22,319 modules whose Lean texts go out as they are, in place of programs. `texts.list` has all names in byte order.

- 5,160 modules `RCI2H1.C147.LBCLeaf..`: up to twelve leaves in a file. A leaf is a small box of the three parameters in the chart of the corner s = 0, t = 7/16, with a tube around a polynomial centre in which the equations have exactly one solution at every point of the box.
- 16,884 modules `RCIASM1..`: what makes one family over the whole band around t = 7/16 out of these leaves: boxes that meet hold the same solution, the boxes of a branch (`K0`, `K2`, `RF`, `RN`) cover its window, and the windows of all parts cover the band. The end is `RCIASM1.Band.FinalHpb_ab`: the family `T_ab` is one part over the whole band, and no core of rank 3 has its chart point or its mirror point in it.
- 275 modules `RCI2H1.EdgeQ9`, `P143`, `S186`, `PB`, `RAYK`, `G8`: clauses for single faces of cones, out of derived rows and unit certificates in whole numbers. None of the 39 inputs reads them; `GCover.SeamA.ConeTableV1` does.

`MAP.tsv` has 14 lines, one for each kind of file. 127 further modules of the two packages stand in the common library and are not listed here.

They were printed by some fifty small programs out of tables of boxes and tubes that searches had found; the texts are small, so they go out in place of the programs.

## Size

All 22,319 texts: 2.70 GB plain, 0.60 GB packed in one pack (sorted by name, zstd with a long window). The leaves take nine tenths of it.

## Compiling

Lean 4.35.0, options in field 5 of `MAP.tsv` (a question mark: not sure). The files read no data file and start no program. A file with leaves took 10 to 40 minutes and 4 to 7 GB of memory. Files that import all leaves of a branch need 20 GB and more, for example `RCIASM1.M716.K0.F8LY` (21 GB).

## Heads

Many texts have a stored head (`/-! .. -/`) that names the program and the table they were printed from; Lean stores it in the compiled file, so it stays. In 13 files (the two lines of `MAP.tsv` with `stored head changed`) a few words of the head are taken out, the number of lines is the same; their compiled files differ from ours in this comment and in nothing else. `data/new_sums.tsv` has these 13: module, SHA-256 of the published text, SHA-256 of the text as it was compiled.
