# Rows of the face curve: as texts

75,478 modules whose Lean texts go out as they are, in place of a program. `texts.list` has all names: 73,052 of `FCPW.Row..` and 2,426 of `FCPT..`.

What they are: rows, the short files between the tubes and the boxes. A row of `FCPW` says for a small box: every solution that is still possible there lies in one of the named tubes of the second or the third chart, and each of these tubes is excluded or killed (the kill is a hypothesis of the theorem, filled in by the files above). `FCPT` does the same with pairs of solutions of the first chart.

They were written by a program from tables of rows and of tubes that several searches left behind; the program stands beside the tubes, in the folder `face-curve-tubes-and-rows` (`program/as-used/rows_emit_v3.py`), the tables are not kept in one place. The texts are short, so they go out themselves.

Fifteen files of the packages around them are written by hand and belong to the library: FCPR.BodyV1, FCPR.LiftV1, FCPR.OneV1, FCPU.AG1V1, FCPU.AG2V1, FCPU.CG1V1, FCPU.LeafV1, FCPU.PartV1, FCPU.RowV1, FCPW.HitV1, FCPW.IncV1, FCPW.PairV1, FCPW.PolV1, FCPW.RecV1, FCPW.VoidV1.

## Size

Plain 43 KB a file of `FCPW` on average (measured on 20,641 files), at most 450 KB. The 2,426 files of `FCPT` take 14 MB in one pack. One row of `FCPW` pressed by itself took 4.8 KB; sorted by name in one long pack they take less.

## Compiling

A row reads its tubes and frames as imports, no data file. Options: see `MAP.tsv`.
