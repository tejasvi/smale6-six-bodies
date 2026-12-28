# Stored warnings

A warning of one of Lean's linters is stored in the compiled file together with the path under which Lean was given the text. A file that a reader compiles then has the same definitions, statements and proofs as
ours, but hardly ever our SHA-256, and `rebuild.py` says `CONTENT` for it. All warnings seen here are remarks of linters: a variable or an argument that is not used, a tactic that does nothing, a name that stands
twice in the path of a declaration, the form of a name. They say nothing against a proof.

`WARNINGS_BY_MAP_LINE.tsv` names the lines of the maps with the way `program` in which this was seen: 275 lines in 125 folders, and 7.3 million files stand in these lines. In 173 of the lines every file looked
at has a stored warning, in the others only some.

How it was found: our own compiled files were read, up to three of every line, taken at even distances or out of an even draw. 3,574 of the 3,741 lines have an answer, and 99.7 percent of the files stand in them.
Where the last column says `every running text`, one file was read for every running text out of which the program of the folder makes its files, or every file of the kind; there the number of files is exact.

It is a lower bound: three files can miss a kind, and the lines with the ways `texts`, `library` and `assembled` were not looked at. Where a map was written anew since, the examples still say which files are
meant.
