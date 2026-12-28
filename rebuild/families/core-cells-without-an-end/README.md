# Core cells without an end

217 Lean files, `DGBWZ.DgbStwA0001` and similar, as texts (132 MB, 20 MB packed). `texts.list` names them; each has its SHA-256 in the list of the Lean sources. They are used in input 3, below `CoreTopFinalV41`, by the modules `HVRKM.CoreKill.CorePB..`.

A file takes up to four cells that carry a certified solution of the equations (the data of the cell stand in a module `MixTMCensus..`, which it imports). For each cell and each of the two choices of a sign it proves the theorem `RG.RestBoxKillAll` over the whole cell, and once more in the form that the files above use, on the part where the last coordinate is at least 1/19. The cell is cut into a tree of smaller boxes; each small box has its own data in the text, and Lean's kernel checks them (`by decide +kernel`), eight at a time.

They go out as texts because they are few and small. The texts hold everything that Lean needs; nothing else is read while they compile.

The first comment of each file names the makers of the parts it uses by short names without another meaning. They stay because Lean keeps this comment inside the compiled file.

**Two sums.** In the first line of that comment stood a bracket with the writer of the file and the name of a program of ours. It was taken out of all 217 texts when they were packed; the number of lines is the same and nothing else differs. `data/new_sums.tsv` has three fields: module, SHA-256 of the text as it was compiled for the proof (the sum in the list of the Lean sources), SHA-256 of the text as it goes out.
