# Small parts near the poles and in the neck

41 small packages, 48,603 files. They are texts, not a program: 47,150 Lean files named in `texts.list`, each with its SHA-256 in the list of the Lean sources, and 1,453 files that stand in the library already.

`MAP.tsv` has one line for each package. Where a package holds both kinds, `names/` lists them one by one.

* `FarPole...`: parts of the covering of input 33 where one mass is large and two are nearly equal: checks of the leaves of tubes of solutions, tubes of one branch glued to one family, the joints between two records, and the files that put boxes together to slabs. They stand below the theorem `D3ASM1.LastThmR23`.
* `NPG...`: parts of the covering of inputs 24 to 27 over the region that the library calls `RcRegionSplit.NPG`; "neck" on these pages means this region. The equations have 120 solutions over a box there: 104 in one leaf, 12 in its partner leaf in a second chart and 4 in a third chart, or 116 and 4. These files join them to one piece, show that the tube of a near record lies in the disc by which a cell names its solution, and list the near records of a cell. PM, MP and MM name the two signs of a class: (1, -1), (-1, 1), (-1, -1). They stand below `RCCOV1L.NPGPM.TopV14`, `RCCOV1L.NPGMP.TopV14` and `SPSMGF.StageMGV3`; a few below the theorems of input 6.

Together about .4 GB packed (estimated from the compiled files). The files hold no data from outside and start nothing while Lean compiles them.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 48,603 files 24,859 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.

## Lines of the map of which only a part stands here

The sentence of a line in `MAP.tsv` speaks of the whole kind. Of this line other folders give a part of the files now, and what stays here, 1,800 files, says something else, in whole or in part (25 to 45 files of each were drawn by lot and their statements read):

| package | files here | what they say |
|---|---|---|
| `FarPoleW1C1` | 1,800 | what stands above the leaves: the parts of a tube over one box of masses (`Pc`, `Of`), with the inclusions between the sets (`sub..`) and what holds at one mass (`at..`); joints between two tubes (`JSx`) |
