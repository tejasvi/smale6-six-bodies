# Curves of the far poles, and the routers of the neck

Seven packages, 156,272 files. They are texts, not a program: 155,858 Lean files named in `texts.list`, each with its SHA-256 in the list of the Lean sources, and 414 files that stand in the library already.

`MAP.tsv` has one line for each package. Where a package holds both kinds, `names/` lists them one by one.

* `FarPoleU1h2` belongs to the package `FarPoleP1`: where a box file of that package leaves records open, these files say in which of the named tubes along the known curves a zero in such a record lies.
* `FarPoleE1`, `FarPoleLaw1`, `FarPoleRing2`, `FarPoleW1` cover what the boxes of `FarPoleP1` leave out: small `eta`, the curve `K = (2 + p)/(1 + p)^2`, the ring around the pole, and curves of zeros in one class.
  All of these stand below the theorem `D3ASM1.LastThmR23` (input 33).
* `NPGPMO` and `NPGHVE` belong to inputs 24 to 27: `NPGHVE` holds leaves in a second chart, the partners of the leaves of the neck; `NPGPMO` says that every solution of a near group of one cell lies in one of the listed pieces ("neck" means the region `RcRegionSplit.NPG` of the library). They stand below `RCCOV1L.NPGPM.TopV14` and `RCCOV1L.NPGMP.TopV14`.

Together about 5.7 GB packed (estimated from the compiled files). The files hold no data from outside and start nothing while Lean compiles them.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 156,272 files 155,214 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
