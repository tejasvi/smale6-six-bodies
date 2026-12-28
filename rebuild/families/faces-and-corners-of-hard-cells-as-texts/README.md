# Faces and corners of hard cells

These are texts, not a program: 748 Lean files of seven small packages. `texts.list` names them, one module a line. `MAP.tsv` says what each kind of file states. All of them but the five files `PHCR` stand below `CoreTopFinalV41`, the closing file of input 3, through the files `HVRKM`.

Packed by name with a long window (zstd `--long=27`) all of them together take 12 MB; plain they are 6.3 GB, because the lists of whole numbers in the files `PHZF..K<nn>` are long and very regular.

## What a file says

A certificate (record `c<k>` of a module `MixTMCert<name>`) is a box in three real parameters with a certified solution of the equations over it. It has two lifts, A and B, for the two signs of a square root. The closing statement for a whole lift is

    theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCert<name>.c<k>_data false)        lift A; `true` for lift B

`RG.RestBoxKillAll B` says: every end of a curve of solutions whose limit point lies in the set `B` satisfies the condition `Red9At` that the last step wants, apart from ends of three kinds that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). In the map and below "closed" means this statement, for a whole lift or for the points that are named.

These few lifts touch the face s = 1 or a corner of it, and there the usual tests come to no end. The lifts were divided into places. Each place has a record of its own (ending `S<nnn>B`), a search tree that is cut into files (endings `S<nnn>K00`, `S<nnn>K01`, ..) and a closing piece (ending `S<nnn>`); a join puts the places together. Some lifts are closed in two halves, by the value of `RCF2.zetap`, called zeta here:

* `kill1` (endings `A` and `BJ`): closed for the points with zeta = 1.
* `halfS` (ending `AJ`): closed but for the points with s = 1 and zeta not 1.
* `kill` (ending `AW`, and `PHZE`): the whole lift, out of one of these and the other half, which stands in the files `P1SZF..` and `P1SZN..`. The halves `BJ` are joined with theirs (files `P1SZP..`) in `P1H1BHJ`.

A huge certificate was cut into parts first; its set of points is written `P1H1B.HG.CellH`. `PHZD` and most files `PHZP` close one such part, `PHZG` joins the parts to the whole lift.

## Where the numbers come from

A search in floating point with exact checks. The programs that wrote the texts read the records of that search. They lie with the search, so the texts stand here in their place. Nothing about the search enters the proof.

## Stored head

The first comments `/-! .. -/` of a file are stored in the compiled file. In 659 of the 748 files the first comment held one bracket with the name and the folder of the program that wrote the file. In the released text this bracket is left out, and nothing else is changed; the number of lines is the same. `sums-of-the-texts.tsv` gives the SHA-256 of every text as it goes out; for the other 89 files it is the one in the list of the Lean sources.

## Options

`-DElab.async=false`; whether more is needed is not known here. Lean reads nothing but the imported files while it compiles these. The files `PHZF..K<nn>` are large (up to 103 MB): their tests took 1.8 processor hours a file on average (measured on 307 of them), so they are by far the dearest files of this folder.
