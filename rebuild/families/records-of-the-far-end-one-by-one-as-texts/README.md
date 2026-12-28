# Records of the far end, one by one, as texts

These are texts, not a program: 39,366 Lean files of the package `TAILG#` (# stands for a number), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each package with the list of its names in `names/`. They stand below `G1NPA.TOP.UAV1` (inputs 24 to 27).

## What a file says

A name such as `TAILG1.PFE.R05.L000698Fp.N093.A2Mix` has the place of a box and, at its end, the kind of the file. There are 3,640 boxes `PFN` and 83 boxes `PFE`. A box is a range for three real parameters at the far end, beside one root of the limiting equation. 120 solutions are followed over it. 3,611 boxes have numbers of their own: in 3,603 of them one to four of these solutions have their records here (in most two or four), in four boxes six, in four none; the others come from other packages. Most boxes have eleven files:

* `LeafD`: the numbers of the tubes. `LeafC0`, `Leaf`: the kernel computes the test of every tube (`chunkBDd`) and it answers yes.
* `LeafF`, `Src`, `Rec0`, `Blk`: what follows from the test (`TubeFactsC`, `TubeFactsDC`, `RecF`): over the whole box exactly one solution lies in the tube, two of its unknowns are not 0, and a test excludes it.
* `InU`, `Cert`, `Hkd`: these records over the tube for the pair (u2, u3) of the box, keys that tell records apart (`certChkT`), and that the records of the other packages lie pairwise apart (`HTd`).
* `A2Mix` (3,569 files): all 120 records together make `piece`, a piece of the covering (`RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1)`), without a premise: no point of the chart has its parameters in the box and its pair (u2, u3) in the tube of this root.

114 files `TAILG<n>.PFX..` hold several of these steps in one file; 83 of them (`PackM..`) end in a `piece` too. `TAILG1.PMV1` is the lemma that makes a piece out of such records. The line of `MAP.tsv` names the records only.

## Size

All texts were taken out of their archives, compared with their SHA-256 and packed again, sorted by name (zstd with a window of 128 MB): 1.0 GB plain, 0.12 GB packed, 3 KB a file. `TEXTS.tsv.zst` beside the packs names for every module the SHA-256 of its text and its pack.

## Where the numbers come from

Where a file holds long integers, they were searched in floating point, rounded and written into the text by small programs. The proof uses only the integers that stand in the files and the tests that Lean computes on them; other numbers that pass the same tests would do as well. The programs are not in this folder.

## What Lean reads while it compiles such a file

The imported modules. Whether a kind reads a data file besides them was not looked at.

## Heads

The first comment of many files names the program that wrote it and its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
