# Corner charts: unions of leaves, closed tubes and pieces, as texts

These are texts, not a program: 124,454 Lean files out of five packages and the two short kinds of a sixth, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` has one line for each kind with the list of its names in `names/`. All of them stand below `D3ASM1.LastThmR23`, a closing file of input 33.

Input 33 is proved over boxes of masses. Near the corners of the mass space the solutions are followed in charts of their own; a leaf is a small box of three parameters with one solution over it, and leaves that meet are joined into one tube over the whole region. Away from the corners the same is done with certificates of single tubes.

## What a file says

* `LBHCL1.*LeafB`: 42,210 files. Second round of tests on the leaves of the file of the same name in LBHCL1.*Leaf: the kernel computes posTc (the real part of a polynomial is positive on the box) for the separation of the bodies, a ball and a root, in the first two charts for most leaves also for a second exclusion (killW), and it answers yes.
* `LBHCL1.*LeafD`: 39,650 files. Third round of tests on the leaves of the file of the same name in LBHCL1.*Leaf: the kernel computes posTc for the bounds that say that the leaf lies in the domain of the chart, and it answers yes.
* `LBHCA1.R`: 18,842 files. One step of the union of all leaves of one branch of a corner chart: the numbers of the leaves as integers (R), exact checks that two neighbouring leaves hold the same solution or stay apart (G), the links from a leaf to its file (C), the leaves as tiles with their lists (F, K, D), and the union as one tube (theorem union).
* `LBHCA1, all others`: 2,524 files. Joins between the unions of the corner charts, at common faces and over common masses, and the trees that show that they cover their region.
* `LBHCK6 (215 files; the other 8,801 are written by the folder kills-of-certified-tubes)`: 215 files. For every tube of one file of certificates (the file C.. of the same number in LBHCRB): no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, has its point in the tube or in one of its five images under the symmetries (theorem k6, BOXKIT1.Kill6), and the facts that the parts above read (theorem facts).
* `LBHCNT`: 12,088 files. One box of masses for one tube: the certificate of the tube (files D: the kernel computes checkNK2), a part of the box on which the tube is closed (files L, theorem out), and the files that put the parts together.
* `LBHK`: 5,306 files. A certificate in pieces: the kernel computes the row tests of the inclusion on the numbers of the file, one group of columns or one row a file, and it answers yes; files without a row put them together.
* `LBAJ`: 3,619 files. At one exact choice of masses: every point of a small disc around a solution lies in the set of tubes of a tree (theorems inside_..).

## Size

All texts were taken out of their archives, compared with their SHA-256 and packed again, sorted by name (zstd with a window of 128 MB): 16.3 GB plain, 2.17 GB packed.

| kind | files | KB packed a file |
|---|---|---|
| `LBHCL1.*LeafB` | 42,210 | 7.9 |
| `LBHCL1.*LeafD` | 39,650 | 6.6 |
| `LBHCA1.R` | 18,842 | 60 |
| `LBHCNT` | 12,088 | 6.6 |
| `LBHK` | 5,306 | 6.6 |
| `LBAJ` | 3,619 | 66 |
| `LBHCA1, all others` | 2,524 | 36 |
| `LBHCK6 (215 files; the other 8,801 are written by the folder kills-of-certified-tubes)` | 215 | 28 |

Neutral head: in 5 texts some words of a comment were taken out, no line more or less and nothing else. The table `TEXTS.tsv` beside the packs has the SHA-256 of the texts as they are packed.

## Where the numbers come from

They were searched in floating point, rounded to integers and written into the texts by some fifteen small programs of several makers. The proof uses only the integers that stand in the files and the tests that Lean computes on them; other numbers that pass the same tests would do as well. The programs are not in this folder.

## What Lean reads while it compiles such a file

Only the imported modules.

## Heads

The first comment of most files names the program that wrote it and its maker; these short names have no other meaning. Where that comment is stored in the compiled file it is left as it is.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 124,454 files 42,592 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
