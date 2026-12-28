# Boxes excluded by the sizes of a few numbers

This folder writes 1,582,773 Lean files: all modules whose names begin with `OLTH`, `OLTS` or `OLTF`. They are used in input 3 (`HREST.RestCellAllFinalV1`), by the modules `HVRKM.CoreKill.*` below `CoreTopFinalV41`.

## What the files say

The module `MixTMCensus<name>` holds certificates `MixTMCert<name>.c<k>`. A certificate says: over each point of a box in three positive real parameters there is a solution of six equations in six complex unknowns, inside a stated box around its centre (one radius for the real and one for the imaginary part of each unknown). It has two lifts, A and B, for the two signs of a square root. A file here proves for one or more lifts, in the words of the files, that there is **no end of the kind in question over the whole certificate box, for every label** (the predicate `RG.RestBoxKillAll` leaves out three special kinds of ends, `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `RG.EqCubesAt`; other files treat them). The theorem is always called `kill`:

    theorem kill : RG.RestBoxKillAll (.. MixTMCert<name>.c<k>_data false)        lift A; `true` for lift B

The proof cuts the box into halves until, on each part, one *leaf* decides: one of the masses `m5`, `m1` is not real and positive there, or the sizes of a few quantities contradict each other ("the rule by sizes"). A leaf is a record of whole numbers and fractions. Lean's kernel computes everything again from the certificate and compares it with the record; a wrong number would be refused.

| modules | number | content |
|---|---|---|
| `OLTH.<name>_c<k>A`, `..B` | 964,291 | one lift of a certificate for a very large box, on the certificate itself |
| `OLTS<n>.G<m>` | 596,973 | one to twelve lifts of ordinary certificates, 3.8 million lifts together; in 1,446 of these files as in the next line |
| `OLTF<n>.G<m>` | 21,509 | lifts whose own certificate is too coarse: the box is cut into pieces, and each piece carries a finer certificate of its own, which the kernel checks too |

The numbers `<n>` only keep the files apart; they have no meaning.

## How to call it

    bash make.sh OLTS191957913917.G0001 OUT     one file, a fifth of a second
    bash make.sh --all OUT                      all files, some 33 GB
    bash make.sh --sums                         module and SHA-256 of its text for all files, writes nothing; 36 seconds on 14 processors
    bash make.sh --names                        the names of all modules

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing outside this folder is read.

## Where the data come from

`data/huge.tsv.zst`, `data/whole.tsv.zst` and `data/pieces.tsv.zst` hold one line for each file: which lifts, the cuts, and the numbers of the leaves; in `pieces` the finer certificates too. `program/write_texts.py` explains each field at its beginning. A search in ordinary arithmetic found the cuts and the numbers once; it is not needed here, because the kernel checks every leaf again. The tables were read back out of the Lean files that were compiled for the proof.

## Same bytes

All texts were written with this program from these tables and compared with the published list of SHA-256 sums of the Lean texts: all 1,582,773 have the sum of the list. As a control one digit was changed in a line of each table, and the sum of the text changed.

The heads of the files name the programs that wrote them first (`closeSurf1b, szh_write_v1.py` and similar) and the makers of a rule (`coreFar1`, `e1Far2`). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

    lean --threads=1 -Dlinter.all=false -DElab.async=false -o OLTH/X.olean OLTH/X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. In a random draw the check of a file took on average about 6 seconds (`OLTH`), 12 seconds (`OLTS`) and two and a half minutes (`OLTF`) on one processor.
