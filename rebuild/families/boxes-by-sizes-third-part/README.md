# Boxes excluded by the sizes of a few numbers, third part

This folder writes 20,791 Lean files: 14,501 modules `SMSWD<n>.G<m>`, `SMSWB<n>.G<m>`, `SMSP1W<n>.G<m>` and 6,290 modules `SMSF<n>.G<m>`, `SMSP1F<n>.G<m>`. They are used in input 3, by the modules `HVRKM..` below `CoreTopFinalV41`. The program is the part of the program of the folder `boxes-by-sizes` that writes its modules `OLTS` and `OLTF`; the names of the modules begin otherwise, and the files that were made again (see below) are new here. 58 further files of these five kinds are not written here; they stand among the texts of the library.

## What the files say

The module `MixTMCensus<name>` holds certificates `MixTMCert<name>.c<k>`. A certificate says: over each point of a box in three positive real parameters there is a solution of six equations in six complex unknowns, inside a stated box around its centre. It has two lifts, A and B, for the two signs of a square root. A file here proves for one or more lifts that there is **no end of the kind in question over the whole certificate box, for every label** (the predicate `RG.RestBoxKillAll` leaves out three special kinds of ends; other files treat them). The theorem is always called `kill`:

    theorem kill : RG.RestBoxKillAll (.. MixTMCert<name>.c<k>_data false)        lift A; `true` for lift B

The proof cuts the box into halves until, on each part, one *leaf* decides: one of the masses `m5`, `m1` is not real and positive there, or the sizes of a few quantities contradict each other ("the rule by sizes"). A leaf is a record of whole numbers and fractions. Lean's kernel computes everything again from the certificate and compares it with the record; a wrong number would be refused.

| modules | files | content |
|---|---|---|
| `SMSWD..`, `SMSWB..`, `SMSP1W..` | 14,501 | 611,119 lifts, at most 66 in a file, each on the certificate itself; 2,307,280 leaves |
| `SMSF..`, `SMSP1F..` | 6,290 | 37,561 lifts whose own certificate is too coarse: the box is cut into pieces, 104,779 in all, and each piece carries a finer certificate of its own, which the kernel checks too; 1,666,085 leaves |

The numbers `<n>` and `<m>` only keep the files apart; they have no meaning.

**Files made again.** 983 names have a further ending (`r1`, `w1`, `w2r1`, ..). Such a file holds some of the lifts of a first file, the one without the ending; the 741 first files themselves are not part of the proof. For 205 of them the parts hold all lifts, for 536 only some. Inside, a part keeps the name of the first file; its stored head still counts the lifts of the first file, and there are empty lines where lifts were taken out. `data/again.tsv` holds what is needed for that.

## How to call it

    bash make.sh SMSF036.G0007 OUT          one file, a fifth of a second
    bash make.sh --list NAMES OUT           all modules named in the file NAMES (one a line)
    bash make.sh --all OUT                  all files, some 10 GB
    bash make.sh --sums                     module and SHA-256 of its text for all files, writes nothing
    bash make.sh --names                    the names of all modules

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing outside this folder is read. Several calls may write into the same OUT at the same time.

## Where the data come from

`data/whole.tsv.zst` and `data/pieces.tsv.zst` hold one line for each file: which lifts, the cuts, and the numbers of the leaves; in `pieces` the finer certificates too. `data/blocks.tsv` says where a block of lines begins. `program/write_texts.py` explains each field at its beginning. A search in ordinary arithmetic found the cuts and the numbers once; it is not needed here, because the kernel checks every leaf again. The tables were read back out of the Lean files that were compiled for the proof.

## Same bytes

All 20,791 texts were written with this program from these tables and compared with the published list of SHA-256 sums of the Lean texts: every one is the same. As a control one digit was changed in a line of each table, and the sum of that text alone changed.

The comment at the head of a file names, by short words, the programs and makers that wrote it first. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

While Lean compiles such a file it reads only the imported modules.
