# Boxes excluded by the sizes of a few numbers, second part

This folder writes 126,280 Lean files: modules `SMSH<letters><number>.<certificate>_c<k>A` or `..B` of 63 packages. They are used in input 3, below `CoreTopFinalV41`. The program is the part of the program of the folder `boxes-by-sizes` that writes its modules `OLTH`; only the names of the modules begin otherwise. `MAP.tsv` names 93,546 of the files; the other 32,734 stand with the same text in the folders `short-files-printed-from-forms-1` and `-2`, and the map of the release leaves them there.

## What the files say

The module `MixTMCensus<name>` holds certificates `MixTMCert<name>.c<k>`. A certificate says: over each point of a box in three positive real parameters there is a solution of six equations in six complex unknowns, inside a stated box around its centre. It has two lifts, A and B, for the two signs of a square root. A file here proves for one lift of a certificate for a very large box that there is **no end of the kind in question over the whole certificate box, for every label** (the predicate `RG.RestBoxKillAll` leaves out three special kinds of ends; other files treat them):

    theorem kill : RG.RestBoxKillAll (.. MixTMCert<name>.c<k>_data false)        lift A; `true` for lift B

The proof cuts the box into halves until, on each part, one *leaf* decides: one of the masses `m5`, `m1` is not real and positive there, or the sizes of a few quantities contradict each other ("the rule by sizes"). A leaf is a record of whole numbers and fractions. Lean's kernel computes everything again from the certificate and compares it with the record; a wrong number would be refused. There are 301,793 leaves in all, at most 108 in one file; 72,258 files need no cut.

## How to call it

    bash make.sh SMSHI.HCHKm4x8x20b2W192p3_1_c54A OUT     one file, a fifth of a second
    bash make.sh --list NAMES OUT                         all modules named in the file NAMES (one a line)
    bash make.sh --all OUT                                all files, 1 GB
    bash make.sh --sums                                   module and SHA-256 of its text for all files, writes nothing
    bash make.sh --names                                  the names of all modules

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing outside this folder is read. Several calls may write into the same OUT at the same time.

## Where the data come from

`data/huge.tsv.zst` holds one line for each file: which lift, the cuts, and the numbers of the leaves; `data/blocks.tsv` says where a block of 1,500 lines begins. `program/write_texts.py` explains each field at its beginning. A search in ordinary arithmetic found the cuts and the numbers once; it is not needed here, because the kernel checks every leaf again. The table was read back out of the Lean files that were compiled for the proof.

## Same bytes

All 126,280 texts were written with this program from this table and compared with the published list of SHA-256 sums of the Lean texts: every one is the same. As a control one digit was changed in a line of the table, and the sum of that text alone changed.

The comment at the head of a file names, by short words, the programs and makers that wrote it first. These words have no other meaning.

## Compiling

While Lean compiles such a file it reads only the imported modules.
