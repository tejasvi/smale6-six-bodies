# Tubes of the light chart

This folder writes 214,810 Lean files, two for each of 107,405 blocks. A block is a list of at most 60 certificates of the package `GCPL`. The files are used in input 3, below the closing file `CoreTopFinalV41`.

| file | number | what it says |
|---|---|---|
| `E1FLD.D<cell>_<n>` | 107,405 | for every certificate of the block the digits of its seven unknowns, packed into whole numbers; the kernel computes the test `digL` on them and it answers yes |
| `E1FLJ.T<cell>_<n>` | 107,405 | theorem `tb_<certificate>`: for every point of its box the seven equations of the certificate have a zero in the rectangles of the certificate, and this zero lies within the given radii around the polynomials with these digits |

`<cell>` holds the three numbers of a cell (`m` in front of a number: minus), `<n>` is the number of the block in this cell. The package `E1FLJ` has 13,016 other files (kill parts, records, last files of the cells and 949 tubes of two older forms). This program does not write those; they are listed as texts in another folder.

## How to call it

```
bash make.sh E1FLJ.TQm38_4_31_1086 OUT  # one file; its certificates lie in this folder
bash make.sh --all OUT 64               # all files, with 64 processes
python3 program/make.py --list          # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. **The certificates are an input:** the program reads the Lean texts of the package `GCPL` that a block names, at `OUT/GCPL/<name>.lean`. If one is missing, it names it and stops. For all blocks together these are 253,581 files; the folder `certified-discs-light-chart` gives them (`INPUTS.tsv`, `names/certificates-read.txt.zst`). The few certificates that the samples need lie in `data/certificates`. The texts have two forms, and the program reads both: in 239,988 of them a certificate has start values, and the program finds the seven polynomials from them by Newton steps; in 13,593 the polynomials themselves stand there, packed into whole numbers.

A tube file takes less than a second. A digit file takes half a minute to a minute, because the digits are computed again from the certificates with large whole numbers. With a C compiler it takes a quarter of a second:

```
cc -O2 -shared -fPIC -o centre.so program/centre.c
CENTRE=$PWD/centre.so bash make.sh E1FLD.DQm38_4_31_1086 OUT
```

`program/centre.c` does the Newton steps with the same whole numbers. If a number could become too large for its 192 bits, the program goes the slow way by itself.

## Where the data come from

`data/blocks.tsv.zst` has one line for each block: the certificates in their order, and for each one letter that says in which of two forms its digits are written. The long form (`l`) has all terms up to degree 6. The short form (`s`) has the terms up to degree 3, and the sum of the others is added to the radius. The digits are the same as in the file of the package `E1FLK` that uses the tube, and there each form belongs to its own way of proof. The order in a block is the order in which the certificates were finished. It cannot be computed again, so it stands in the table.

## Same bytes

The published list has the SHA-256 of every text.

- **All 214,810 files** were written once with this folder out of the 253,581 certificate texts of the published list, and their SHA-256 compared with the list: all are the same (nine digit files in a second run, after 46 letters of the table had been corrected). For the digit files `centre.c` did the Newton steps; the whole took 24 processor hours.
- **The slow way**, without `centre.c`: the digit files of all 2,307 blocks that use the packed form of the certificates, and of 267 blocks drawn by lot out of the others, were computed that way too: the same.
- **Forms:** the letters `l` and `s` of all 6,375,658 certificates were read out of the published digit files, whose sums were checked. Where a certificate has no terms above degree 3, the two forms differ only by one unit in the radius.

Nothing depends on the machine: the program uses whole numbers only.

The heads of the files name the program that wrote them first (`light_v7a.py` and similar) and two names of makers. They stay as they are, because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0. The tube files were compiled with `--threads=1 -DElab.async=false`. For the digit files we do not know every option of the command line; their options inside the text are complete. Lean reads only the files that a text imports and starts no other program.
