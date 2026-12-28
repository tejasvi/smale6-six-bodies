# Clusters of solutions of one region, joined by certificates at single masses

7,967 files `R5HU.<cluster>.<file>` of input 33. The certified solutions of a cluster lie in many small boxes of the three mass ratios. The files of one cluster join these boxes into one member over a whole region; here are the 16 clusters of one region. They are built like the files of `clusters-of-solutions-joined-by-point-certificates`, with some more forms:

- `Base`, and in large clusters `Base<n>` and `BaseK<n>`: the boxes, the certified tube over each of them, and the facts of every member;
- `W<n>`: for every wall between two neighbouring boxes (up to eight walls a file) one rational mass at which the tubes on both sides hold the same solutions;
- `P<n>`: a box that holds two solutions: the set of the two, and its facts;
- `Q<n>`, `Wl`: parts of the finite test (computed by the kernel) that the boxes cover the region along a tree of cuts, and the list of all walls;
- `Top`, `Mem`: the theorem, one tube set with all solutions of the cluster over the region.

The certified tubes themselves stand in other families, which these files import. Four more files, `R5HU.X0101H.Sd1` to `R5HU.X0101H.Sd4`, go out as texts, and `R5HU.X0101M.Base` is in the library.

    bash make.sh MODULE OUT                                 one file
    python3 -B program/texts.py -l NAMES OUT PROCESSES      a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

## What the program does

The texts have 979 MB; most of it are certificates of the form `PTJ.PZ` (a zero of ten equations at one exact rational mass, with 36 digits, and the inverse of the Jacobian there) and lists of numbers that belong to a chart and a mass. All of it follows from the mass, which stands in the text, and from which zero it is. So `data/texts_<number>.xz` holds the texts with a short mark in place of every long number:

- `«c X r ..»` (89,968 times): the certificate at the mass `X` with radius 2^(r-120); the twenty numbers are a rough zero, four digits (real parts, then imaginary parts). `program/certificates.py` takes it to 60 digits by Newton steps with whole numbers and computes the inverse of the Jacobian in ordinary floating point numbers by elimination;
- `«e X r ..»` (299 times): the same with a smaller radius; here the inverse is computed with whole numbers of 700 bits;
- `«n NAME»` (5,881 times): the mirror image of the certificate `NAME` of the same text: the first four numbers of the zero with the other sign, and the inverse of that certificate as it is;
- `«p X chart»`, `«s X chart»`, `«q X chart»`: the point of a chart at the mass `X`, its ten scales, and the eight scales of the chart `nks6`. They are products of powers of the three masses, cut off at 2^-120; `data/charts.tsv` has the exponents for each of the nine charts, in twelfths.

`data/index.xz` says in which file a text stands.

The texts are the same byte for byte on every machine: whole numbers, and + - * / on 64-bit numbers, one step after the other in a fixed order; no numpy, no library.

Every one of the 7,967 files was written once from these tables alone and held against the list of texts: all have the sum of the list. Up to three files of every form (54) were written again under Debian 13 with its own Python 3.13, and on an Intel processor: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Versions and time

Needs python3 (3.9 or later) and nothing else. Less than a second for one file; all files in about twenty minutes of one processor, with .14 GB of memory a process.

## Compiling

Lean 4.35.0. The option in the table (`-DElab.async=false`) was not looked up for these files. A file reads nothing while it is compiled and starts no program. It imports the files of its cluster, the tubes of the boxes (other families) and files of the library.
