# Clusters of solutions, joined by certificates at single masses

25,573 files `FCLU.<cluster>.<file>` and `C13AXU.<cluster>.<file>` of input 33. The certified solutions of a cluster lie in many small boxes of the three mass ratios. The files of one cluster join these boxes into one member over a whole region:

- `Defs`, `B<n>`, `Base`: the boxes and the certified tube over each of them;
- `W<n>`, `WP..`: for every wall between two neighbouring boxes one rational mass at which the solutions on both sides are the same;
- `P<n>`, `PD`, `PF<n>`, `PH`, `P`: the boxes that hold two solutions, and their facts;
- `Q<n>`, `Wl`: the finite test (computed by the kernel) that the boxes cover the region along a tree of cuts;
- `Top`, `Mem`: the theorem, one tube set with all solutions of the cluster over the region;
- `Side`, `Place..` (some clusters of `FCLU`): at one exact mass, which zero lies in which box.

The certified tubes themselves stand in other families, which these files import. (Four more names of `C13AXU` are in the library.)

    bash make.sh MODULE OUT                                 one file
    python3 -B program/texts.py -l NAMES OUT PROCESSES      a list of names, one a line (or the word all); prints the SHA-256 of every text; OUT = - writes no text

## What the program does

The texts have 4.2 GB; four fifths of them are certificates of the form `PTJ.PZ` (a zero of ten equations at one exact rational mass, with 36 digits, and the inverse of the Jacobian there) and lists of numbers that belong to a chart and a mass. All of it follows from the mass, which stands in the text, and from which zero it is. So `data/texts_<number>.xz` holds the texts with a short mark in place of every long number:

- `«c X r ..»`: the certificate at the mass `X` with radius 2^(r-120); the twenty numbers are a rough zero, four digits (real parts, then imaginary parts). `program/certificates.py` takes it to 60 digits by Newton steps with whole numbers and computes the inverse of the Jacobian in ordinary floating point numbers by elimination;
- `«p X chart»`, `«s X chart»`: the point of a chart at the mass `X` and its ten scales. They are products of powers of the three masses, cut off at 2^-120; `data/charts.tsv` has the exponents for each of the 654 charts, in twelfths.

`data/index.xz` says in which file a text stands. A hundred and ten certificates stand in the texts as they are.

The texts are the same byte for byte on every machine: whole numbers, and + - * / on 64-bit numbers, one step after the other in a fixed order; no numpy, no library.

Every one of the 25,573 files was written once from these tables alone and held against the list of texts: all have the sum of the list. Two files of every form (68) were written again under Debian 13 with its own Python 3.13, and on an Intel processor: the same texts.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Versions and time

Needs python3 (3.9 or later) and nothing else. About half a second for one file, most of it for reading the tables; all files in an hour of one processor, with a tenth of a gigabyte of memory a process.

## Compiling

Lean 4.35.0 with `-j 1 -DElab.async=false` (for `C13AXU` this was looked up for three clusters only). A file reads nothing while it is compiled and starts no program. It imports the files of its cluster, the tubes of the boxes (other families) and files of the library.
