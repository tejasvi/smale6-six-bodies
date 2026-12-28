# tubes-and-classes-over-chart-boxes

Lean texts of 227845 files of package P2LR.

A file belongs to one box of the three parameters of a chart. It holds tubes around the classes of solutions over this box: for every class a centre (five unknowns, polynomials of degree 6 in the three parameters), an approximate inverse of the Jacobian matrix (degree 2 or 6), scales and radii, all as whole numbers in units of 2^-60, packed into long integers.

The theorems of a file speak of the good points of the box (`p2InBoxG`: points of the box with `goodP2K`). For each of them every tube holds at least one zero of the equations of its class, and at every point of the tube the unknowns x and y are not zero and the condition of its kind holds (`PTubeOKG`, fields `ex`, `nz`, `kill`). No point of one tube, nor its partner under the change of sign, lies in another tube (`PSepG`). For classes at infinity there are escape tubes (`PTubeEscOK`). Two solutions that come close to each other share one pair certificate, which counts twice. When the count reaches 120, the definition `piece` puts everything together. A file for a smaller box takes over the finished tubes of the box above it; a file whose head says `complete=False` has fewer than 120 and no `piece`, its other classes are finished over smaller boxes.

## Use

First put the four large tables `data/frames-1.xz`, `data/numbers-1.gz`, `data/numbers-2.gz` and `data/numbers-3.gz` (4.8 GB together) into `data/`: they are too large for this folder. `DATA.tsv` has their sizes and SHA-256 and says where they lie. Then

    bash make.sh P2LR.Ap.W1_s06_o02_a14_esc_Fp OUT      writes one text, some seconds (the first call also compiles, some ten seconds more)
    bash make_many.sh NAMES OUT 64                      writes the texts that the file NAMES names (one name a line), with 64 processes; cheaper than one call for each
    bash make.sh --all OUT 64                           writes all texts, 64 at a time (some 45 processor hours, 137 GB)

Needed: Python 3 with its standard library, and GCC or Clang (C++17) on a 64-bit machine, because the program uses 128-bit whole numbers; no other package, no network.

## How a text is made

1. The frame: the text without its packed integers, from data/frames-*.xz.
2. The numbers: program/tube_numbers.cpp solves the equations of the class on a grid of 16 x 16 x 16 points of the torus over the box, starting from a rough root, takes the Fourier coefficients up to degree 6 as the centre, and then those of the inverse Jacobian along this centre. It uses plain double operations in a fixed order and no library function, so every machine gives the same bits. The numbers in the texts came from an earlier program with other rounding errors; the differences in the last places (on the average about 1 KB for a class, in place of some 26 KB of text) are kept in data/numbers-*.gz and are added.
3. program/packed_text.py packs the numbers into the long integers and sets them into the frame.

## What is in the folder

- program/make_text.py, class_lines.py, packed_text.py, seven_bits.py, tube_numbers.cpp; program/make_names.py: the texts of a list of names (make_many.sh)
- data/systems.txt: the equations of the classes, one straight-line program for each chart and kind of class
- data/frames-*.xz, data/groups.tsv: the frames in groups of 200, each group one xz stream
- data/numbers-*.gz, data/pieces.tsv: the differences, in pieces, written by an adaptive range coder; each piece is one gzip member over bytes of seven bits (program/seven_bits.py)
- data/index.tsv.xz: for each file its place in both
- data/new_sums.tsv: the 7695 texts with a neutral comment line: name, SHA-256 of the text in the list, SHA-256 of the text as it is written here
- DATA.tsv: the large tables, their size and SHA-256; INPUTS.tsv: nothing is read from outside this folder
- samples/: three texts as the program writes them

## What does not repeat

Nothing: the same text byte for byte on every machine. All 227845 texts were written by this program and their SHA-256 compared with the list of the Lean texts: 220150 are the same. In the other 7695 texts one plain comment line (it begins with `-- Z_big`) named a working name of a maker; it is written here without that name, the number of lines is the same, and with the old line in its place the SHA-256 is the one of the list. Both SHA-256 of these texts are in data/new_sums.tsv. `make_many.sh` with the names of all files wrote the same texts. Lean does not store plain comments, so the compiled file does not change.

## What Lean reads while it compiles such a file

Only the imported modules: the library, the pair certificates P2PAIR, for some files the certificates PK2, and the file of the box above.

## The comment at the head of a file

Lean stores the comment /-! .. -/ of a file in the compiled file. It names the program that wrote the file, a working name of its maker and the record the numbers were taken from. It is kept as it was, because the compiled file would be another one without it.
