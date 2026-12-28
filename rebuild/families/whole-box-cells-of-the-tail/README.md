# Whole-box cells of the tail: 17,289 texts NPTLD.BND..C<n>_<k> and NPTLD.BNS..C<n>_<k>

Each of these texts holds about ten certificates. A certificate belongs to a whole box of three real parameters and to one chart, a polynomial system with seven complex unknowns: a centre curve (polynomials of degree 8 or 10 in the parameters), an approximate inverse of the matrix of derivatives (degree 5 or 6) and two lists of radii, all as whole numbers in units of 2^-64. Its one test is `PKL.Fast.certOKF .. = true`, by `decide +kernel`. From a passed test the theorem `PKL.cert_tube` gives, for every point of the box, exactly one zero of the system within the outer radii of the centre curve, and `PKL.cert_loc` places it within the inner radii. The packed records `NPTLD.BND..L<n>` (folder `tail-records-and-pieces`) are made of these centre curves.

## How the texts are kept

The centre curve and the inverse are least-squares fits to the zero of the system at the nodes of the box. `program/fit_numbers.cpp` computes them again from the box and a rounded zero, in plain double precision and with the same result on every processor; the tables hold the differences to the numbers of the texts, in units of the last place. `program/cells.py` puts the numbers back into the fixed words of a text. So every text comes out byte for byte, with the SHA-256 of the list of sources; no processor setting is needed.

* `data/cells-*.bin` the cells: box, rounded zero, radii, differences;
* `data/modules-*.xz`, `data/skeletons.jsonl.xz`, `data/places.tsv.xz` the texts around the numbers and the places of the cells;
* `data/programs.txt.xz` the 52 charts as straight-line programs (they are the modules `NPTLD.BNDCH.*`); `data/matrices_*.txt.xz` the fit matrices as three kinds of processors had computed them;
* `data/sums.tsv.xz` the first 16 digits of the SHA-256 of every text.

## Use

First put `data/cells-00.bin` (1.9 GB) into `data/`: it is too large for this folder. `DATA.tsv` has its size and its SHA-256 and says where it lies. Then

    bash make.sh NPTLD.BND.MP8K11B0022L002181abaFm.C0_0 OUT      one text, some seconds (the first call compiles the C++ program)
    bash make.sh @LIST OUT                                       all modules of a list

Every text is compared with its sum. One that differs is not written: the program says `OTHER SUM` and ends with code 3.

Python 3 with its standard library and a C++ compiler (g++, or the one named in CXX). The compiler must not fuse products and sums: the program is compiled with `-ffp-contract=off`. Lean reads or starts nothing else while it compiles these files.
