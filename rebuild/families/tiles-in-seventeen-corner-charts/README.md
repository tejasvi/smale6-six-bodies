# Tiles in seventeen charts near a corner of the space of masses

A program with its tables: it writes the 27,317 Lean files whose module names have the form `FarCornQ1L.P<group>L<batch>` (15,559) or `FarCornQ1L.P<group>E<batch>` (11,758), each byte for byte as it was compiled.

    bash make.sh FarCornQ1L.PV3Rs111111111L2216 OUT
    python3 program/write_text.py --all OUT 32            all files, 32 at a time

## What a file says

The solutions of a system of ten equations in ten complex unknowns (`Z10`, central configurations of four bodies) depend on three real parameters, the ratios of the masses. Near a corner of the space of masses they are described in seventeen charts. A chart has nine or ten complex unknowns z, as many equations, and three parameters t1, t2, p; the third one is allowed to be complex. A *leaf* is a small box: two intervals for t1 and t2 and a disc for p.

A file `..L<batch>` holds up to a hundred leaves, mostly eight. For each leaf it has

* `zN<k>`: one long number, in which the zero of the equations over the box is packed as polynomials of degree 6 in the three parameters (coefficients in units of 2^-32),
* `yN<k>`: another one, with an approximate inverse of the matrix of derivatives as polynomials of degree 1 (units of 2^-14),
* `leaf<k>_ok`: the kernel computes the test `checkLeaf` on these numbers and two lists of radii, and it answers yes. From this follows, by a theorem of the library (`TubeCert`), that over every point of the box there is exactly one zero within the first radii of the polynomials, and it lies within the second radii.

318 of these files repeat leaves of other files under new names and take the numbers from there.

A file `..E<batch>` draws the conclusion for the leaves of `..L<batch>`: `D<k>_tubeFacts` says `GBC127A1.TP.TubeFacts T M` for the set T of the points of the tube over a closed set M of masses that lies in the box (with the conditions on M that the theorem names): T is closed; its points lie over M; T holds all points over M near each of its zeros; and over each point of M it has only finitely many zeros.

A group is a chart with its signs and scales: `V1e`, `V2e`, `V3R`, `V3uR`, `V3uE..`, `M1..`, `M2N..`, `M2u..`, `M2uE..`; `p` and `m` are signs, the digits after `s` are the scales of the unknowns (all 1, but for three groups of `V2e`).

## What the program does

* `program/tiles.c` computes the two long numbers of a leaf from its box and a zero near the middle: Newton's method at 49 x 81 points of the box, then the polynomials that fit best (at these points they are plain sums), then rounding to whole numbers. In double precision; nothing in it has to be trusted, Lean checks every leaf in whole numbers.
* `program/write_text.py` finds the leaves of a file and puts everything into its text.
* `data/leaves/`: for each group its files with their leaves: label, box, depth, a zero near the middle (five digits), the two lists of radii; `data/charts.json`: the equations of the groups and their derivatives as straight-line programs; `data/templates.json`: the words of the texts; `data/words.zst`: the texts of six files whose labels do not follow the rule.

The boxes were found by a search, and the radii by the exact test itself in whole numbers; these programs are not in this folder, their results stand in `data/leaves/`.

There are 120,688 leaves with numbers of their own. In 294 of them one coefficient lies so near to the middle between two whole numbers that our file has the neighbour of the number that the program finds; these places are marked in the table.

It needs Python (tried with 3.13 and 3.14), a C compiler (`cc`, or `CC=..`; tried with gcc 15.2) at the first call and the command `zstd`; no packages. All operations are written out and compiled without contraction, so every processor gives the same bytes.

## Checked

All 27,317 texts were written by this folder as it stands (`--all`, Python 3.13.5 on Debian 13, AMD processor, the C program compiled with gcc 15.2) and compared with the list of the files that were compiled: 27,317 equal, none different. A draw of 60 files was written on an Intel processor as well: 60 equal. The two long samples come out the same with `-O0` and with `-O3 -march=native`.

## Time

A file of eight leaves takes one to three seconds on one processor, a file without numbers of its own a tenth of a second; all files together some six processor hours.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Options: `--threads=1 -DElab.async=false`.
