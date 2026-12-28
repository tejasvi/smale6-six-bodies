# Single tubes of the face curve: FCF.Box

A tube is a certified solution of a system of six equations over a small box of three parameters: six centre polynomials `X`, an
approximate inverse `Y` of the Jacobian (36 polynomials), and for every unknown a radius for the real and one for the imaginary part.
The kernel checks one Krawczyk test a tube (`checkE .. = true := by decide +kernel`). By the library theorem `MixTMS.checkE_sound` the system then has, for
every parameter point of the box, exactly one solution within these radii of the centre polynomials.
162,772 modules hold 2,867,308 tubes. Written out, such a module is a text of some 7 MB, about 1.2 TB in all; here they are tables of 4.0 GB and
a program that writes every text again, byte for byte.

## The program

    bash make.sh FCF.Box.F1AG2t.FEw05yAG2k231d10 OUT                    one module
    python3 -B program/write_tubes.py --list NAMES OUT LANES            many modules (one name a line), several processes

The numbers of a certificate follow from its box and its root: `X` is the truncated power series of the solution through the root, `Y` the
truncated series of the inverse Jacobian along `X`. `program/tube_numbers.cpp` computes both with plain double operations in a fixed order (no
fused operations, no library of linear algebra), so that every machine gets the same bits. The search that found the certificates had
rounded a little differently; the tables hold the differences, in units of the last binary place, nearly all of them between -4 and 4.
`program/write_tubes.py` adds them and writes the text (`program/polynomials.py` packs a polynomial into one integer, as Lean unpacks it).
`program/programs.txt` holds the fourteen systems (one for each chart) as straight-line programs, the same instructions as in the library modules `WCDF1.SEAM.ProgK1<chart>V1`.

## The tables

`data/index.tsv.zst`: module, table, place and length of the block, first tube, number of tubes, name of the cover (it stands in the head comment).
`data/tubes_*.xz`: rows of blocks. A block is an xz stream of its own (`xz -dc` reads a whole table, the program only the block that it needs), and four kinds of lines stand in it:

1. one line of JSON: chart, degrees, number of tubes, modules;
2. in hexadecimal, whole numbers of 16 bytes in the unit 2^-64 (centre and half widths of the box, radii, root: real and imaginary part of each unknown), field by field, byte by byte, the lowest byte first;
3. one byte for every coefficient of `X` and `Y`, coefficient by coefficient: the difference to the computed number. The 200 bytes used are no letters (`CODE` in the program: 0, 1, -1, 2, -2, .. 99, -99, and one mark);
4. for every mark one line: place in line 3 and the difference.

## Versions and time

Python 3.11 or later (or the newest patch release of 3.9 or 3.10), nothing beyond its own library; a C++17 compiler (`c++`, or the one that the variable `CXX` names), used once: the program is
kept in the folder for temporary files. Never compile it with `-ffast-math`. The program `zstd` for the index. One to three seconds for a module.

Lean reads nothing but the imported modules while it compiles such a file.

It reads nothing outside of this folder (`INPUTS.tsv`: none).

## What does not repeat

Nothing: way `program`, the same text byte for byte. Every one of the 162,772 modules was written once with this program and has the SHA-256 of the published list; a table
with one changed difference gave another text. The head comment of each text names the program and the day of the search as they were.

`texts.list`: the modules `FCF.Cov2..`, one for each lift of a root over one box of the parameters: every tube passes the light check of its chart, the values of the tubes lie in one
hull, and in 6,449 of the 14,592 files the boxes of the tubes and a list of holes cover the box; and 42 files (`FCF.Link..`, `FCF.Lift..`, `FCF.ChRow2..`) that join a chart to the equations. They come as texts, .62 GB packed. The remaining modules of the name `FCF` were written by hand and stand in the library.
