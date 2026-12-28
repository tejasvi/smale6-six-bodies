# Cells near a growth line

4,744 Lean files, the package `LBB12GW`. The program writes every one of them, character for character.

## What the files say

Each file holds some cells `C0`, `C1`, .. of one chart. A cell is a box in three parameters, that is a closed set of masses, with a tube: a polynomial map that gives the ten unknowns of the equations `Z10` over the box, and radii. The theorem `C<i>.held` says three things about it: over every mass of the cell exactly one solution lies in the tube (`Piece`); the tube is closed, every solution in it lies in its interior, and over each mass they are finitely many (`TubeFacts`); and every solution in it satisfies the three inequalities of the hold test, `Re (w^k E) <= S` for the three cube roots of unity `w^k` (`TriHoldQ`).

## How the program works

The coefficients of the maps stand in the texts as long packed integers: one integer `a0 + a1 2^96 + a2 2^192 + ..` for a whole polynomial. `data/` holds the texts with every such integer taken apart, 1.8 GB in place of 4.5 GB (both packed). `program/print_texts.py` puts the integers together again and compares every text with its SHA-256 before it is written.

The program prints saved numbers. It is not the search that found them: that ran in floating point on several kinds of processors.

## Use

    bash make.sh MODULE OUT
    bash make.sh all OUT 16

The second line writes 8.8 GB into `OUT`. The program needs Python 3.8 or later and `zstd`, nothing else. One file alone takes some seconds (texts stand in blocks of 64). Every file repeats to the byte.

Lean reads no data file and starts no program while it compiles these files.

The heads of the files are the stored ones: they name the maker and its program.
