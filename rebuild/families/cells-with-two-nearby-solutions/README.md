# Cells with two nearby solutions

This folder writes 405,086 Lean texts, byte for byte as they were compiled. In 2,455 of them a comment is shorter than in the compiled text (see below).

    bash make.sh MODULE OUT              one text, as OUT/<its path>.lean
    bash make_many.sh NAMES OUT [LANES]  the texts whose names stand in the file NAMES, one name a line
    bash make.sh all OUT [LANES] [BEGIN] all texts, or those whose names begin with BEGIN
    bash make.sh all - [LANES] [BEGIN]   writes nothing, compares every text with data/SUMS.tsv.zst

It needs bash, python3 (3.8 or later), zstd, tar and a C++ compiler, and reads only this folder. The large files of `data` are listed in `DATA.tsv` with their sizes and SHA-256; they belong into `data`. The three texts in `samples` can be written without them. One text takes some seconds; all of them take about ten hours on one processor core. For a list of names use `make_many.sh`: 1,000 texts took 16 seconds with 16 processes. It ends with code 1 when a name is not in this folder; the other texts are written all the same.

## What the files say

The three parameters are ratios of the masses, the unknowns are ten complex numbers, and a solution is a zero of the ten equations of a chart. Near a fold two solutions come so close to each other that a box around one of them alone cannot be certified. These files treat both at once. The unknowns are the centre c of the two solutions, their direction v with one entry fixed as 1, and the number D; the two solutions are c + e v and c - e v with e^2 = D. For (c, v, D) the equations have one regular solution, also where the two solutions meet (D = 0).

The second part of a name says which kind of file it is.

- `BPAIR.K.<group>.<cell>` holds the numbers of one cell: a box of the three parameters, polynomials for (c, v, D) and for an approximate inverse of the derivative, and the radii. All numbers are whole, in units of 2^-64.
  - With `K` and `R` at the end of the name, the kernel evaluates the test on these numbers.
  - With `T`, the theorem that follows: at every point of the box exactly one zero of the equations for (c, v, D) lies within the radii of the polynomials, and it lies within the smaller radii `rinN` as well.
- `BPAIR.C.<group>.<cell>N` carries this over to the chart, for all masses whose parameters lie in the box. The solutions of the chart in the tube of the cell are exactly those of the form c + e v with e^2 = D; so there are at most two over each choice of the masses. The tube is closed, with finitely many solutions over every choice of the masses and local bounds.
- `BPAIR.B.<group>.<block>` holds several cells with all these parts in one file.
- `BPAIR.G.<group>.<name>`: joins of cells that meet (a solution in the tube of one cell, over masses of the other, lies in the tube of the other, and the other way round; the kernel tests this at one rational point for each pair), the groups of joined cells, and a condition on the masses and positions that holds at every solution of a cell (over all masses of the cell, or over those in a band such as 512 m2 <= m3).
- The other files, some 3,700, hold the general theorems for such cells, the charts, and theorems about whole groups.

## What is stored and what is computed

- `data/texts_NN.tar.zst` holds the texts with a sign (`@` or `#`) in place of every long number.
- `data/cells_NN.zst` holds the long numbers, cell by cell. `program/cells.cpp` does not store them as they are. It computes the zero of the equations at the Chebyshev nodes of the box to about 30 digits, the inverse of the derivative to more than 20 digits, and the same least-squares fits as the search. Only the differences to the saved numbers are kept, 10 to 18 bits each: they are the rounding errors of the search, which worked in double precision. The 139,351 cells take 49 KB each on the average; as text one takes about 640 KB.
- `data/charts.txt` holds the equations of the charts, taken from the Lean texts of the charts (`BPAIR.K.<group>.Chart`).
- `data/where.tsv.zst` says where each text and its cells lie, `data/SUMS.tsv.zst` holds the SHA-256 of every text as this folder writes it.
- 55 texts hold no long numbers of this kind or stand whole among the texts: 52 take the polynomials of other cells by name, and three cells lie too close to a singular point.

All operations of `cells.cpp` stand in a fixed order and are plain operations on doubles, or on sums of two doubles made of them. So every processor gives the same bytes. This was tested with three sets of instructions and on processors of two makers. All 405,086 texts were written once from this folder and compared. The program must be compiled with `-ffp-contract=off` and never with `-ffast-math`, as `make.sh` does.

## Neutral heads

In 2,448 texts a plain comment lost a name or a hint; the compiled file does not change. In 7 texts this concerns the head, which the compiled file keeps as a comment. `CHANGED.tsv` lists all 2,455 with both SHA-256 (as compiled, as written here).

## How the numbers were found

By a numerical search (Newton's method at the nodes and least-squares fits in double precision, then the exact test of the radii). Its last digits hang on the start points and on the processor. The start points are not kept for all cells, so the search itself is not part of this folder.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The limits for depth and steps stand in the texts.
