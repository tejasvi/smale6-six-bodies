# Tail records and pieces: 839,156 texts NPTLD.*

The Lean texts of the modules `NPTLD.*` stand here as tables and a small program (all but the whole-box certificates `NPTLD.BND..C<n>_<k>` and `NPTLD.BNS..C<n>_<k>`, which have a folder of their own, `whole-box-cells-of-the-tail`). Every text comes out byte for byte, with the SHA-256 of the list of sources.

## What the texts say

A record is a tube: over a box of three real parameters it encloses one branch of zeros of a polynomial system with seven complex unknowns (a chart of the balance equations). Its tests are the enclosure itself, three expressions without a zero on the tube, and one expression with positive real part there, which a configuration of the kind in question cannot have.

* `..B<n>` sixteen records, all numbers as lists (predicates `HKD.PTC.RecOK4C`, `NPTL1.PT2.RecOK4`);
* `..L<n>` up to 64 records, the numbers of a record packed into one integer, one Boolean test a record (`KT4X.cA2`, `KT4X.cB2`, `KT4S.cS2`);
* `..LK`, `..Keys`, `..KeysI`, `..KeysT` the equations and expressions of the charts;
* `..H`, `..H<n>` the facts of the packed records under the names that the pieces use (`NPTL1.RSG.RecG`);
* `..Piece`, `..Part`, `..Light`, `..K<digits>`, `..K<digits>L` one cell of parameters each (a module `K..` holds several): up to 120 records whose tubes are disjoint and hold every zero of the system, and out of them a value of `RGK1.D3G.PieceC` (built by `NPTL1.PT2.pieceTail4N`, `HKD.PTM.pieceTail4NM` and their relatives), which says that no point with the chart property has its base in the cell and its pair of coordinates in the part that the piece owns;
* `NPTLD.BNDCH..` the charts of the whole-box certificates: a straight-line program, its joined form, and the proof that both say the same;
* `NPTLD.OWN..` one leaf of the cover: the kernel computes its region, and the pieces of its cells together own every root there (`RGK1.D3G.RouteG`).

## How the texts are kept

The numbers of a record fill nine tenths of a text, and they follow from little: the equations of the chart, the box, the 14 double numbers of the zero at the centre and 14 radii. The centre polynomial of order three, the approximate inverse of the derivative and the three derivatives of this inverse are computed again (`program/crec.py`, with the arithmetic in `program/numbers.c`), and `program/records.py` puts them back into the text. Where a few last digits come out otherwise, the differences in units of half the last place stand in the table; a number that does not come out at all stays in the text. So nothing has to be believed: `write_texts.py` compares every text with the first 16 digits of its SHA-256 and says `OTHER SUM` if one differs.

* `data/index.tsv.zst` one line a module: file, place, setting, digits of the sum;
* `data/<class>.<nn>.zst` blocks of texts with marks in the place of the numbers, and the numbers of their records (B: lists, L: packed, P: everything else);
* `data/systems.json.zst` the 203 different systems of the packed records.

## Use

First put the five large tables `data/B.00.zst`, `data/L.00.zst`, `data/L.01.zst`, `data/P.00.zst` and `data/P.01.zst` (5.8 GB together) into `data/`: they are too large for this folder. `DATA.tsv` has their sizes and their SHA-256 and says where they lie. Then

    bash make.sh NPTLD.R05C.T555_7_13_10N2.B002 OUT      one text, some seconds
    bash make.sh @LIST OUT 32                            all modules of a list, 32 processes
    bash make.sh all OUT 64                              everything, some 16 processor hours, 500 GB

Lean reads or starts nothing else while it compiles these files.

## Versions, and what hangs on the processor

Needed: Python 3 with its standard library (tried with 3.13.5 and 3.14.4), `zstd`, and a C compiler (`cc`, or the one named in `CC`). No other package and no special processor: `program/numbers.c` does every step of the arithmetic with double-precision numbers in a fixed order, so the digits hang neither on the processor nor on a library. The program compiles it at the first start, into a folder of its own among the temporary files (or into the folder named in `RECORDS_LIB`). Before the first text it solves one small system, and it stops with code 3 if the compiler has changed the order of the arithmetic.

The records were searched with numpy. Its library for matrices adds up in one order on processors with AVX-512 and in another one on processors with AVX2, so the last digits of an inverse matrix come out in two ways. The index names the one of every text, and `numbers.c` holds both:

* setting 1: the order for AVX-512;
* setting 2: the order for AVX2;
* setting 0: no numbers to compute.

All 839,156 texts were written with this program and held against the list: none is another (Python 3.13.5, `numbers.c` compiled by gcc 15.2, an AMD processor, 64 processes, 37 minutes). 324 texts by lot also came out the same on the same machine when it was told to hide its AVX instructions and its fused multiply-add, that is, with the steps that an old processor takes.

This is the way back from finished certificates to their texts, not the search that found the zeros. Stored heads of the texts name a maker and a program, as the compiled files do.
