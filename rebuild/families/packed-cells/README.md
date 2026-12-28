# Packed cells

This folder writes 29,000 Lean files, the packed files `<cell>.S<k>` of all cells whose names begin with `HpH2P` (26,783 files), `P2NX` (1,715 files) or `R1EP` (502 files). All are used in input 35: the first two below the theorem of the module `H2bP2FinalV1`, the third below modules whose names begin with `AL2R1B`.

## What the files say

The equations of a central configuration of four bodies with two parameters (x2, x3) have several hundred complex zeros. The plane of the parameters is covered by cells, and over a cell the zeros are followed one by one. (In the cells `P2NX` two of them meet; that pair is followed by other files.) For this the cell is cut into small boxes, for each zero in its own way. A small box holds the numbers of a tube about the zero, and a test shows that the zero stays in the tube and that it does not belong to a configuration that the theorem has to find.

An `S` file holds at most 1,000 small boxes, most of them 250. Each is packed into one whole number, and for each there is a theorem that its test holds (`tileOkK`, computed in the kernel). The theorem `ok` of the file joins them. The other files of a cell (`L`, `T<k>`, `C<k>` or `Cell`) put the small boxes together to trees and to the finished cell; they are not written here, their texts stand in the folders `cells-and-steps-over-the-parameter-plane` (`HpH2P`), `tubes-of-zeros-that-meet` (`P2NX`) and `remaining-short-families-last-01` (`R1EP`).

A packed number holds 455 numbers: the box, a polynomial of order 3 for the zero, an approximate inverse of the derivative, two radii with seven scales, and the number of the test that shows that the zero is not wanted.

## How to call it

```
bash make.sh HpH2P.Mz2063.S0 OUT           # one file
bash make.sh --cell HpH2P.Mz2063 OUT       # all S files of one cell
```

It needs Python 3.13 or later and nothing else: no further package, no particular processor, and it reads nothing outside this folder. A small box takes about one thousandth of a second, so a file takes about a second or less; for the largest cells reading the table comes to it (about two seconds). An older Python 3 gives the same text, but about twenty times slower, because the operation `math.fma` is new in Python 3.13 and is replaced by exact fractions there. The program does the same by itself on a processor from before 2013 if the C library rounds this operation wrongly. A file has about 3 MB, all files together about 100 GB.

## The tables

`data/cells/` holds for each cell a small text file and a table. The text file says for each `S` file how many boxes it has, whether a further test is made for each box because the mirror image of the zero is followed too (`flip`), and which form of proof it has. The table keeps of each small box the box, the zero at its centre, the two radii, the seven scales, the number of the test, and on which kind of processor its numbers were found. Polynomial and inverse are not kept, because they are a function of the box and the zero; `program/leaf.py` computes them.

Zeros, radii and scales were found by a search. It is not needed here and is not part of this folder: Lean checks every small box again, and wrong numbers would be refused.

A zero is kept as the texts give it, as a multiple of 2^-80. If one of its fourteen real parts is smaller than about 10^-8, this cuts away last digits on which some numbers of the inverse depend. That happens above all for zeros that are their own mirror image, where some parts are nothing but rounding noise. For such small boxes the table also names these numbers and what has to be added to them. Of the 8,924,061 small boxes 2,094,517 have such additions, mostly a dozen numbers. In some 440 small cells nearly every computed number of a box needs one in its last digit or two: they were made with another processor or matrix library, which we could not name.

In 7,698 small boxes of the cells `R1EP` the zero was found with more digits than a double holds. These boxes stand in the tables as their packed numbers, whole.

## Same bytes on every machine

The polynomial and the inverse were found in double precision with numpy and its library OpenBLAS. The last digits of such numbers depend on the processor, because the library adds in another order and joins products and sums in another way on processors with AVX-512 than on those without. `program/series.py` and `program/small_inverse.py` therefore write out every single operation as the library makes it, in both ways, and the table says for each small box which of the two it needs. So the text does not depend on the machine.

All 29,000 files were written with this program from these tables, with Python 3.13 on a processor of the AMD Zen 4 family, and all have the SHA-256 of the published list. For 23,784 of them a first form of the program, which used numpy itself, had given the same files before.

## Compiling

`lean --threads=1 -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. In our records a file of 300 boxes took about 1,300 seconds on one processor and at most 1.5 GB of memory beside the imported files.
