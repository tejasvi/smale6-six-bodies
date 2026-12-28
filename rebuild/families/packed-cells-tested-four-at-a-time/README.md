# Packed cells, tested four at a time

This folder stands for the 14,203 Lean files whose names begin with `R1CP`. They are used in input 35, below the theorem of the module `HAL1.FaceALFinalV1`.

* 8,500 of them, the packed files `R1CP.C<n>.S<k>`, are written by `make.sh`, byte for byte as we have them.
* The other 5,703 (`T<k>`, `L`, `Cell` and the lemma `R1CP.ChunkV1`) are short. Their texts go out as they are; `texts.list` has their names.

## What the files say

The equations of a central configuration of four bodies with two parameters (x2, x3) have several hundred complex zeros. The plane of the parameters is cut into cells, and over a cell every zero is followed by itself; 1,077 of the cells stand here. For this the cell is cut into small boxes, for each zero in its own way. A small box holds the numbers of a tube about the zero. Its test shows that one zero lies in the tube and that it is of one of these kinds:

| number of the test | what is shown about the zero |
|---|---|
| 0 and 5 | the two masses that belong to it are not real, or not positive, or the zero lies outside the range that the theorem looks at |
| 1 | the four bodies lie on a line |
| 2 | a real kite |
| 3 | it is its own mirror image, so that its coordinates W2 and W3 are real |

So over a finished cell every solution in the range of the theorem has real W2 and W3, once it is known that no solution comes in from outside (this is shown in other files).

* **`S<k>`** holds up to 300 small boxes. Each is packed into one whole number. The kernel computes the tests of the boxes (`tileOkK`), four boxes in one theorem, in 155 of the files eight. The theorem `ok` of the file joins them.
* **`L`** lists the `S` files of a cell and says that all their tests hold (theorem `hS`).
* **`T<k>`** holds the trees of small boxes for a part of the zeros of a cell, one tree for each zero. The kernel computes that the boxes of a tree fill the cell and fit together along their cuts (`ptreeOk`).
* **`Cell`** puts them together to the finished cell, a record `MixCell`.
* **`R1CP.ChunkV1`** is written by hand: the lemma that joins tests of several boxes.

A packed number holds 455 numbers: the box, a polynomial of order 3 for the zero, an approximate inverse of the derivative, two radii with seven scales, and the number of the test.

## How to call it

```
bash make.sh R1CP.C0.S0 OUT           # one file, half a second
bash make.sh --cell R1CP.C0 OUT       # all S files of one cell
```

It needs Python 3 and no further library, and reads nothing outside this folder. We used Python 3.13 and 3.14; an older one gives the same files, but slower, because it has no fused multiply-add and `program/small_inverse.py` then computes it with fractions. It does the same where the operation of the system rounds one of four known sums wrongly. A file has up to 3.5 MB, all 8,500 together 24 GB.

## The tables

`data/cells/` holds for each cell a small text file and a table. The text file says for each `S` file how many boxes it has, whether a further test is made for each box because the mirror image of the zero is followed too (`flip`), and how many boxes stand in one theorem (`together`). The table (a ZIP archive with one text file for each list of numbers, in hexadecimal digits) keeps of each small box the box, the zero at its centre, the two radii, the seven scales and the number of the test: 2,202,939 small boxes in 438 MB. Polynomial and inverse are not kept, because they are a function of the box and the zero; `program/leaf.py` computes them with `program/series.py`.

Zeros, radii and scales were found by a search. It is not needed here and is not part of this folder: Lean checks every small box again, and wrong numbers would be refused.

A zero is kept as the texts give it, as a multiple of 2^-80. If one of its fourteen real parts is smaller than about 10^-8, this cuts away last digits on which some numbers of the inverse depend. That happens above all for zeros that are their own mirror image, where some parts are nothing but rounding noise. For such small boxes (623,250) the table also names these numbers and what has to be added to them, about 13 a box; all but 8,693 of them are smaller than 2^-49. 13 small boxes stand in the table as their packed number, because their zero has more digits than a number of double precision holds.

## Same bytes on every machine

The polynomial and the inverse were computed in floating point with a numerical library, and the last digits of such a library depend on the processor. `program/series.py` and `program/small_inverse.py` write every step out one by one, in the order that the library takes on a processor with AVX2, which is the one of all boxes of this folder. The order of the steps is that of the routines of OpenBLAS, a library under the BSD 3-clause licence; the text of the licence is in `program/LICENCE_OpenBLAS.txt`. So neither the library nor a setting is needed, and the same bytes come out on every processor whose double-precision numbers follow the usual standard (IEEE 754).

We wrote all 8,500 files with this folder on an AMD processor with Python 3.13.5, and every one has the SHA-256 of our list. 271 of them, thirty cells drawn by lot, were also written on an Intel processor: the same bytes.

## Compiling

`lean --threads=1 -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. A packed file of 300 boxes took 1,400 to 1,800 seconds on one processor and about 2.5 GB of memory, with eight boxes in one theorem about 4.4 GB.
