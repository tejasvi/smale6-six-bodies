# Leaves of packed cells

This folder writes 450,916 Lean files, the packed files `HpH2R.<cell>.S<k>` of 1,809 cells. They are used in input 35, below the theorem of the module
`H2bP2FinalV1`. The other 253,216 files of the same cells are short and go out as texts; `texts.list` names them.

## What the files say

The equations of a central configuration of four bodies with two parameters (x2, x3) have several hundred complex zeros. The plane of the parameters is
covered by cells, and over a cell every zero is followed by itself. For this the cell is cut into small boxes, the leaves, for each zero in its own way.
A leaf holds the numbers of a tube about the zero; its test shows that the zero stays in the tube and that it does not belong to a configuration that the
theorem has to find.

An `S` file holds up to 1,000 leaves, mostly 250. Each is packed into one whole number, and for each there is a theorem that its test holds (`tileOkK`,
computed in the kernel). The theorem `ok` of the file joins them. With `true` behind `tileOkK` a further test is made for each leaf, because the mirror
image of the zero is followed too. A packed number holds 455 whole numbers k, each standing for k / 2^80: the box, a polynomial of order 3 for the zero
over the box, an approximate inverse of the derivative that is linear in the box, two radii, seven scales, and the number of the test that shows that the
zero is not wanted.

The other files of a cell put the leaves together: `T<k>` holds the trees of leaves of some zeros, which fill the cell and fit together along their cuts,
`L` the list of all packed files of the cell and that all their tests hold, `C<k>` or `Cell` the finished cell as a record `MixCell`.

## How to call it

```
bash make.sh HpH2R.Xy6351.S0 OUT                # one file
python3 program/make.py --all Xy6351 OUT        # all S files of one cell
```

It needs Python 3.13 or later and the program `zstd`, and it reads nothing outside this folder. A file of 250 leaves takes less than a second, for the
largest cells some seconds more, because the whole table of the cell is read; with `--all` it is about half a second a file, and 0.15 seconds with numpy.
An older Python 3 gives the same text much more slowly, because `math.fma` is new in Python 3.13 and exact fractions take its place. A file has about
2.4 MB, all together about one terabyte.

## The tables

`data/<cell>.tab.zst` holds the table of a cell, a text: a head (which files, how many leaves in each, which form of the text, which processor setting) and
then one line of hexadecimal digits for each kind of entry. All tables together have 10,991 MB for 134,739,289 leaves, some 82 bytes a leaf. Nearly
all of the 455 numbers follow from the box and the zero at its centre, and that zero is found again by Newton's method from the leaf before it. So a
table keeps of a leaf only the step from the box before, the last digits of the zero, the two radii, the number of the test, the scales where they are not
simply the absolute values of the zero, and a few corrections in last places.

A zero is written as a multiple of 2^-80. If one of its fourteen real parts is smaller than about 10^-8, this cuts away last digits on which some numbers
of the inverse depend; that happens above all for zeros that are their own mirror image, where some parts are nothing but rounding noise. For such leaves
the table keeps some of the bits that were cut away.

Zeros, radii and scales were found by a search. It is not needed here and is not part of this folder: Lean checks every leaf again, and wrong numbers
would be refused.

## Same bytes on every machine

The numbers were found in double precision with numpy and its matrix library, whose last digits depend on the processor: it adds in another order and joins
products and sums in another way with AVX-512 than without. The head of a table says for every file which of the two it was ("a" or "d").

- `program/make.py` reads a table, chooses the way and writes the files;
- `program/streams.py` has the entries of a table, how 455 numbers become one packed number, and the text round the numbers;
- `program/plain.py` and `program/small_inverse.py` compute the numbers of a leaf with every single operation written out, in both ways: the same digits on
  every machine, without numpy;
- `program/core.py`, `program/leaves.py`, `program/table.py` do the same for many leaves at once with numpy, some three times as fast. They are used only
  where numpy and a processor with the instructions in question are there (made and tested with numpy 2.5.3). `make.py` computes two leaves of every file
  in both ways; if they differ, it says so and goes on without numpy. `WAY=plain` in the environment takes the plain way from the start.

## What was tested

All of the 450,916 files were written again out of these tables with the programs of this folder, and every one has the SHA-256 of the list of the
Lean sources. Both ways, with numpy and without, were compared on some of them, among them some with Python 3.14 and no numpy at all.

## Compiling

`lean --threads=1 -DElab.async=false -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`. While Lean compiles such a file it reads
only the files that it imports and starts no other program.
