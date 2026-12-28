# Tubes of pairs of zeros

This folder writes 103,791 Lean files, all modules whose names begin with `HpH2TC` or `B21C`. They are used in input 35, below the theorem of the module `H2bP2FinalV1`.

## What the files say

The equations of a central configuration of four bodies with two parameters (x2, x3) have several hundred complex zeros. A tube is a neighbourhood of a zero that moves along with it over a box of parameters. The files of this folder treat 601 boxes in which an ordinary zero, found by a search, comes close to one of the explicit collinear zeros, which are known by a formula, or crosses it. They prove for each box the four facts of a valid tube (`HpG354L.TubeMasterV1.ValidTubeIS4`) for the two zeros together: the ordinary one lies in the tubes over the small boxes, the explicit one in a very thin tube of its own. The four facts are: the tube is closed; over each pair of parameters it holds only finitely many zeros; about each of its zeros over the box it holds a whole neighbourhood, so that no zero leaves it at its rim; and each of its zeros satisfies the predicate `KillPredRealWInScope`.

A box is cut into halves in x2 or in x3, again and again, until the tests hold on each small box. So one tree of boxes gives

| file | number | content |
|---|---|---|
| `<tube>.D<s>` | 32,572 | up to 200 small boxes. Each is one packed number: the box, a polynomial of order 3 for the zero, an approximate inverse of the derivative, two radii with seven scales, polynomials of order 2 for the explicit zero. The kernel computes that its test holds. |
| `<tube>.L` | 601 | the list of all small boxes of a tube, and that all tests hold |
| `<tube>.K<k>` | 67,054 | small parts of the tree, up to 16 small boxes each: they fill the part, and along each cut both sides fit together |
| `<tube>.S<j>` | 2,362 | large trees only: further knots of the tree, each with the test along its cut |
| `<tube>.Tree` | 601 | the top of the tree and the certificate for the whole box |
| `<tube>.Tube` | 601 | the theorem `tube_ok` |

## How to call it

```
bash make.sh HpH2TC.C9907r170g00.D000 OUT        # one file
bash make.sh --tube HpH2TC.C9907r170g00 OUT      # all files of one tube
```

A `D` file takes less than a second (a small box about one or two thousandths), another file of a small tube still less. For the largest tube, with 537,430 small boxes, a single file takes some seconds, because the whole table is read and the tree is built first; `--tube` does that only once. All files together are about 75 GB.

It needs Python 3.13 or later and nothing else: no further package, no particular processor, and it reads nothing outside this folder. An older Python 3 gives the same text, but about twenty times slower, because the operation `math.fma` is new in Python 3.13 and is replaced by exact fractions there. The program does the same by itself on a processor from before 2013 if the C library rounds this operation wrongly.

## The tables

`data/tubes/` holds for each tube a small text file (box, signs of the explicit zero, how many small boxes go into a file, on which kind of processor the numbers were found) and a table: the shape of the tree, and for each small box the zero at its centre, the two radii and the seven scales. It is an archive with one text file for each kind of number, in hexadecimal digits, one line for each small box where a box has several numbers (`arrays` in `program/make.py` reads it). Polynomials and inverse are not kept, because they are a function of the box and the zero; `program/leaf.py` computes them.

The zeros, radii and scales were found by a search (Newton steps, continued from box to box; scales from the power method; radii by trial). The search is not needed here and is not part of this folder: Lean checks every small box again, and wrong numbers would be refused.

A zero is kept as the texts give it, as a multiple of 2^-80. If one of its fourteen real parts is smaller than about 10^-8, this cuts away last digits which a few numbers of the inverse depend on. For such small boxes the table also names these numbers and what has to be added to them.

In 4,765 small boxes the ordinary zero crosses the explicit one. There a certificate holds 28 further numbers, two vectors found by a least squares fit over the box. The tables of the 192 tubes with such boxes keep them as they are (`cross`, in decimal digits).

## Same bytes on every machine

The polynomials and the inverse were found in double precision with numpy and its library OpenBLAS. The last digits of such numbers depend on the processor and on the version of the library, because it adds in another order and joins products and sums in another way on processors with AVX-512 than on those without. `program/series.py`, `program/small_inverse.py` and `program/fit.py` therefore write out every single operation as the library made it (numpy 2.5.3 with OpenBLAS 0.3.34), in both ways, and the head of each table says which of the two its tube needs: 205 tubes the way with AVX-512, 396 the other. So the text does not depend on the machine.

All 103,791 files were written with this program from these tables, with Python 3.13 on a processor of the AMD Zen 4 family, and all have the SHA-256 of the published list. Of the 6,442,730 small boxes 188,412 needed the additions from the tables.

## Compiling

`lean --threads=1 -DElab.async=false -o <file>.olean <file>.lean`, with the files that it imports on `LEAN_PATH`: first the `D` files, then `L`, the `K` files, the `S` files, `Tree` and `Tube`. While Lean compiles such a file it reads only the files that it imports and starts no other program.

In our records of 687 such compiles on one processor a `D` file took 19 minutes on average and 45 at most, a `K` file 51 seconds, a `Tree` file 31 seconds and at most 3 minutes, `L` and `Tube` less than 12 seconds. All stayed below 8 GB of memory. The `Tree` files of the largest tubes are not among these records and take longer.

## Names inside the texts

The head comment of each `S` file begins with the name of the program that first wrote it. It has no other meaning. It stays because Lean keeps such a comment inside the compiled file.
