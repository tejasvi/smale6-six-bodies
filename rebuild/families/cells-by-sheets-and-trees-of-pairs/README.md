# Cells by sheets, and trees of pairs

This folder writes 19,044 Lean files: all modules whose names begin with `HpH1bP.` (8,332) or `HpH1bR.` (10,712). They are used in input 35, below the theorem of the module `GBC127B1.HpPkg1FinalV2`.

## What the files say

The equations of a central configuration of four bodies are seven equations for seven complex numbers, with two real parameters (x, y). They have several hundred complex zeros, and each zero moves with the parameters. A tube is a set that holds a zero while it moves over a box of parameters. The files of this folder prove, for 34 boxes (cells), that given sets are valid tubes. "Valid" is the definition `HpG354L.TubeMasterV1.ValidTubeIS4`: the set is closed; over each pair of parameters it holds only finitely many zeros; about each of its zeros over the box it holds a whole neighbourhood, seen from the box; and each of its zeros satisfies the predicate `KillPredRealWInScope`.

A box is halved in x or in y, again and again, until a test holds on each small box. The numbers of a small box (a leaf) are packed into one whole number: its box, a polynomial of order 3 for the zero, an approximate inverse of the derivative, two radii with seven scales. Lean's kernel computes the tests.

**Cells**, `HpH1bP.C<n>`

| file | number | content |
|---|---|---|
| `S<k>` | 3,296 | up to 600 leaves of the sheets (one sheet follows one zero over the whole cell); the kernel computes that the test `tileOk` holds for each |
| `L` | 34 | the list of all leaves of a cell, and that all tests hold |
| `T<k>` | 406 | the trees of the sheets; the kernel computes `ptreeOk` for each: the leaves fill the cell, and along every cut both sides fit together |
| `Cell` | 34 | the sheets of a cell put together (`cell`, a `MixCell`) |
| `F<k>` | 977 | leaves in which two zeros meet (a fold), with the test of the fold certificate |
| `QF<a>_<b>` | 22 | the list of the fold leaves that belong to the zeros a and b |
| `Q<a>_<b>..` | 3,527 | one tree over the cell for the two zeros a and b together: fold leaves where they meet, two ordinary leaves elsewhere. The parts with a number behind them hold small trees and the tests along the cuts; `Q<a>_<b>` itself ends in the theorem `valid`: the tree gives a valid tube |
| `Node` | 17 | the cell together with these further tubes |
| `HpH1bP.E.C<m>_C<n>` | 12 | the step from one cell to the next at a common point of both: a zero there that lies in the tubes of the first cell lies in those of the second |
| `QRefsV1` | 7 | a small lemma on trees |

**Trees of pairs**, `HpH1bR.C<n>R<r>` (32 trees). They treat an ordinary zero that comes close to an explicit collinear zero, or crosses it. The ordinary one lies in the leaves, the explicit one in a very thin tube of its own.

| file | number | content |
|---|---|---|
| `D<k>` | 5,556 | up to 400 leaves, each with polynomials of order 2 for the explicit zero as well; the kernel computes that the test `leafOk` holds for each |
| `L` | 32 | the list of all leaves of a tree, and that all tests hold |
| `K<k>` | 4,540 | small parts of the tree, with `ptreeOk` |
| `Tree`, `TD`, `SP<k>`, `TS<k>` | 582 | the rest of the tree up to its top and the theorem `cert_ok`: the whole certificate holds on the box. In six large trees this part is cut into several files |
| `HpH1bR.C1976S37ExtV1`, `..TunV1` | 2 | small boxes about four zeros at one point lie in the tubes of four of the trees |

## How to call it

```
bash make.sh HpH1bR.C6230R53.D027 OUT          # one file
bash make.sh --part HpH1bR.C6230R53 OUT        # all files of one tree or one cell
bash make.sh --list                            # all names
```

Plain Python 3 is enough (`PYTHON=...` names another one), no numpy and no other package; nothing outside this folder is read. A `D` or `S` file takes two to four seconds, a stored file up to a few seconds, because the pack of its cell is opened. All files together are 45 GB. Python 3.13 or newer has a product fused with a sum (`math.fma`), which is needed all the time; with an older Python, or where the C library is found to round it wrongly (some very old processors), exact fractions take its place: the result is the same, but it takes about twelve times as long.

## The tables

* `data/pairs/`, one table a tree, and `data/sheets/`, one table a cell: for each leaf its box (as a step from the box before), the last digits of the zero at its centre, the two radii, the scales where they are not simply the absolute values of the zero, and, for some leaves, single numbers with what has to be added to them. The zero itself is found again by Newton's method from the leaf before. Polynomials and inverse are not kept, because they are a function of the box and the zero; `program/pair_leaf.py` (trees) and `program/sheets.py` (cells) compute them.
* `data/texts/`: the other 10,192 files as they are, in packs.

The zeros, radii and scales were found by a search. The search is not needed here and is not part of this folder: Lean checks every leaf again, and wrong numbers would be refused.

A zero that is its own mirror image has parts that are 0 except for rounding noise. The texts cut them at 2^-80, and a few numbers of the inverse depend on what was cut away. For such leaves the tables hold more: some hidden digits, or the corrections named above.

## The same bytes on every machine

The numbers were first made with numpy, and their last digits depended on the processor and on the version of the matrix library: 2,053 of the `S` files were made with AVX-512, all others without. Here every step of that library is written out in single operations in double precision (`program/small_inverse.py`: inverse and product of small matrices; `program/fit.py`: least squares on 25 fixed points), in both ways. The table says for each file which way it needs. So every machine with ordinary double precision gives the same digits.

We made all 19,044 files with this folder, on Debian 13 with its own Python 3.13.5 and no other package, and compared their SHA-256 with the published list: all are the same. That took six hours of one processor for the 8,852 files `D` and `S` (3,942,539 leaves). Then 300 files by lot, each by one call of `make.sh`: all the same, two seconds in the middle, six at most.

## Compiling

`lean --threads=1 -DElab.async=false -o <file>.olean <file>.lean` for `HpH1bR`, `lean --threads=1 -o ..` for `HpH1bP`, with the files that a text imports on `LEAN_PATH`: first `D` and `S`, then `L`, then the trees. While Lean compiles such a file it reads only the files that it imports and starts no other program.

In our records of 2,767 such compiles on one processor a `D` file took 50 minutes on average and 73 at most, an `S` file 64 and 72, an `F` file 24 and 28, a `K` file 4 and 6, a part of a `Q` tree 9 and 28. The top of a large tree (`Tree`, `Q<a>_<b>`) took up to 3.4 hours and 18 GB of memory; all other files stayed below 9 GB.

## Names inside the texts

The head comments of some stored files name the programs and the makers that first wrote them. These short names have no other meaning. They stay because Lean keeps such a comment inside the compiled file.
