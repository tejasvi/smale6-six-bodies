# Trees and certificates over the cells of the face cover

These files belong to one part of the proof: over a small box of the parameters (a cell) every branch of zeros of the equations is followed, and separated from the others.
The families are `WDL1.F`, `WDL1.Q97b` and `WT1L.FQ`. For one branch over one cell there are six kinds of files:

| kind | what the file holds |
|---|---|
| `CB` | the box of the cell, six whole numbers |
| `RS` | five rectangles of the complex plane; the quantities of the branch that the chart names stay in them, which separates it from the other branches |
| `LK` | Krawczyk certificates of the leaves: 642 whole numbers each, packed into one number, and the theorem that the test passes |
| `L` | for every leaf: its box lies inside the box of its certificate, the conditions on the branch and on the denominators hold, and five quantities of the zero lie in the five rectangles |
| `Rt` | the tree of boxes over the cell, and the theorem `root` |
| `Kt` | for every leaf of the same tree a sign test that rules the branch out there, or its number in the list of leaves left over |

`make.sh` writes each of them again byte for byte from the tables in `data/`: 185,793 files that the proof loads, and 4.6 million more over which other files of the proof were put together.

Trees with thousands of leaves stand in many files (`WT1L.FQ.RtD`, `RtP0`, `RtP1`, .. and `KtD`, `KtP0`, ..): the definitions, some subtrees in each part, and `Rt`, `Kt` as the
frame that puts them together. The program writes these parts too.

## How to call it

    bash make.sh WT1L.FQ.Rt.c325_k2_186_daf91f5f OUT        one file
    bash make.sh -l LIST OUT                                 the files of a list
    bash make.sh -p 0 1 2 OUT                                all files of parts 0, 1, 2 of the table (there are 256 parts)
    bash make.sh -p 7:0/20 OUT                               the first of twenty pieces of part 7, to share the work among processors

It needs python 3.12 or newer with numpy 2.5.3, sympy 1.14.0 and mpmath 1.3.0, a C and C++ compiler for x86-64 with GMP and libquadmath, and zstd.
The first call compiles three small programs and a small library into the temporary directory. A tree with its check files takes a second or less. A certificate of the letters H, S, M takes about
1/40 second, one of the letter C 1/500 second; a file has up to 64 of them. All files together take some 530 hours of one processor (measured).

## What the tables hold, and what is computed

* `data/roots/<part>.tsv.zst`: one line for one branch over one cell. It holds the tree with its cuts, the rectangles, the names of the files, and for the certificates only a rough start.
  `program/rows.py` explains the fields.
* The boxes of the leaves follow from the tree and the box of the cell (`program/boxes.py`, whole-number arithmetic).
* The certificates are computed again. There are two programs, because the files were made by two searches:
  * `certificate.py` (letters H, S, M): centre by Newton's method with 40 digits, slope and inverse in double precision, radii with whole numbers. `zero.cpp` does the first step with 113-bit numbers and
    says when these do not settle a last digit; then the 40 digits are taken. Files with the letter M were put together from the work of two processors, the table names the form for every certificate.
  * `facecert.cpp` (letter C): the same quantities with 64-bit mantissas and a fixed order of operations; the table holds small corrections in units of the last place.
* `data/texts/<part>.jsonl.zst`: 2,927 files that follow no rule of the others; their texts stand there as they are.
* `data/cells.tsv`: boxes of the cells. `data/charts/`, `data/graphs/`: the equations of the charts, as text and as graphs. `data/charts.tsv`: two exponents of each chart.

## Which processor

None in particular: the texts come out the same on x86-64 processors of AMD and Intel, with and without AVX-512, and no setting is needed.
The certificates with the letters H and S were found with numpy, whose library takes the steps of an inverse and of a product of small matrices in another order on processors with AVX-512 (S) than on
those without (H). `program/linear.c` takes these steps one by one, in the order that the table names. `facecert.cpp` works with a fixed order of operations and 64-bit mantissas; the one function
of the C library that AMD and Intel processors round differently, the power of a long number, stands there as the exact power with a list of 276 bounds at which our machines had the neighbouring number.
All files were written on AMD processors with AVX-512. Tried besides: 3,739 files with the letters H and S on an AMD processor with AVX-512 switched off in numpy and its library; 736
certificate files on an Intel processor, and 920 files of all kinds there with AVX-512 switched off; 60 on a bare Debian 13 (Python 3.13.5, gcc 14.2): all the same.

## While Lean compiles such a file

It reads no data files and starts no programs.

## State of the comparison

All 4,884,031 files of these families were written by this program from these tables and compared with the list of SHA-256 sums: all the same. Among them are the 185,793 files that the proof loads and the
32,738 parts of large trees that it loads too. 2,927 of the files, 1,356 among those that the proof loads, are stored texts that the program only hands out; the other 4,881,104 are computed.
