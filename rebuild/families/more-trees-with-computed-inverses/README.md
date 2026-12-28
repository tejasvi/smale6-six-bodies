# More trees with computed inverses

    bash make.sh LC1W000M000_v3 OUT      writes OUT/LC1W000M000_v3.lean
    bash make.sh ALL OUT                 writes all 89,753 files

`program/lock_tree.c` writes the Lean files `LC1<slice>M<part>_v3`, `LC2<slice>M<part>_v3`, `LC1E<slice>M<part>_v6` and `LC2EW1<slice>M<part>_v6` from the 681 tables in `data/`, one table a slice. `make.sh` compiles it at the first call and reads nothing outside this folder. `MAP.tsv` counts the kinds. The folder `trees-with-computed-inverses` holds the other trees of this form; its program is an older edition of this one, which knows one more way to find n03 and n13. The files `Blk`, `All`, `Main` and `Chk` of the same slices are not written here; they are in the packs of texts. The theorems that use them are `H2bP2FinalV1` and `HAL1.FaceALFinalV1`.

## What such a file says

It states `ModOkP` (with the endings `ER`, `EW` and the like in the files `_v6`) for one part of a tree, for instance `ModOkP BLK MBOX0 MSK0 MD0`. In plain words: a box in six real coordinates is halved again and again until, on every piece, a test in whole numbers answers yes; the statement says that the pieces are those of the tree and that every test answers yes. A test shows that the piece holds no solution of the equations (letters o n m x q Z), or only solutions with real W3 (letters L K R P S). The files `Main` conclude from all parts of a slice that every solution in its window has real W2 and W3. The six coordinates are x2, t, the real and the imaginary part of rt, and those of v02. A slice is one block of these coordinates.

## The tables

Plain text, packed with zstd (`--long=27`), one line for each of these:

    slice NAME                     the first part of the names of the files
    words _v3 A B C                the edition and the three names of the test, as they stand in the files
    block 5 numbers                centre of the square of v02 (2 numbers), centre of the square of n03 (2), its radius, all times 2^56
    roots closed | large           how n03 and n13 are found: in closed form, or as the large root of a quadratic equation
    root 12 numbers                the box of the whole slice: centre and radius of the six coordinates, times 2^56
    top TREE                       the upper part of the tree; every 9 is one part, that is one file
    t N TREE TREE,TREE,..          part N: its tree, every 9 is one shard; then the tree of every shard
    w N WORD WORD ..               part N: one word for every leaf x, X, Z
    c N GAP+D GAP-D ..             part N: corrections; GAP numbers are as computed, then one is too small by D (+) or too large (-); no D means 1

A tree is written from its root down: a digit 0 to 5 halves the box in that coordinate, lower half first; a letter is a piece that is not halved, and names its test.

## What is computed again

The letters L, K, R, S and P carry a left inverse of a matrix, rounded at 2^-40, and positive weights, rounded at 2^-30: 78 to 105 numbers each, most of the text. The matrix follows from the piece, so the program computes both again. The letters x and Z carry five or six whole weights; they are a corner of a small linear program over the same enclosures or, in two thirds of all cases, one of four least squares solutions, and the table holds its number. The head of `program/lock_tree.c` says how.

The first computation used a library whose last digits depend on the processor. This program uses only `+ - * /`, square root and rounding of double numbers in a fixed order, so it gives the same digits everywhere, and the tables hold what is different: one number in ten, most of them in nearly singular matrices.

None of this enters the proof: Lean tests the numbers of every piece in whole-number arithmetic, whoever made them.

## Versions, time, options

A C compiler for a 64-bit machine (tried with gcc 15.2) and zstd. One file takes a fraction of a second, all of them together about five minutes of one processor. The output was the same from four settings of the compiler (`-O0`, two times `-O2`, `-O3` with AVX-512) and on processors of AMD and Intel. Lean 4.35.0, Mathlib at commit 56a005855ea1, `-j1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles these.

## What does not repeat to the byte

Nothing. All 89,753 files were written by this folder and compared with the list of the SHA-256 sums of the Lean sources, twice and by two hands: every one is the same.
