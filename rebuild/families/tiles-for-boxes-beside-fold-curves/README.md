# Tiles for boxes beside fold curves

33,150 Lean files `K4P2F.<piece>.S<n>`, 593 pieces, 19,541,248 tiles. A file holds a list `D` of at most 600 whole numbers and the theorem

    ok : D.all (tileOk false) = true        (22,554 files)
    ok : D.all (tileOk true) = true         (10,596 files)

Every number of `D` is a packed certificate, a tile: one small box of the two parameters x2, x3, a tube round one solution of seven equations over this box, and what is needed to check it. `tileOk` unpacks the number into 455 whole numbers in the unit 2^-80 and runs the test `checkTileHybR3`; with `true` also `checkD0D1Nz`.

What follows from a passed tile is proved once for all tiles, in library files of this release:

* over every point of the box the seven equations have exactly one solution in the tube (`krawczyk_exists_unique_hyb` in `HpureTM5KrawSound_v2`; `tile_zero_exists` in `HpG354L.QMixV1`);
* every solution in the tile satisfies `KillPredRealWInScope` (`checkTileHybR3_sound_KillPredRealWInScope` in `HpureTM5R3Bridge_v2`). This says of the unknowns W2, W3 and of the masses M2, M3 that belong to the solution: W2 = x2 and W3 = x3; or W2 = -x2 and W3 = -x3; or W2 and W3 are both real; or M2 or M3 is not real, or is negative, or 2 x2 < M3 (x3 - x2); or no solution of the problem in the range considered belongs to it;
* with `checkD0D1Nz` two quantities d0, d1 of the equations do not vanish on the tube, and the mirror image of the tile may be used as well: one tile then serves for both solutions of a pair of mirror images.

The boxes lie beside curves on which two solutions meet; the boxes on the curves are the files `K4P2F.<piece>.F<n>` (folder certificates-for-boxes-on-fold-curves). `K4P2F.<piece>.L` collects the files `S<n>` of a piece.

## What the program does

    bash make.sh MODULE OUT        one file, at OUT/<its path>.lean
    bash make.sh all OUT [N]       all files, N at a time (about 190 GB of text)
    bash make.sh sums OUT [N]      no texts, only their SHA-256, in OUT/sums.txt

As text a tile has some 9,500 digits. All of them follow from the box and from the solution at its centre, so the table keeps little more than these two. For one tile the program

* takes a start value for the solution out of the polynomials of a tile before it, and finds the exact solution by Newton steps in numbers of two doubles; the table holds the difference of the stored solution to it, in units of the last place;
* computes the inverse of the 7 x 7 derivative, the solution as polynomials of degree 3 in the two parameters, and the slopes of the inverse (`program/tile.h`);
* computes the seven weights of the test: the sizes of the seven unknowns, or, where the test fails with these, the positive eigenvector of the matrix of the test, first kept between 0.35 and 2.8 times the sizes, then as it is;
* finds the two radii in exact whole numbers, by the same test that Lean runs (`program/whole.h`): the widest tube of a short list that passes;
* packs the 455 numbers into one.

The tiles were first computed in ordinary floating point numbers, so their last digits carry the rounding of that computation. It was done with numpy, whose matrix library takes the steps in one of two orders, on newer and on older processors, and for some pieces the derivative was computed in extended precision. `program/tile.h` writes these four ways out step by step, with every fused operation (one rounding for a product and a sum) named. Numbers below 2^-27 had lost some bits when they were stored; where that changes a last digit, the table holds the correction.

The program uses plain double operations in a fixed order (`-ffp-contract=off`), square roots, whole numbers, and no function of a mathematical library, so the result does not depend on the machine. Where a processor has no extended precision, `Soft80` in `tile.h` takes its place, with the same digits.

## The table

`data/blocks_00.zst` to `data/blocks_08.zst` (388 MB, 19.9 bytes a tile) and `data/index.tsv` (module, form of the text, number of tiles, data file, place and length in the unpacked data file). A block is one file: a stream of bits with adaptive probabilities (a range coder); `program/codec.h` writes and reads it through the same function. `program/make_block.cpp` shows how a block is made out of a text; it reads the block back and compares it with the text.

`sums.tsv.xz` holds the SHA-256 of all 33,150 texts.

## Versions, time, repetition

* A C++17 compiler with 128-bit integers (g++ 15.2 was used) and zstd; no other library. Lean 4.35.0 for the files themselves, with `--threads=1`.
* One file takes about 0.3 seconds, after some 5 seconds for compiling the program once; all files take about 5 hours on one processor.
* Every file repeats to the byte: all 33,150 texts were computed from this table and compared with the texts that were compiled; every SHA-256 is the same.
* `samples/` holds one short file of each of the four forms of the text (with or without `import K4P2S.FastChkV1`, a faster way to run the same test; `tileOk false` or `tileOk true`). One file, `K4P2F.C8371R26x121xM08r.S3`, has one more line at its end, `#print axioms`.

## What Lean reads while it compiles such a file

Nothing but the imported modules: `HpG354L.PackV3`, and `K4P2S.FastChkV1` in 13,477 files. They are library files of this release. `make.sh` reads nothing from outside this folder.
