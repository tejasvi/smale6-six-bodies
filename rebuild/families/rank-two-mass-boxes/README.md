# Boxes of masses without a core of rank two, first set

This folder writes 154,459 Lean files, all modules whose names begin with `DG16`, `DG17`, .. `DG31`. They are used in input 33, below the theorem file `D3ASM1.LastThmR23`. The sister folder `rank-two-mass-boxes-second-set` writes the packages `SH00` to `SH31` and `BWRH11` out of trees of the same kind.

There are no tables of trees in this folder. The trees are found again by the programs that found them first: `data/roots.tsv` has one line for each of the 1,016 trees, and the C sources of the search are in `program/search`.

## What the files say

The files speak of a **core**: four bodies with positive masses `m4` and complex data `Z`, `W`, `P`, beside two more bodies with the masses `m0`, `m5` (`NkData` with the conditions `NkCore`, library file `GBC127A1.BoxKillFV1`). A core of rank 2 has a normal form (`ZetaCL1.Rank2Chart2`): after a complex affine map body 0 stands at 0 and body 1 at 1, and each of the six pairs has a sign. The masses `m4` are sorted and divided by the largest one; so a box of masses is a box in three numbers `mu0 <= mu1 <= mu2 <= 1`. There are 32 classes (`SigOK c`): one sign for each of the six pairs of bodies, up to a common sign, so the first one is taken as +. Here the classes 16 to 31 are treated. The end result of a package `DG<c>` is a statement of the form: **no rank-2 core of class c has its sorted masses in this region**.

To show it, the lightest body is put at 0 and another one at 1 (three ways, the charts 0, 1, 2), and the other two stand at complex numbers `w` and `v`; in one of the three charts both lie in the unit disc. A **block** is a box in seven real numbers: the three masses and the real and imaginary parts of `w` and `v`. All ends are integers in units of 2^-64, and 2 is added to the four coordinates, so that everything is positive. For one box of masses there are six **root trees**: three charts, and `Re w` in [-1, 0] or in [0, 1]; `Im w` runs through [0, 1] (complex conjugation gives the other half), the two parts of `v` through [-1, 1].

A tree halves its block, always one of the seven sides at the integer in the middle, until each block that is left passes one of a few tests. The tree is written as one long number (three bits for a cut, more bits for the test at the end of a branch), and a check function in Lean reads this number from the lowest bit on, cuts the block as it says and computes each test in integers.

| file | number | content |
|---|---|---|
| `DG<c>.L.<box>.T<t>P<n>`, `DG<c>.L.<box>.P<n>` | 148,883 | pieces of a tree, up to 1,000 end blocks each: one theorem a piece, the check function gives 1 (`by decide +kernel`) |
| `DG<c>.E.<box>.T<t>C<k>` | 4,495 | for large trees: the statement for one part of the tree, joined from its pieces (theorem `c`) |
| `DG<c>.E.<box>.T<t>` | 864 | the statement for one root tree (theorem `root`) |
| `DG<c>.E.<box>` | 167 | the statement for the box of masses (theorem `direct`) |
| `DG<c>.C.<region>` | 50 | the statement for a whole region of masses, joined from boxes by real cuts (theorem `final`) |

A letter behind the number of a tree (`T3b`, `T5w`) marks a second search of the same root tree. Names of boxes: `He4_3_e2_1_e1_0` is `mu0` in (2^-4, 2^-3], `mu1` in (2^-2, 2^-1], `mu2` in (2^-1, 2^0]; `z4` in place of a pair means from 0 to 2^-4; the first letter `M` marks 23 boxes beside the first set.

## How to call it

```
bash make.sh DG27.L.Hz4_e2_1_e2_1.T2P0 OUT     # one tree: all files that come out of it
bash make.sh DG16.E.He1_0_e1_0_e1_0 OUT        # a file about a whole box or a region: at once, no search
bash make_many.sh NAMES OUT 64                 # all files of a list, one module name a line, 64 searches at the same time
bash make.sh --all OUT 64                      # all files, 7.1 GB
bash make.sh --check SUMS 64                   # all files in memory, held against a list "module TAB SHA-256"
python3 program/trees.py --list                # the units: what one search gives
```

It needs Python 3.8 or later without further packages, gcc and g++ (14 or later) for a processor with AVX2 and FMA, and GMP with its C++ header `gmpxx.h` (the programs are linked with the static libraries of C, C++ and GMP where they are there, else with the shared ones). On Debian or Ubuntu these are the packages `gcc`, `g++` and `libgmp-dev`. Nothing is read outside this folder. `make.sh` compiles the programs that it needs into a temporary folder each time (some seconds); with `SEARCH_PROGRAMS=DIR` in the environment it takes them from `DIR`, where `bash program/search/build.sh DIR` has put them.

One call for one file of a tree writes all files of that tree (up to 3,199). For the packages `DG18`, `DG22`, `DG29`, `DG30` and the boxes `M..` the pieces are numbered through the six root trees of a box, so one call searches all six.

**More than one file:** use `make_many.sh` with a list, or `--all`. A call of `make.sh` always searches the whole tree, also when another call has just done so; in one call for a list each tree is searched once. LANES can be left out, then it is the number of processors; a lane needs up to 0.4 GB of memory. Calls side by side into the same folder OUT do not disturb each other, every file is renamed into its place when it is whole.

**End code:** 0 = everything is as published; 3 = a search gave another tree than the published one, or with `--check` a text has another sum than the list says; 1 = something could not be made, a line says what.

## Time

The search looks at 500 to 6,000 end blocks a second on one processor of a busy machine, the later versions of the program at fewer than the first ones. The trees have from 360 up to 12.9 million end blocks, 692 million together. Most take seconds to some minutes, 464 of the 1,016 less than a minute, the largest 75 minutes. All trees together took 86 hours of one processor. Writing the files of a tree takes seconds.

## Same bytes

All 154,459 files were made by this folder alone, every tree by a new search, on a plain Debian 13 without network (gcc 14.2.0, glibc 2.41, Python 3.13.5), in one call of `make_many.sh`. The SHA-256 of every written file was compared with `data/sums.tsv.zst`: all are the same. On an ordinary Ubuntu 26.04 (gcc 15.2.0, glibc 2.43), where `build.sh` compiles the C and C++ sources, all object files came out byte for byte as on our machine, and 10 small trees, searched there as a sample, gave the same files.

**Neutral head.** The heads of the files that we compiled also name the maker and the folder where the program stood (`.. (NAME, 2026-12-23; generated by FOLDER/gen_h_v7.py ..`). These words are left out here, nothing else is changed, and the number of lines is the same. Because of this the texts have other SHA-256 sums than the list, and the compiled files as well, because Lean stores the head; all names, statements and proofs are the same. With the left-out words put back, all 154,459 texts have the sum of the list. `data/sums.tsv.zst` holds the sums of the texts as this folder writes them (`make.sh --check` takes this file unpacked).

What the result depends on: the search computes in floating point, and which cut it takes next can depend on the last digit. The programs were compiled by gcc 15.2.0 with `-O3 -march=x86-64-v3`. Two things could change the digits on another machine, and the folder takes care of both. (1) Another version of gcc may fuse other multiplications with an addition: `program/search/asm` holds the output of gcc 15.2.0 for the sources (`gcc -S`), and `build.sh` uses it when your gcc is another version. The tests that use GMP (`hs_v1.cpp`, `mp_v1.cpp` and the first half of `nx_v1.cpp`) compute in whole numbers; they are always compiled from the source, and their results do not depend on the compiler. (2) `hypot`, `cabs` and complex multiplication and division come from libraries that are built with or without fused operations, and we saw that this can change a tree. The folder brings its own (`fixed_digits.c` with `same_digits.c` and `complex_steps.c`, written for this release from published formulas). They were compared bit by bit with the libraries that were used when the trees were found first (glibc 2.43 and gcc 15.2.0, both in the build of Ubuntu 26.04 for x86-64-v3 processors; the usual build of the same versions rounds some of these functions in another way): no difference in a thousand million calls of each function, 12 million of them taken out of real searches. Only quotients with a divisor at the very ends of the range of numbers can differ; the searches do not come near them. Linked with another C library (glibc 2.41 in place of 2.43), all 101 trees that we tried came out the same. We also made the programs with gcc 14.3.0 and with an early gcc 16, once in this way and once from the C and C++ sources alone, and searched 65 small trees of all versions with each of the four: all came out the same. Should a tree come out differently on your machine all the same, then its files hold other numbers, and there may be more or fewer of them; Lean still checks every block, and the statements of the root trees, boxes and regions stay the same. `trees.py` compares each tree with the SHA-256 in `data/roots.tsv`; when it is another one, the files are written all the same, a line says which tree it is, and the end code is 3.

## Where the trees come from

`program/search` holds six versions of one search program (`pd_v19.c` to `pd_v29.c`), as they were used one after the other; `data/roots.tsv` says which version and which setting (`age`) gave the smallest tree for a root. Each version takes a class and a box of masses, goes through the blocks with a stack, tries the tests on the block and, if none passes, halves the side that brings one of the tests closest to passing. Some tests are repeated in exact integer arithmetic before an end block is written. `conv24_26_v2.c` rewrites one kind of end block of the two oldest versions in a newer form. A wrong tree would do no harm: Lean checks every block again.

## Compiling

Every file was compiled with `lean --threads=1 -DElab.async=false`. Lean reads only the files that are imported: the check function (`ScWalk.LeafV6`, `Kap8L1.DNWalkG4` or `PairForm1.DirN.WalkV1`) for the pieces, its theorem (`ScWalk.SndV7`, `Kap8L1.DNSndG5` or `PairForm1.DirN.SndV7`) and the pieces for the other files. No other program is started. The packages took 735 processor hours in the kernel together. A file takes about 17 seconds on one processor on average, the last files `DG<c>.C.H1` need up to 15 GB of memory (one of them with `--memory=64000`).
