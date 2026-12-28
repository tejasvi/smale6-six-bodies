# Boxes of masses without a core of rank two, second set

This folder writes 290,756 Lean files: all modules whose names begin with `SH` and two digits (252,776 files, 22 of the classes 0 to 31), the 1,435 modules of the packages `SH05R`, `SH10R`, `SH17R`, `SH21R`, `SH25R`, `SH26R`, and the package `BWRH11` (class 11, 36,545 files). They are used in input 33, below the theorem file `D3ASM1.LastThmR23`. The sister folder `rank-two-mass-boxes` does the same for the packages `DG16` to `DG31`; its README says what the statements mean and how a tree of blocks is written as a number.

There are no tables of trees in this folder. The trees are found again by the programs that found them first: `data/roots.tsv` has one line for each of the 3,054 searched trees of `SH..` and `data/roots11.tsv` one for each of the 208 of `BWRH11`, and the C sources of the search are in `program/search`.

## What the files say

For a class c of signs and a box of masses: **no rank-2 core of class c has its sorted masses in this box.** A name `SH07.m4xm3_m2xm1_m1x0.T5` is the class (7), the box of masses (`mu0` in (2^-4, 2^-3], `mu1` in (2^-2, 2^-1], `mu2` in (2^-1, 2^0]; `m99` means from 0) and the root tree (0 to 5).

| file | number | content |
|---|---|---|
| `SH<c>.<box>.T<t>..P<n>`, `..M<n>` | 242,626 | pieces of a tree: one theorem a piece, the check function gives 1 (`by decide +kernel`); `M` holds the pieces with one kind of test |
| `SH<c>R.<box>.T<t>.P<n>` | 1,435 | the same with the next version of the check function |
| `SH<c>.<box>.T<t>..C<k>` | 6,552 | for large trees: the statement for one part of the tree |
| `SH<c>.<box>.T<t>..End` | 3,207 | the statement for one tree (theorem `root`) |
| `SH<c>.<box>.Box` | 352 | the statement for the box of masses (theorem `direct`) |
| `SH<c>.C.H1`, `.H2`, `.H3` | 39 | the statement for a whole region of masses (theorem `final`) |

`BWRH11` has the same kinds of files with other names: `BWRH11.L.<box>.T<t>.P<n>` (pieces), `BWRH11.E.<box>.T<t>C<k>` (parts), `BWRH11.E.<box>.T<t>` (root trees), `BWRH11.E.<box>` (boxes), `BWRH11.C.H1` to `.H3` (regions); its boxes are written as in the sister folder.

Behind the number of a root tree of `SH..` there can be

* `e0` to `e7`, also several times: the box of masses was cut into eight (each mass halved), and this is the tree of one eighth. The file `End` of the whole joins the eight;
* a letter `o` or `n`: another search of the same root tree; the file `T<t>.End` then only cites it.

Three `End` files cite a theorem of another package, where a tile was proved in another way: `SH07.m99xm4_m3xm2_m1x0.T5`, `SH12.m99xm4_m3xm2_m1x0.T5e4` and `.T5e6`.

## How to call it

```
bash make.sh SH05.m99xm4_m2xm1_m2xm1.T0.P0 OUT   # one tree: all files that come out of it
bash make.sh SH05.m1x0_m1x0_m1x0.Box OUT         # a file about a whole box, a region, or eight tiles: at once, no search
bash make_many.sh NAMES OUT 64                   # all files of a list, one module name a line, 64 searches at the same time
bash make.sh --all OUT 64                        # all 290,756 files, about 24 GB
bash make.sh --check SUMS 64                     # all files in memory, held against a list "module TAB SHA-256"
python3 program/trees.py --list                  # the units: what one search gives
```

It needs Python 3.8 or later without further packages, gcc and g++ (14 or later) for a processor with AVX2 and FMA, and GMP with its C++ header `gmpxx.h` (the programs are linked with the static libraries of C, C++ and GMP where they are there, else with the shared ones). On Debian or Ubuntu these are the packages `gcc`, `g++` and `libgmp-dev`. Nothing is read outside this folder. `make.sh` compiles the programs that it needs into a temporary folder each time (some seconds); with `SEARCH_PROGRAMS=DIR` in the environment it takes them from `DIR`, where `bash program/search/build.sh DIR` has put them. One call for one file of a tree writes all files of that tree (up to 6,765).

**More than one file:** use `make_many.sh` with a list, or `--all`. A call of `make.sh` always searches the whole tree, also when another call has just done so; in one call for a list each tree is searched once. LANES can be left out, then it is the number of processors; a lane needs up to 0.6 GB of memory. Calls side by side into the same folder OUT do not disturb each other, every file is renamed into its place when it is whole.

**End code:** 0 = everything is as published; 3 = a search gave another tree than the published one, or with `--check` a text has another sum than the list says; 1 = something could not be made, a line says what.

## Time

The search looks at 500 to 6,000 end blocks a second on one processor of a busy machine, the later versions of the program at fewer than the first ones. The trees have from a single one up to 13 million end blocks, 2,283 million together. Most take seconds to some minutes, the largest more than an hour. Writing the files of a tree takes seconds.

## Same bytes

All 290,756 files were made by this folder alone, every tree by a new search, on a plain Debian 13 without network (gcc 14.2.0, glibc 2.41, Python 3.13.5), in one call of `make_many.sh`. The SHA-256 of every written file was compared with `data/sums.tsv.zst`: all are the same. On an ordinary Ubuntu 26.04 (gcc 15.2.0, glibc 2.43), where `build.sh` compiles the C and C++ sources, all object files came out byte for byte as on our machine, and 25 small trees, searched there as a sample, gave the same files. `data/roots.tsv` and `data/roots11.tsv` hold the SHA-256 of every tree.

**Neutral head.** This concerns the files of `BWRH11` and the 39 files `SH<c>.C.H<n>`: their heads named the maker and the folder of the program (`.. (NAME, 2026-12-23; generated by FOLDER/gen_h_v5t.py ..`). These words are left out here, nothing else is changed, and the number of lines is the same. With them put back these texts have the sums of the published list. The other 254,172 files have the published sums as they are. `data/sums.tsv.zst` holds the sums of all texts as this folder writes them (`make.sh --check` takes this file unpacked).

What the result depends on: the search computes in floating point, and which cut it takes next can depend on the last digit. The programs were compiled by gcc 15.2.0 with `-O3 -march=x86-64-v3`. Two things could change the digits on another machine, and the folder takes care of both. (1) Another version of gcc may fuse other multiplications with an addition: `program/search/asm` holds the output of gcc 15.2.0 for the sources (`gcc -S`), and `build.sh` uses it when your gcc is another version. The tests that use GMP (`hs_v1.cpp`, `mp_v1.cpp` and the first half of `nx_v1.cpp`) compute in whole numbers; they are always compiled from the source, and their results do not depend on the compiler. (2) `hypot`, `cabs` and complex multiplication and division come from libraries that are built with or without fused operations, and we saw that this can change a tree. The folder brings its own (`fixed_digits.c` with `same_digits.c` and `complex_steps.c`, written for this release from published formulas). They were compared bit by bit with the libraries that were used when the trees were found first (glibc 2.43 and gcc 15.2.0, both in the build of Ubuntu 26.04 for x86-64-v3 processors; the usual build of the same versions rounds some of these functions in another way): no difference in a thousand million calls of each function, 12 million of them taken out of real searches. Only quotients with a divisor at the very ends of the range of numbers can differ; the searches do not come near them. Linked with the libraries of another Linux (Debian 13 with glibc 2.41, in place of glibc 2.43), 65 small trees of all versions came out the same. We also made the programs with gcc 14.3.0 and with an early gcc 16, once in this way and once from the C and C++ sources alone, and searched 65 small trees of all versions with each of the four: all came out the same. Should a tree come out differently on your machine all the same, then its files hold other numbers, and there may be more or fewer of them; Lean still checks every block, and the statements of the root trees, boxes and regions stay the same. `trees.py` compares each tree with the SHA-256 in `data/roots.tsv` or `data/roots11.tsv`; when it is another one, the files are written all the same, a line says which tree it is, and the end code is 3.

## Where the trees come from

`program/search` holds six versions of one search program (`pd_v19.c` to `pd_v29.c`), as they were used one after the other; `data/roots.tsv` says which version and which setting (`age`) gave the tree. `prune_v2.c` was run over 626 trees of the classes 0, 3 and 4 (`pruned` = 1): it replaces a whole branch by one end block where one more kind of test passes, checked in exact integers. `conv24_26_v2.c` rewrites one kind of end block of the two oldest versions in a newer form (used for `BWRH11`). In the easy classes `writer_sh.py` does the same with the exact test of `pairtest.py`. A wrong tree would do no harm: Lean checks every block again.

## Compiling

The pieces, all files of `BWRH11`, and all files of the classes 0, 3, 4, 5, 7, 10, 17, 21, 23, 24, 25, 26 and 31 were compiled with `lean --threads=1 -DElab.async=false`; for the joining files of the other classes this is probable but not recorded (the question mark in `MAP.tsv`). Lean reads only the files that are imported and starts no other program. All files together took 1,434 processor hours.
