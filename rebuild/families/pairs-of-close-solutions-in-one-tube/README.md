# Pairs of close solutions in one tube

21,718 Lean modules of the package `N3BOwnPR` with 300,809 records, written again byte for byte: every text has the SHA-256 of the list of the Lean sources (all 21,718 were compared). 55 GB of texts come out of 1.2 GB of tables.

    bash make.sh N3BOwnPR.N3B_s33o128_r3_007.s33o128_r3_b44256 OUT      one text (and the texts of its block)
    bash make_many.sh NAMES OUT                                         the texts of all modules in the file NAMES, each block once, JOBS blocks side by side
    bash make.sh all OUT                                                all texts, 55 GB, one block after the other

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none). It needs bash, awk, tar, zstd and a C++17 compiler for x86-64 (tested with g++ 15; the same bytes with -O0, -O2 and with -O3 for processors with AVX-512). One block of 300 texts takes 10 to 35 seconds on one processor, all 75 blocks about 40 minutes. Calls may run side by side, also into the same OUT.

## What such a file says

On a small box of the three parameters the equations of a class have several solutions. Where two of them lie close together, or meet, a tube around each single one does not close. A record of these files encloses both at once: with the middle `m`, the direction `u` (one of its five entries is set to 1) and `eta`, the square of half their difference in that entry, the two solutions are `m + delta u` and `m - delta u` with `delta^2 = eta`; and `m`, `u`, `eta` are smooth functions of the parameters even where the two solutions meet.

* `bx`: the box. `rl`: the enclosure of the root of the box (two numbers, polynomials of degree 6 with a radius); `own_ok`: the kernel checks it. (1,292 records take the root over from the larger box instead: `trans_ok`.)
* `er`, `ec`: powers of two that scale rows and unknowns. `kp`: the entry of `u` that is 1.
* `tq`, `tt`: the tube of the ten unknowns `m`, `u`, `eta`: ten polynomials of degree 6 in the box variables with ten radii, and an approximate inverse of the Jacobian. `tube_ok`: the kernel checks the tube.
* `hh`: bounds of `u` and `eta` and a hull around both solutions. `bound_ok`: the bounds hold on the tube. `hrad_ok`: the radii of the hull are large enough. `nz0_ok`, `nz12_ok`: the first three unknowns are not zero in the hull (in some files `nzp_ok` and `flip_ok` in place of `nz12_ok`).
* `hK`: at every point of the box one of three conditions holds for each of the two solutions: a certain product of numbers computed from the solution has a negative real part (`kS`), or one of two other products is not real (`kT2`, `kT3`). With this criterion the files above exclude the two. `dual_ok` (in 719 records `hkb`) is the test that the kernel runs for it, `wit` and `gG` are its numbers.
* `cn`, `hn`, `kk`: the place of the box in the larger box of `N3BRecs`; `sub_ok`: it lies in there. `in_ok`: the enclosure of the root lies in the one of the larger box. `hL`: both enclose the same root.

Many files hold only imports of their parts `.q0`, `.q1`, ..; the records stand in the parts. The files that use them are `N3BOwnMS` and `N3BOwnMW`: they put the tubes of a box together and count: a single tube counts one, a pair two, and 120 have to be there.

## How the texts are kept

Most of a text is the numbers of `rl` and `tq`. They are the first coefficients of power series: of the solution through the root of the box, and of the inverse of the Jacobian along it. `program/pair_texts.cpp` computes these series again, with plain double operations in a fixed order, so that every x86-64 machine finds the same bits. The numbers in the texts came out of a numerical search on many machines and differ from the series in their last digits. The tables hold for each record

* the start of its root, to 20 binary places,
* for every number the difference to the computed one, in units of the last place of a double (adaptive arithmetic coding).

The rest of a text (names, box, radii, theorems) is kept as it is in a skeleton. When the tables were made, a line was replaced only if it came out byte for byte.

* `program/pair_texts.cpp`: `pack` makes a block out of a tar of texts, `unpack` makes the tar of texts again. Its arithmetic coder follows libzpaq by Matt Mahoney, which is in the public domain.
* `program/systems.txt`: the equations as straight-line programs: `root` (`NPCPAIR1.KindsGXV1.FP_R`, `FO_R`) and `pair0` to `pair4`, one for each `kp` (`GBC146C1.U2C.PairT.pairT`, the equations at `m + delta u`, split into the parts even and odd in `delta`). Instructions: `p` parameter, `f` unknown, `c` constant, `K` power of two out of `er` and `ec`, `a` sum, `s` difference, `m` product, `k` multiple; `O` the results.
* `data/index.tsv.zst`: module and block. `data/b001.zst` to `data/b075.zst`: the blocks, each at most 300 texts: first the numbers, then the skeleton. These 75 files are 1.2 GB; where they are not beside the other files, `DATA.tsv` says so.

Nothing of the search has to be trusted: the kernel checks each file by itself. The head comment of a text names the programs that wrote it first; these are only labels. The texts read no other file while Lean compiles them.
