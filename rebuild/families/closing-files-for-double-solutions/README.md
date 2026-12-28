# Closing files for double solutions

898,593 Lean files `GKM.*`. `make.sh` writes every one of them byte for byte as ours; `search.sh` searches the inner files of a closing file anew.

    bash make.sh GKM.r5n_365_2_1_88_h17.P3 OUT          # one file;  @LIST OUT LANES  a list;  all OUT LANES  all of them
    LANES=8 bash search.sh GKM.r5n_365_2_1_88_h17.P3 OUT

* 144,429 *closing files* `GKM.<group>.<P|J|R><number>`. Other families use the theorems `c<n>` of 135,101 of them; the other 9,328, and 8,769 *inclusion files* `Q<number>`, stand below 428 closing files of a strip (see the end).
* 745,395 *inner files*: tubes, sides, pieces of trees, joins, refinements. Their theorems are used only by closing files and other inner files.

## What a closing file says

Two solutions of the equations of a boundary face can come together. A *pair certificate* describes such a double solution over a small box of three real parameters (eleven unknowns as polynomials in the parameters, box, radii; see the folder `kill-checks-of-double-solutions`). The theorem of a certificate is

    theorem cN : HD45.<form>.certSetF .. cN_pc cN_h cN_rR cN_rI cN_X T Rg ⊆ HDFIN.KW p ∧ K03HG.Cover.negSet (..) ⊆ HDFIN.KW p

In words: every double solution of the certificate, and its partner of the other sign, lies in the set `HDFIN.KW p`. That is the set of the finished places of the class `p` (one of the three mixed classes, `RCLOC.EdgeW.MixK`): no end of a curve of solutions with positive masses, of this class and with m0/20 ≤ m4 ≤ m0 lies there, apart from three kinds of ends that are set aside and treated elsewhere (isosceles ones, `AnyIso`; the cell `MonoACond`; equal cubes, `EqCubesAt`). The data `cN_pc .. cN_X` stand in the closing file itself; the statement names nothing else of this family.

## How it is proved, and how it was found

1. `certmaker` makes the certificate from box, root and corrections (`data/closing_files.tsv.zst`; the numbers are exactly ours, so the statement is the same term).
2. `tubes.cpp` cuts the box of the certificate. A cell is finished when one mass is not real, too small, or of the wrong sign there. What is left becomes a *tube*: a small box in six real coordinates with a centre curve that contains the solutions.
3. For both sides of every tube the *side programs* look for a covering by boxes on which one mass is negative, or the energy is too large, or an equation cannot hold: first `sides1` (the tube as a whole, then in parts), then `sides3` for sides on which a mass passes through infinity. A tube with an open side is cut again.
4. Every row of `sides1` is searched once more by `sides2`, whose reserves are wider; the printer takes these rows first, so that the kernel does not refuse a narrow one.
5. A certificate that stays open is cut into eight finer certificates, made by `certmaker` from the centre polynomials; each of them goes through 2 to 4. `gen_ref_v3.py` writes the files `Q` (the finer certificates together contain the old one) and `R` (the closing step).
6. `gen_n9.py` writes the tubes, sides, trees and joins as Lean files, and `box_search.py` the closing file.

All searches run in doubles; every number that they find is checked by the kernel in integers.

## The two ways

**`make.sh` prints saved numbers.** 889,396 files are printed from tables: `data/numbers-00.book.zst` to `data/numbers-48.book.zst` (sizes and SHA-256 in `DATA.tsv`) hold the numbers of every file in a short form, `program/tables/print_texts.py` puts them back into the long form in which they stand in the Lean text, and compares every text with its SHA-256 (`data/index.tsv.zst`). Nothing is computed anew and nothing is left out. The texts take 399 GB, the tables 63 GB; that is about what the texts take when they are packed tightly, but here every text comes out by itself and is checked. The short form: in many files a polynomial with coefficients a_0, a_1, .. stands as one integer a_0 + a_1 2^160 + a_2 2^320 + .., because the kernel multiplies such integers fast; `program/tables/packed.py` takes these integers apart. `make_data.py` is the way from the texts to the tables (blocks of 64 texts). The 8,769 inclusion files are computed: `certmaker` makes their certificates from box, root and corrections (`data/inclusions.tsv.zst`), `inclusion.py` the text. The 428 closing files of the strip are kept as texts.

**`search.sh` finds a covering anew.** It takes the certificates of one closing file (`data/closing_files.tsv.zst`: box, root, corrections; `certmaker` gives exactly our numbers, so the statement is the same term) and goes through the steps 2 to 6 above. The closing file that it writes has the module name, theorem names and statements of ours; the texts differ, and so do number and names of the inner files (`GKM.<group>_<P|J|R><number>n*.*`; no name of ours is used twice). In 2,268 of our closing files the five definitions of a statement stand in a file of their own beside it (`J1d` beside `J1`, under the same names); a closing file made anew holds them itself. Our own files hold the covering that we found in many rounds with changing settings, so the search does not give them back byte for byte.

## What was tested

* `make.sh`: all 898,593 files were written by it, and every text has the SHA-256 of ours: the 889,396 out of the tables, the 8,769 inclusion files and the 428 texts of the strip. A second program in another language, without any code of the first, put the 889,396 texts together as well: the same. Single calls end with code 3 when a text is not the published one.
* `search.sh`: 337 closing files, 332 of them drawn by lot (12 only from the certificates with the finest numbers, at 2^-80). Every search ended with a complete covering: 66 seconds on the average with three to six processes, 294 within a minute, the longest 43 minutes with 57 inner files. The list: `test/searched.tsv`.
* 99 of these closing files were compiled with Lean together with all their inner files, 370 files: all accepted, with no axioms but `propext`, `Classical.choice` and `Quot.sound`.
* What is used of this family outside of it was read out of all 3,412 compiled files above it, at any depth: only theorems `c<n>` of the 135,101 closing files, 203,662 of them, and no constant of an inner file (`test/named-outside-of-GKM.txt` with two tables). So a closing file made anew can take the place of ours.
* `test/searched_examples.tar.zst` holds three of these closing files with their inner files, as the search wrote them and Lean accepted them.
* For 20 of them the compiled closing file was compared with ours by `test/SameTheorems.lean`: every theorem `c<n>` has the same statement, and all definitions of the file that the statement names have the same values.

## The strip at tau = 1

In 428 closing files (`names/strip_closing_files.txt`) the box of the certificate ends at tau = 1. There the solutions run into a fold, and no covering by boxes ends. These boxes were cut along the fold; the pieces that touch it are closed by theorems of the family `HFN` (folder `fold-pieces-and-pairs-of-roots-as-texts`), all others by closing files as above. The cuts are fixed, so nothing is searched in the 428 files themselves: they join 8,769 inclusions, 9,328 closing files and the pieces of `HFN`, and they are ours byte for byte, like the inclusions.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1, options `--threads=1 -DElab.async=false`. g++ 15.2 (13 or later should do), Python 3.13 or later without packages, zstd. The programs use AVX2 or AVX-512 through `-march=native`; on another processor `search.sh` can find another covering, which does no harm; `make.sh` does not depend on the processor. `certmaker` uses only + - * / and square roots in a fixed order and whole numbers; it gives the same bytes everywhere.

What Lean reads while it compiles such a file: nothing but the imported modules (`GKN`, `HF1S`, `GKF`, `HD45`, `MixTM..`, `Q2AF`, `FLW494` and the files below them).
