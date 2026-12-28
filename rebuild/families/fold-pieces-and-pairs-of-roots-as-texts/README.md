# Pieces beside a fold, and pairs of roots over eleven cells, as texts

16,457 modules of input 3 from two families, `HFN` (13,262) and `HF1K0` to `HF1K10` (3,195). All go out as texts, in two packs, `part_00.tar.zst` and `part_01.tar.zst`: 1.74 GB, unpacked 8.9 GB. `texts.list` holds the names, one a line, sorted; `sums_of_the_texts.tsv.zst` holds for each of them the SHA-256 of the text as it goes out and the name of the pack.

## `HFN`: double solutions beside a fold

Two solutions of the equations of a boundary face can come together. A *pair certificate* describes such a double solution over a small box of three real parameters: every solution is X = a(p) + b(p) h with h^2 = u2(p). The closing files `GKM` close these certificates by coverings with boxes. Beside a fold no covering by boxes ends; there these files stand in its place. Their last theorem has the same form as there:

    theorem c0 : HD45.<form>.certSetF .. c0_pc c0_h c0_rR c0_rI c0_X T Rg ⊆ HDFIN.KW p ∧ K03HG.Cover.negSet (..) ⊆ HDFIN.KW p

In words: the block of every double solution of the certificate, and that of its partner of the other sign, lies in the closed set `HDFIN.KW p` of the class p: no end of a curve of solutions with positive masses, of this class and with m0/20 <= m4 <= m0 has such a block, apart from three kinds of ends that are set aside: isosceles ones (`AnyIso`), the cell `MonoACond`, and equal cubes (`EqCubesAt`).

There are two kinds of files:

* **The strip at tau = 1** (10,491 files, `HFN.L..`, `HFN.SB..`, `HFN.UA..`, `HFN.UC..`): certificates whose box ends at tau = 1, where the two solutions meet. The box is cut into small boxes, on each the kernel computes the test of the fold theorem `GZF.fold_GZ`, and `HGZ.J1` joins them. Large certificates have the files `B` (numbers), `U<n>` (tests) and `J` (join); certificates with few boxes stand alone in one file `J` or together in `SB`, `UA`, `UC`.
* **Beside a double root** (2,771 files, `HFN.N159_..`, `HFN.N355_..`, `HFN.C1`): two groups of certificates in which u2 vanishes inside the box. There h itself is covered: `HFN.C1` proves that a certificate is closed when its small boxes away from the root (`T<n>`) and squares of the plane of h beside it (`H<n>`), one tube a square, are closed; `J` joins them.

The files `GKM` of input 3 use the theorems `c<n>` of the files `J`, `SB`, `UA` and `UC`; 428 of them (list in their folder) end at tau = 1.

## `HF1K0` to `HF1K10`: pairs of roots over the cells `b5t0` to `b5t10` of `C143L1.E3.Cell`

Over a cell two roots of the eleven equations can come near each other. A *pair record* describes both at once: eleven numbers as polynomials in three parameters, with radii; one of them is the discriminant h^2, and the two roots differ by the sign of h.

* `HF1K<n>.Rt.<cell>` (44 files): for each pair p of the cell that was still open, the set `SW_p` (`HF1P.setW`: the blocks of the pair at the points of the cell and of the window) and the theorem `rootW_p` (`PairEx3W`): at every point of the cell and of the window there are two solutions, the roots of one quadratic and counted with multiplicity, and the blocks of both lie in `SW_p` and in the seven rectangles of the pair (`Sep7`).
* `HF1K<n>.K.<cell>.m<k>` (3,109 files): the pairs in parts. The statement `P6` says: at every point of a small box of the three parameters that belongs to the cell and the window, every zero of the eleven equations in the tube of the record, with either sign of h, has its block in the closed set of class one. It is shown by new certificates over smaller boxes, each of them checked to lie in the tube of the older record, and by trees of cuts with the test of `HF1P.RulE` at the ends.
* `HF1K<n>.K.<cell>.kill` (42 files): the parts of one cell joined, `kill_p : RHLeaf.WinKill .one SW_p` for every pair p: an end of a curve of solutions with positive masses and of class one that has its block in `SW_p` and `rK` = m4 / m0 between 1/20 and 1 is impossible (`GBR9.Red9At`), apart from the same three kinds of ends, which `RG.RestBoxKillAll` sets aside.

The files `HF1P` (definitions and rules, written by hand) and the older records `RGC2.Rt` are not in this folder.

## Texts and sums

Before the packs were made every text was held against the published list of SHA-256 sums of the Lean texts, 16,457 of 16,457 equal.

Stored head changed (neutral head): in the 10,491 files of the strip the head line of each certificate names, after `GZF.fold_GZ`, the short name of the maker of that theorem with one word more. These words are taken out, nothing else: the number of lines stays, and with the words put back at their places the listed text comes out again for every file (tested for all). For these files `sums_of_the_texts.tsv.zst` holds the sum of the changed text; for the other 5,966 files it is the sum of the published list. Lean keeps such a head inside the compiled file, so the compiled files of the strip have other sums than ours; the code of the texts is the same byte for byte.

The other heads name the maker and the program that printed the file. These short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1; options `--tstack=4194304` for `HFN` and `--threads=1 --tstack=1048576` for `HF1K`; `Elab.async false` stands in the texts. What Lean reads while it compiles such a file: only its imports.

* `HFN`: 3 to 4 seconds of processor time for a small box of the strip; a file with many squares up to some minutes and 10 GB of memory.
* `HF1K`: 319 seconds of processor time for a file in the middle, 528 at most.
