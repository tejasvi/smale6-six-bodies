# Kills of the lifts of a pair of zeros, older waves

553,359 files of the packages `NPKH2`, `NPKHL` and `NPKHR` (`MAP.tsv`), all used in input 3. They are the older waves of the files that the folder `pair-lift-kills` writes; the second part of a name (`lnb12`, `cfr3`, ..)
names the wave, the third the certificate.

A *pair certificate* (package `MixPairCert`) encloses, over a box in three ratios of masses, a pair of zeros that lie close to each other. A pair has two *lifts*, `A` and `B`; they differ in one sign. The theorem
of a main file is, for each of its lifts,

    theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m <lift>, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B

(`kill_lpq` in `NPKHL`). In words: every point that the certificate D describes lies in a set in which no end of a curve of solutions lies, apart from three special kinds that other files treat. The proof is a tree of
boxes. On each box one test closes it (the sign of a mass, a small size, or a list of sign conditions). Where the certificate is too coarse for the test, the text holds a fresh, sharper certificate of the zero over a
smaller box and tests that. The files whose names end in `P`, `Q` or `S` and a number, some 95 of 100, hold lemmas of a long proof (theorems `g<n>`: a part of the tree is
closed); the main file, whose name has no such ending, puts them together. The 71 files `NPKHR..` hold the numbers of fresh
certificates for one lift and no theorem; the files `NPKHL.cfr1..` of the same lift test them and use them.

## How to write a file

    bash make.sh NPKHL.cfr1.cpq0293_977003P23 OUT       one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

The tar files of `DATA.tsv` belong into this folder (the blocks of the samples lie in `data/` already); a call takes the blocks that it needs out of them. For many modules it is faster to unpack them once:
`for f in blocks_*.tar; do tar -xf "$f"; done`. Needed: g++ with libquadmath, xz and tar. No BLAS, no Python, no network, no particular processor. The program is compiled into OUT/.expand at the first call.
Every text is held against its SHA-256 in `data/index.tsv.xz`; if one is another, the scripts end with a fault. A list takes some 20 milliseconds, all files together
some five processor hours (make_many.sh). Several calls may write into the same OUT at the same time.

## What the program does

`program/expand.cpp` writes the text of a module, byte for byte as in the list of the Lean sources, out of a block in `data/`. A block holds texts in which every long list of a fresh certificate was taken out; the
program puts the lists back. It is the program of the folders `lifts-closed-by-the-block-phase` and `lifts-closed-by-the-block-phase-first-form`.

Such a list (`g<n>_nw`) gives the solution of six equations over a box as polynomials of degree 8 and the inverse of the Jacobian as polynomials of degree 4, all coefficients packed into a few very long numbers, some
45,000 characters a list. It follows from the box, which stands in the text:

1. the zero of the equations at the centre of the box, rounded to the nearest double (`lists6.h`, `tubes.h`; found with 66 digits from a rough zero);
2. the inverse of the Jacobian there, rounded to 20 binary digits;
3. Newton steps on polynomials whose coefficients are whole numbers over 2^64 (`taylor.h`, `lists6.h`), the same steps as the function `newton` of the library;
4. the widths of the digits, and the low bits of the inverse that are left out, by the radii (`lists.h`).

`program/equations.txt` has the equations as lists of instructions, as in the library (`MixHoTM.RowsFM1`; the second system there, `MixHoTM.RowsHM1`, is not used here).

What the box does not give stands in the block as data:

* The inverse was first taken with LAPACK in double. Where an entry is zero in truth, LAPACK leaves a small number, and the last digits of the polynomials depend on it. A list has ten to nineteen (nearly always ten) such places. The numbers are
  whole numbers of units 2^-64.
* a rough zero, where the zero of the list before is not near enough to start from;
* in 72,162 lists, one to fifteen places of the zero or of the inverse that were rounded the other way;
* in 41,867 lists (10,952 of them among the 72,162), for which the first zero is not known so exactly, the differences between the digits of the text and the computed ones, mostly small numbers.

The other 740,319 of the 843,396 lists need nothing more than the box, those small numbers and at times a rough zero.

In the 71 files `NPKHR..` 285 lists stand in the blocks as they stand in the texts: their box is in another file.

The trees and the numbers of the leaves were found by a search. They are data and stand in the blocks as they stand in the texts.

## Data

* `data/index.tsv.xz`, 553,359 lines: module, block, SHA-256 of the text.
* `blocks_<wave>_1.tar` (eight files, `DATA.tsv`, 3.98 GB): 1,083 of the 1,084 blocks `data/<wave><number>.xz`; the last one, `nc0001`, lies in `data/`. The form of a block is described at the head of `program/expand.cpp`.
* `data/new_sums.tsv`: the 16 files with a changed head: module, SHA-256 of the published text, SHA-256 of the text that this program writes.
* `names/`: the names of three lines of `MAP.tsv`.
* `samples/`: five texts, as make.sh writes them.

The other older waves (`NPKH2.a..`, `.r..`, `.s..`, `.t..`, `.x..`, `.z..` and their repeats) hold hardly any such lists and are not here. The waves `r` and `t` are written by the folder `pair-lift-kills-earlier-editions`;
the others stand as texts in `older-waves-of-lift-kills-a-as-texts`, `older-waves-of-lift-kills-s-as-texts` and `older-waves-of-lift-kills-as-texts`.

## How it was checked

After the blocks had been packed, the program wrote every text of every block once more (`expand -sums program/equations.txt BLOCK`, BLOCK = an unpacked block). Each of the 553,359 texts had the SHA-256 of the list of
the Lean sources; after that the 16 heads below were changed.

## What Lean reads while it compiles such a file

Only its imports.

Texts of `NPKHL`, `NPKH2` and `NPKHR` that stand above the module `FEJ.FastJ1` (here nearly all of `NPKHL.cfr1`, the wave `NPKH2.c1g1626`, most of `NPKH2.c1q1257` and a small part of `NPKH2.lnb1`) make helper constants whose names hold a hash over all fast forms registered in the modules below. To get exactly the constants of the proof, compile every text of these three packages with four modules below that they do not use as empty files: `FEJ.FastJ1`, `FEJ.FastK1`, `RCEP.FastP1`, `RCEP.FastQ1` (an empty file is what Lean writes for the text `prelude` alone). With all four as they are, the texts compile as well and prove the same theorems, `NPKHL.cfr1` with 20 GB of memory instead of 3. Tried on 52 texts of 18 waves of the three packages: with the four empty modules each gave the constants of the proof; with the four as they are 29 of them made 530 to 1,174 helper constants more.

## Heads

The comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

In 16 files (`names/nc-changed-heads.txt`) an hour of the day behind the name of a maker was taken out of a comment: `(iso23TM2, <day>T<hour>)` became `(iso23TM2)`. Nothing else in them was changed, the number of lines is
the same.
