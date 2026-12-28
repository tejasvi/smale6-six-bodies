# Lifts of the core closed by the phase of the block energy, first form

14,255 files of five kinds (`MAP.tsv`), all used in input 3. The theorem of such a file is `RG.RestBoxKillAll B` (one for each lift, `.kill`). The set B = `CellDF D lf` or `CellH D lf` holds the gauge points over the
solutions that one certificate D describes, in the lift lf. The theorem says: every curve end whose gauge point lies in B has the property `GBR9.Red9At`, unless it falls under one of the three conditions that the
definition names (`AnyIso`, `MonoACond`, `EqCubesAt`).

The proof cuts the box of the certificate by a tree. A leaf is closed by the sign of a mass, by the first end equation, by the phase of the block energy, or it hands over to a finer certificate of a part of the box.
The kernel computes every test. The tests and what they mean stand in the library (`SMK1.Tree..`, `CS1BK1S..`, `DSgn..`, `CFD..`, `CFX..`, `SWXC.CentreV2`).

* `RCF2BV6C#`: ordinary certificates (`CellDF`).
* `RCF2BHUH#`, `RCF2BHUX#`, `CS1VR#`, `RCHW#X#`: certificates over very large boxes (`CellH`), through the certificates of their parts.

The folder `lifts-closed-by-the-block-phase` has the later kinds of the same files. The program is the same but for one thing: some of the files here write the short lists of whole numbers in another way (`il%`).

## How to write a file

    bash make.sh RCF2BV6C119.G011 OUT       one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

Needed: g++ with libquadmath and xz. No BLAS, no Python, no network. The program is compiled into OUT/.expand at the first call. Every text is held against its SHA-256 in `data/index.tsv.xz`; if one is another, the
scripts end with a fault. On the average less than a second a file on one processor. Several calls may write into the same OUT at the same time.

## What the program does

`program/expand.cpp` writes the text of a module, byte for byte as in the list of the Lean sources, out of a block in `data/`. A block holds texts in which every long list of a certificate was taken out; the program
puts the lists back.

Such a list (`.._nw`, `.._mw`) gives the solution of six equations over a box as polynomials of degree 8 and the inverse of the Jacobian as polynomials of degree 4, all coefficients packed into a few very long
numbers. In four of the five samples the lists are 84 to 97 percent of the text, in `CS1VR001.G010` 41 percent. They follow from the box, which stands in the text:

1. the zero of the equations at the centre of the box, rounded to the nearest double (`lists6.h`, `tubes.h`; found with 66 digits from a rough zero);
2. the inverse of the Jacobian there, rounded to 20 binary digits;
3. Newton steps on polynomials whose coefficients are whole numbers over 2^64 (`taylor.h`, `lists6.h`), the same steps as the function `newton` of the library;
4. the widths of the digits, and the low bits of the inverse that are left out, by the radii (`lists.h`).

`program/equations.txt` has the two systems of equations as lists of instructions, as in the library (`MixHoTM.RowsFM1`, `MixHoTM.RowsHM1`).

What the box does not give stands in the block as data:

* The inverse was first taken with LAPACK in double. Where an entry is zero in truth, LAPACK leaves a small number, and the last digits of the polynomials depend on it. A list has ten to eighteen such places, nearly
  always ten. The numbers are whole numbers of units 2^-64; in 58 lists of a hundred all of them are smaller than 10,000, in two of a hundred some are larger than 10^8.
* a rough zero, where the zero of the list before is not near enough to start from;
* in 118,904 lists, one to nine places of the zero or of the inverse that were rounded the other way;
* in 7,051 lists (1,142 of them among the 118,904), for which the first zero is not known so exactly, the differences between the digits of the text and the computed ones, mostly small numbers.

The other 234,653 of the 359,466 lists need nothing more than the box, those small numbers and at times a rough zero. In some files the kernel computes such lists itself (`newton ..`); there is nothing to take out
there.

The trees and the numbers of the leaves were found by a search. They are data and stand in the blocks as they stand in the texts.

## Data

* `data/index.tsv.xz`, 14,255 lines: module, block, SHA-256 of the text.
* `data/b0001.xz` to `data/b0198.xz`: the blocks. Their form is described at the head of `program/expand.cpp`.
* `samples/`: five texts, as make.sh writes them.

## How it was checked

After the blocks had been packed, the program wrote every text of every block once more (`expand -sums program/equations.txt BLOCK`, BLOCK = an unpacked block). Each of the 14,255 texts has the SHA-256 of the list of
the Lean sources.

## What Lean reads while it compiles such a file

Only its imports.

## Heads

The comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
