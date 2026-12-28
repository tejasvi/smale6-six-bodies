# Lifts of the core closed by the phase of the block energy

77,342 files of twelve kinds (`MAP.tsv`), all used in input 3. The theorem of such a file is `RG.RestBoxKillAll B` (one for each lift; `.kill`, or `.kill_of` where the set B is cut down further by a condition O). The set
B = `CellDF D lf` or `CellH D lf` holds the gauge points over the solutions that one certificate D describes, in the lift lf. The theorem says: every curve end whose gauge point lies in B has the property
`GBR9.Red9At`, unless it falls under one of the three conditions that the definition names (`AnyIso`, `MonoACond`, `EqCubesAt`).

The proof cuts the box of the certificate by a tree. A leaf is closed by the sign of a mass, by the phase of the block energy, by the first end equation, by a direction, or it hands over to a finer certificate of a
part of the box. The kernel computes every test. The tests and what they mean stand in the library (`SMK1.Tree..`, `CS1BK1S..`, `DSgn..`, `CFD9..`, `SWXC.CentreV2`).

* `CS#BK#`, `CS#BA#`, `CS#BV#`, `CS#VF#`: ordinary certificates (`CellDF`).
* `CS#VH#`, `CS#VG#`, `CS#H#H#`, `CS#H#G#`, `CS#H#Y#`, `RCHW#H#`: certificates over very large boxes (`CellH`), through the certificates of their parts.
* `CS#VL#`, `CS#VQ#`: the checks of one such file spread over modules that compile side by side (`..D`, its common data, and `..K<n>`, each one or a few kernel tests), and the module that joins them.

## How to write a file

    bash make.sh CS1VL001.L001 OUT          one module
    bash make_many.sh NAMES OUT             all modules named in the file NAMES (one a line), on all processors

The tar files of `DATA.tsv` belong into this folder (the three blocks of the samples lie in `data/` already); a call takes the blocks that it needs out of them. For many modules it is faster to unpack them once:
`for f in blocks_*.tar; do tar -xf "$f"; done`. Needed: g++ with libquadmath, xz and tar. No BLAS, no Python, no network. The program is compiled into OUT/.expand at the first call. Every text is held against its SHA-256 in `data/index.tsv.xz`; if one is another, the scripts end with a fault. About half a second a file on one processor (make_many.sh). Several calls may
write into the same OUT at the same time.

## What the program does

`program/expand.cpp` writes the text of a module, byte for byte as in the list of the Lean sources, out of a block in `data/`. A block holds texts in which every long list of a certificate was taken out; the program
puts the lists back.

Such a list (`.._nw`, `.._mw`) gives the solution of six equations over a box as polynomials of degree 8 and the inverse of the Jacobian as polynomials of degree 4, all coefficients packed into a few very long
numbers, some 80,000 characters a list. In two of the samples (`RCHW7823H001.G006`, `CS1H08599H001.G003`) the lists are 97 percent of the text, in `CS1H08550G001.G001` 72 percent. They follow from the box, which
stands in the text:

1. the zero of the equations at the centre of the box, rounded to the nearest double (`lists6.h`, `tubes.h`; found with 66 digits from a rough zero);
2. the inverse of the Jacobian there, rounded to 20 binary digits;
3. Newton steps on polynomials whose coefficients are whole numbers over 2^64 (`taylor.h`, `lists6.h`), the same steps as the function `newton` of the library;
4. the widths of the digits, and the low bits of the inverse that are left out, by the radii (`lists.h`).

`program/equations.txt` has the two systems of equations as lists of instructions, as in the library (`MixHoTM.RowsFM1`, `MixHoTM.RowsHM1`).

What the box does not give stands in the block as data:

* The inverse was first taken with LAPACK in double. Where an entry is zero in truth, LAPACK leaves a small number, and the last digits of the polynomials depend on it. A list has ten to seventeen such places, nearly
  always ten. The numbers are whole numbers of units 2^-64; in three lists of four all of them are smaller than 10,000, in one of a hundred some are larger than 10^8.
* a rough zero, where the zero of the list before is not near enough to start from;
* in 322,092 lists, one to nine places of the zero or of the inverse that were rounded the other way;
* in 40,987 lists (5,016 of them among the 322,092), for which the first zero is not known so exactly, the differences between the digits of the text and the computed ones, mostly small numbers.

The other 1,044,635 of the 1,402,698 lists need nothing more than the box, those small numbers and at times a rough zero. 381 lists stand in the blocks as they stand in the texts: their box is in another file. In some files the kernel computes
such lists itself; there is nothing to take out there.

The trees and the numbers of the leaves were found by a search. They are data and stand in the blocks as they stand in the texts.

## Data

* `data/index.tsv.xz`, 77,342 lines: module, block, SHA-256 of the text.
* `blocks_1.tar` to `blocks_7.tar`, 7.4 GB (`DATA.tsv`): the 1,163 blocks `data/b0001.xz` to `data/b1163.xz`. The form of a block is described at the head of `program/expand.cpp`. 1,679 texts stand in two blocks; the index
  names one of them.
* `samples/`: five texts, as make.sh writes them.

## How it was checked

After the blocks had been packed for the last time, the program wrote every text of every block once more. Each of the 77,342 texts has the SHA-256 of the list of the Lean sources, and the index names a block that holds
it. `expand -check program/equations.txt BLOCK SUMS` (BLOCK = an unpacked block, SUMS = lines `module TAB sha256`) does the same for one block in memory.

## What Lean reads while it compiles such a file

Only its imports.

## Heads

The comment at the head of a file names the programs and makers that wrote it first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
