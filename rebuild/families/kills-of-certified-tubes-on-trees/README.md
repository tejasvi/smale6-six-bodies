# Kills of certified tubes on trees

A program that writes 90,595 Lean files byte for byte: `bash make.sh MODULE OUT`. They are the files `LBHPT.<tree>.KS<zero>C<k>.B0000` of input 33 (the part of the proof below the module `D3ASM1.LastThmR23`), which close 2,179,692 tubes on 5,009 trees.

A tube is the neighbourhood of one solution of the equations over a small box of masses. Its certificate stands in a module `LBHPT.<tree>.<zero>C<k>`, up to 25 certificates a module. The file `LBHPT.<tree>.KS<zero>C<k>.B0000` takes the tubes of this module and proves for each of them, in the namespace `<zero>n<number of the tube>`:

* `theorem k6`: for every set `M` of masses inside the set that belongs to the certificate (`MsetNK`), the tube over `M` has the six kills (`Kill6`): no nondegenerate core, that is, none of the data that the finiteness proof has to rule out, has its point in the tube, in one of its two images when the six numbers R are multiplied by a third root of unity (`omegaR`), or in the mirror images of these three (`negD`).
* `theorem facts`, where the certificate is in the standard chart: for closed `M` the facts of a tube (`TubeFacts`), a bound (`LBdd`) and the six kills together.

The whole tube, or up to 64 pieces of it (in a few files more), is ruled out by one of six tests in whole numbers, which the kernel computes (`eChk`, `hChk`, `pChk`, `fChk`, `dChk`, `t1ChkE`). The program looks for the pieces and for the numbers that a test needs, and writes them down.

## How to write a file again

    bash make.sh LBHPT.CSEc112i637B.KSZ1058C6.B0000 OUT

THE TEXT OF THE CERTIFICATE MODULE HAS TO STAND THERE FIRST, here `OUT/LBHPT/CSEc112i637B/Z1058C6.lean`: the certificates are read out of it. The folder `zeros-and-pairs-of-zeros-on-boxes` of this release writes 90,052 of these 90,595 texts, the other 543 are among its texts; `names/certificate_modules.txt.zst` has the names. Three small ones, for the samples, lie in `data/certificates`. `bash make.sh @LIST OUT LANES` does all modules of a list, each in a process of its own.

The program holds what it wrote against the published checksum. Code 0: it is the published text. Code 3: a text was written, but another one; the message says so, and also when the certificate module that was read is not the published one. Code 1: no text, because the certificate module does not stand there.

* `data/kills.tsv.gz`: one line a file: the tree, the certificate module, the numbers of the tubes that the file closes, the first 16 digits of the SHA-256 of both published texts and, in a few lines, the largest number of pieces of a tube, where 64 are not enough. A few tubes of some modules are closed elsewhere; the numbers of these are left out.
* `program/make.py`: reads the certificates and calls the writer. `program/write_kills.py`: the frame of a file and the names in it.
* `program/pc_emit_v8.py`: how a tube is cut and which test is tried. The other files are the tests, step by step in whole numbers as Lean computes them, and the search for their numbers. These ten files and `program/same_digits.py` (the length of a complex number, the same in every build of Python) are, byte for byte, those of the folder `kills-of-certified-tubes`, which writes the kills of another family of tubes. The comments at their heads describe also command lines that are not here.

## What repeats

Every one of the 90,595 files was written by this program, out of certificate texts as the folder named above writes them, under Python 3.13.5 (Debian 13), and its SHA-256 is the one in the list of the Lean sources. 120 of them, drawn by lot, were written a second time under Python 3.14.4, with the same result.

The numbers that are written are whole numbers; the search for them uses some floating point numbers as guesses.

Needs Python 3.11 or later, nothing else. Most files take less than 100 seconds on one processor; 43 took more than half an hour, the longest three hours; all files together about 1,360 processor hours.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored head of each file names the program that wrote it and its maker. The heads are left as they are; for this reason this name stands in one line of `program/write_kills.py`.

## The other files of these trees

Their nodes, walls and joins, and the kills that other programs wrote, are among the texts of this release (folder `trees-of-tubes-nodes-and-kills-as-texts`).
