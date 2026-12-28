# Sentences and short proofs of the windows CLEBW1 to CLEBW5

491,957 Lean files `CLEBW<1..5>.EBW.<window>...` and `CLEBW4.EBC.<window>...` (input 3), 111 GB of text, out of tables of 4.5 MB. They hold theorems and short proofs about numbers that stand in other files of the same packages, `Data` and `S1`, `S2`, .. (90,077 files; this release stores them as texts). `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

    bash make.sh CLEBW1.EBW.P6277_0_5_3_W3.WM OUT      one file
    bash make_many.sh NAMES OUT                        all files named in NAMES

## What a file says

A window is a box of parameters inside one cell of a record, and only the points over the certified root of that record belong to it (`CLSetTS`), not those over other roots with the same parameters. Large windows are cut into pieces, and the labels of a window into parts; the name says which (`P6277_0_5_3_W3`, `P6433_12_0_1_L0_W2t4`, then `E`, `E2`, `T9g0`, ..).

| last word of the name | files | what they say |
| --- | --- | --- |
| `C<n>` | 381,079 | 133,947,867 theorems: each says that one step of the test on the numbers of `Data` comes out true; the kernel evaluates it (`decide +kernel`) |
| `Hok<n>` | 50,936 | the theorems of the files `C` put together: the test holds for every box of the piece |
| `KM<n>`, `KN`, `KQ<n>`, `KL<n>`, `KH<n>`, `KB<n>`, `PK` | 24,757 | theorem `kill`: the statement `RestBoxKillAll` for the window and a part of the labels |
| `WM` | 35,185 | theorem `kill`: the statement `RestBoxKillAll` for the window and all labels that the file names |

`RestBoxKillAll` means here: no end of a curve of solutions has its limit point in the window with a real positive ratio r_K = m4/m0, in the sign class `MonoGP3n` and with one of these labels, apart from three special kinds of ends that other files treat.

## What the program does

The same sentences come back in all these files with other names and other whole numbers. `data/forms.xz` holds them once: 80,820 forms, each a theorem or a line of a long proof, with marks for the name of the piece, for the name above it and for the whole numbers. `data/files/` has one line for each file: which forms follow each other, and their numbers, as differences to the last use of the same form in the file; where a stretch of such a line comes back, the line says from where to take it. `data/files.tsv` says in which of the 246 packs a file stands. `program/write_texts.py` puts the text together. It computes nothing else.

## Where the tables come from

They were made from the texts themselves: each text was cut into forms, and equal forms were stored once. So this folder is a short way to write the texts. The numbers that the sentences speak of are not here but in the files `Data` and `S<n>`.

The comments at the head of some files name the programs that printed them first; these short names have no other meaning.

## Does the same text come out?

Yes. All 491,957 files were written by this folder and compared with the list of the Lean sources by SHA-256: every one is the same byte for byte. There is no floating-point number in the program, so the texts are the same on every machine.

## Versions and time

Python 3.8 or newer, nothing beside its own library. One file takes a second, most of it for reading the forms. All files took six minutes with 64 processes (`LANES=<n>` for fewer); they need 111 GB of disk, so a list in parts may be the better way. Lean 4.35.0; while it compiles, a file reads nothing but its imports.
