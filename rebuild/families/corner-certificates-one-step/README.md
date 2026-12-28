# Certificates that cover a piece of a corner cell in one step

This folder writes 400,702 Lean files: the modules `GBQ1E1C.<series>.HL.<cell>.<class>.<chart>.r<root>` and `..r<root>g<part>` with `<series>` = `C9`, `C9F21`, `C9W12` or `C9R17`. They are used in input 3, by the modules `GBQ1E1C.<series>.Rt.<cell>.<class>.<chart>`.

What a file states: a certificate follows one root of the equations of a chart over a piece of a corner cell, by polynomials with radii. Theorem `leafOK`, `LeafOKH chart R KB5395 prog out c CB` (definition in `GBQ1E1C/C9/N6/LeafHV1.lean`), says that the interval Newton test of the certificate passes, that the piece `CB` lies in its box, that the real parts that fix the branch are positive, that some expressions stay off 0, and that the unknowns lie in the rectangles `R` of the root. Theorem `kz_ok`: one more real part is positive on the whole certificate, and by it the root is excluded.

## How to call it

```
bash make.sh GBQ1E1C.C9.HL.c98_l.mx1.Q24P_Pm.r0 OUT     # one file, well below a second
bash make.sh --cell C9 c98_l OUT                         # one cell
bash make.sh --all OUT                                   # all 400,702 files, 2.1 GB, some minutes on one processor
python3 program/write_text.py --list                     # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder.

## The data

`data/` holds the numbers of each file, one line a file, and 381 frames: the words of the files with marks in place of names and numbers. `program/write_text.py` explains both at its beginning. 192 MB packed, half a kilobyte a file. The numbers are those of the proof; they were found by a search that is not part of this folder. Lean checks every one of these files by itself, so a wrong number would be refused.

## Same bytes

All 400,702 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts for the shorter closing text: 400,702 are the same, and the names are exactly those of the list. Nothing in the texts depends on the machine, the time or the order.

The heads of the files name the programs and makers that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled with `--threads=1`; whether also with `-DElab.async=false` is not known to the author of this page. What Lean reads while it compiles such a file: only its imports.
