# Cells with one zero: the rest of the long halves, as texts

3,431 modules of input 33, all named in `texts.list`. They stand below the theorem `D3ASM1.LastThmR23`.

## What a file says

A cell is a small box of three parameters together with one solution of a system of 11 polynomial equations over it. Such a file holds the certificates of up to ten cells as integers: the box (`pcs`), centres of the solution as polynomials in the parameters (`cenSt`), an approximate inverse of the linear part (`ySt`) and radii (`radN`, `rinN`). Its theorem `ok : rowRinF .. = true` is one test in integer arithmetic for the whole box, evaluated by the kernel (`decide +kernel`). The other half of the same ten cells (`B` in place of `L` in the name) imports it and turns the test into statements about the solutions.

## Why as texts

The program that writes such files is in the folder `cells-one-zero-long-halves`. It needs the start value of every solution with all its digits. For these files we did not have it when that folder was made, so they are given as texts.

## Size

About 1.6 MB plain a file.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. A file reads no data file and starts no program.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 3,431 files 3,426 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
