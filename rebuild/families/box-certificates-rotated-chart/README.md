# Certificates of solutions over boxes, rotated chart

A program with its tables. It writes 73,606 Lean files, `RWCP.P3F.*` (64,906), `RWCP.ProdR.*` (8,237) and `RWCP.ProdR0.*` (463). Each of them holds up to fifty certificates.

## What a certificate says

The two parameters of the problem are taken in the rotated form (half the sum, half the difference) and run over a small box. Over the whole box the six complex equations have a solution in a given tube, and only one (interval Newton test of order three). In `P3F` and `ProdR` two exclusion tests follow: the solution and its mirror form violate a further condition of the problem. All tests are calculations in whole numbers; Lean's kernel does them (`decide +kernel`).

## The tables

* `data/index.tsv.xz`: module, table, first certificate, number of certificates.
* `data/tables/*.xz`: 2,547 tables, 1,685,612 certificates in all, 1.9 GB. A certificate has 29 whole numbers and 240 binary fractions; every one is a whole multiple of 2^-80:
  a word for the kind of the two exclusion tests; centre of the box (2) and half widths (2); the solution at the centre (6 real parts, 6 imaginary parts); the radii of the tube (6 and 6); the slopes of the solution in the two parameters (24); an approximate inverse of the matrix of derivatives (72) and its two derivatives (72 and 72), each matrix by its left half.
  The whole numbers are stored with 12 bytes each, the fractions as IEEE doubles; the doubles hold them exactly. The bytes stand column by column, so that they pack well (see `Table` in the program). Some two hundred tables stand under a mask, one byte more at their end, because plain their numbers happened to spell words that a search for names and addresses reports.
* `data/new_sums.tsv.xz`: for every module the SHA-256 of the published text and the SHA-256 of the text as this program writes it.

The numbers were found by a search in floating point (Newton iteration, linear algebra with numpy). The search is not here and is not needed: a certificate proves itself, and a wrong one is refused by Lean.

## The program

`program/write_text.py`, Python 3.8 or newer, standard library alone, whole numbers alone: the same bytes on every machine. It reads nothing outside this folder (`INPUTS.tsv`: none). It packs the 269 numbers of a certificate into one whole number and puts it into the frame of the text.

    bash make.sh RWCP.P3F.B0f6s12r16_00 out
    bash make.sh --all list_of_names out

One file takes a tenth of a second to three seconds, most of it for reading the table; with `--all` some 30 files a second and processor. The file is compiled by Lean in about a minute.

## Same bytes

neutral head: the stored comments at the top of a file and two short ones further down were replaced by neutral ones, with the same number of lines. Nothing else differs: with the old comments all 73,606 texts have the SHA-256 of the list of the Lean sources (all of them were written and compared). The two sums of every file stand side by side in `data/new_sums.tsv.xz`.

## What Lean reads while it compiles such a file

Nothing but the imported modules (`RGC1H4.P3K4V1`, `TM2GK.RGBridgeR`, `TM2GK.RGBridgeR0`).
