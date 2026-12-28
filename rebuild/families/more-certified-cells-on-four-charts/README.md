# More certified cells on four charts

17,980 files with one to sixteen packed cells each, 13,485 of the family `C13ESC` and 4,495 of `EndS3sJT.E3C`, all below input 33. They are of the same kind as those in the folder `cells-on-five-charts`, and the program that computes their numbers is the same (`fixed.py` and `rows_<chart>.py`, byte for byte). A cell is a box in three parameters together with a tube around one root of a system of eleven equations; the numbers of its certificate are packed into one long hexadecimal integer. The theorem `f_k` says that a fast form of the test of the k-th cell, computed by the kernel, answers yes; `ch_k` says the same of the test itself (in `C13ESC` one more theorem `ch` puts the cells of the file together). A theorem of the library concludes from it that at every point of the box the tube holds exactly one root of the equations.

    bash make.sh MODULE OUT                                 one file
    python3 -B program/cells.py -l NAMES OUT PROCESSES      a list of names, one a line; prints the SHA-256 of every text

A name reads `<family>.<set of boxes>.<form>.R<start box>K<sheet>B<number of the group of cells>`. The forms `q`, `p`, `M0` / `M1`, `L0` / `L1` are the four charts q, p, m, mn; the equations of a chart stand in `program/rows_<chart>.py`. All other files of the two families (lists, junctions, closings) are not made here; they go out as texts.

## What the program does

`data/<first name>.<set>.<form>.xz` holds one line a file. For every cell it names

1. the box: centre and half widths (binary fractions, exact),
2. the root at the centre of the box, with six digits,
3. the rounding level (0 to 3),
4. the eleven outer radii of the tube for the real parts, the differences of those for the imaginary parts (0 = equal), the eleven inner radii, as multiples of 2^-64,
5. the numbers of the coefficients whose last digit in the finished file differs from the one computed here, with the difference,
6. in 484 files of `EndS3sJT.E3C`, which were packed under another name, the lowest 64 bits of the integer; in all others they follow from the name of the file.

`program/fixed.py` follows the root by Newton steps from the centre of the box to a thousand points around it and takes the Taylor coefficients of the root (degree at most 6) and of the inverse Jacobian (degree at most 2) as Fourier sums. `program/cells.py` rounds them, packs radii, box and coefficients into one integer a cell and writes the Lean text.

The texts are the same byte for byte on every machine: `fixed.py` uses only + - * / and sqrt on 64-bit numbers, each operation rounded by itself, in a fixed order, and no routine of a linear algebra library. The radii come from the searches that found the certificates; their last digits depend on the processor and on the library of that search, therefore they stand in the table. Of the 161,206 cells 5,444 need a correction of last digits.

Every one of the 17,980 files was written once from these tables alone and held against the list of texts (for `C13ESC` see the next paragraph): all are right. Up to two files of every form (122 of 65 forms) were written again under Debian 13 with its own Python 3.13, and once more with numpy's code for AVX2 and AVX-512 switched off: the same texts. For the folder `cells-on-five-charts` the same program was tried on an Intel processor too.

Nothing is proved by this program. Whether the numbers are right is decided by Lean alone.

## Neutral head: one word of a stored comment

In the 13,485 files of `C13ESC` the head comment `/-! .. -/` held the name of a letter of our workshop; that one word was taken out (the same change that the common cleaner of the text packs makes), nothing else changed. `data/new_sums.tsv` holds for each of them the name, the SHA-256 of the published list and the SHA-256 of the text as this program writes it. With the word put back every text has the sum of the published list. Their compiled files differ from ours in this stored comment alone. The 4,495 files of `EndS3sJT.E3C` have the sum of the list as they are.

## Versions and time

Needs python3 and numpy, nothing else. About one second to read a table and a quarter of a second a cell.

## Compiling

Lean 4.35.0. Options: `EndS3sJT` with `--threads=1 -DElab.async=false`; for `C13ESC` the option in the table was not looked up. A file reads nothing while it is compiled and starts no program. Its imports are `S3sCov.EscFastC.<Q, P, M or L>` (the fast form of the test and the proof that it implies the test), `EBF2C.EscG1ChunkV2` (the decoder of the packed cells) and the chart.
