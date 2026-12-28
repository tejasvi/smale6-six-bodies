# Cells with one zero

The program and the tables of 168,393 pairs of files and 763 single files of input 33, 337,549 Lean files in all. They stand below the theorem `D3ASM1.LastThmR23`. `MAP.tsv` counts them by family; `names/` lists them. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

    bash make.sh MWRC.MWPA0A0372SFHB0000 OUT        both files of ten cells (or fewer, as here: four)
    bash make.sh --list MWPA0A0372SFH OUT           all files of one list

## What a file says

A chart is a system of 11 polynomial equations in 11 unknowns with three real parameters (`program/rows/rows_e3f_v1.py`, and `rows_e3w_v1.py` for the form that stays regular when the third mass is infinite; their head lines say what the unknowns are). A cell is a small box of the parameters together with one solution of the equations over it. A file holds up to ten cells.

* The light file `<Q>.<list>L<number>` holds the certificate of each cell as integers: the box (`pcs`), centres of the solution as polynomials of degree 6 (in a few cells 8) in the parameters (`cenSt`), an approximate inverse of the linear part with entries of degree 3 (`ySt`), radii (`radN`, `rinN`). Its theorem `ok : rowRinF .. = true` is one test in integer arithmetic for the whole box, a parametric Krawczyk test, evaluated by the kernel (`decide +kernel`).
* The heavy file `<P>.<list>B<number>` turns the test into statements. `tube`: for all parameters of the box there is exactly one solution whose real and imaginary parts lie within `radN` of the centres. `loc`: every solution there lies within `rinN`. `held`: a structure over the masses that belong to the box. Its fields `ex` and `un` say that for each of these masses there is a solution of the problem in the region of the cell, and that two solutions there differ at most by the sign of one coordinate. Its last field says that every solution there satisfies an inequality. This comes from discs for 14 to 16 quantities of the solution (`cs`, `disc_test`) and one test with rational numbers (`chk`). `c` and `h` are the middle and the half widths of the box over 2^64.

The inequality, by the form of the last test (fourth column of `data/lists.tsv`), always for the solution and for its image under the exchange `sw23`:

| form | structure | inequality |
| --- | --- | --- |
| F, FB, FN | `BA2R.HeldF` | `TriHoldQ` |
| FW, FWN | `ZPW.HeldFW` | `TriHoldQ` |
| WW, WWN | `ZPWE.HeldWW` | `TriHoldQ` |
| FK | `MWBFK.HeldFK` | `TriHK` |
| FWI | `ZPW.HeldFWK` | `TriHK` |
| WWI | `ZPWE.HeldWWK` | `TriHK` |
| FWP | `FGRPN1.HG.HeldFWG` | `T1P`, for one of the two |
| WWP, WWG | `FGRPN1.HG.HeldWWG` | `T1P`, for one of the two |

Some lists were written in one file instead of two (field "long" in `data/lists.tsv`); the statements are the same.

## What the program does

`make_cell.py` reads the ten lines of `data/cells/<list>.xz`: middle, half widths, start value of the solution, a bound, the orders of the certificate. `cells.py` (or `cells_infinite.py`, `cells_mixed.py`, `cells_bodyform.py`, by the form of the last test) then

1. follows the solution by Newton's method from the middle to a set of nodes of the box, fits the centres and the inverse by polynomials and rounds them to integers (`kit/pk2fast_v2.py`),
2. looks for radii with which the exact integer test passes (`kit/pk2k_v1.c`, whole numbers only),
3. computes the discs and the numbers of the last test in exact arithmetic and writes the text (`kit/emit_lean1_v2dc.py`).

`light_form.py` and `shared_head.py` cut the text into the two files. A cell whose last test fails is left out; those cells, in their order, are the next list with the next form of the test.

## Where the tables come from

The boxes and the start values were found by a search that covered regions of the parameter space; the search is not part of this folder. Nothing about it enters the proof: Lean checks every certificate.

## Versions and time

Python 3.14.4 with numpy 2.5.3 (2.5.2 to 2.5.5 gave the same certificate where we tried them; 2.1 to 2.5.1 gave others), a C compiler, a processor with AVX-512. Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. Two to five seconds for a pair of files. While it compiles, a file reads no data and starts no program.

## What decides the last digits

* The start value counts with all its 17 digits. With 12 digits 22 of 23 files came out with other last digits.
* The matrix library adds long sums in pieces whose length follows the processor's cache, so our files are of three kinds: a = AMD with AVX-512 (256 terms), b = Intel (128), c = processors without AVX-512 (192). `kit/digits.py` takes these products in pieces of fixed length, and the fixed matrices of the fit stand in `data/fit_a.xz`, `fit_b.xz` and `fit_c.xz` (computed anew they would hang on the size of the processor's second cache), so that one machine writes all three kinds; the last field of `data/lists.tsv` names the kind of every list, with exceptions by file number.
* On a processor without AVX-512 the kinds a and b come out with other last digits; `make.sh` then says so and ends with code 3. Lean accepts these files all the same (3 of 3 tried), and our files above them hold (23 of 23 tried, of twelve kinds); files of one piece compare numbers with each other, so write all files of a piece on one machine.

## Neutral head

The comments `/-! .. -/` at the head of a heavy file and of every cell, and one comment `/-- .. -/` in the forms with G and P, named our programs. The program writes neutral words there, the same number of lines, nothing else changed. These comments are stored in the compiled file, so its checksum differs from ours; all definitions, statements and proofs are the same. The light files of all families carry no such words and have our checksums.

## What was tested

Every file named in `names/` was written by this program, the neutral words were turned back into the old ones, and the text had the SHA-256 of our list. Afterwards 3,000 files, drawn at random over all 70 combinations of family, form of the last test, one or two files and kind of digits, were made by `make.sh` with this folder as it stands: all 3,000 had the sums of `NEUTRAL_SUMS.tsv.zst`, which gives the SHA-256 of each text as this program writes it.
