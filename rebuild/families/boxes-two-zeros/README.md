# Boxes with two zeros

The program and the tables of 104,623 boxes of input 33; every box is a pair of files. They stand below the theorem `D3ASM1.LastThmR23`. `MAP.tsv` counts the long halves `WHPL.<box>` here; `names/` lists them. `make.sh` writes both halves of a box; the short halves `WHPF.<box>` lie also as texts in the folder `boxes-two-zeros-short-halves-as-texts`, and are counted there. `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).

    bash make.sh WHPL.WB30ZK_p00000 OUT       both files of one box
    bash make.sh --part 000 OUT               all boxes of `data/boxes/000.xz`

## What a file says

Two solutions of a system of 11 polynomial equations with three real parameters (`program/rows/`) come close to each other, meet and become complex. Near such a place one certificate for each solution is not possible. The two are written as c + n v and c - n v with n^2 = D, one coordinate of v is set to 1, and the doubled system for c, v and D (22 equations in 22 unknowns) has one regular solution. A box is a small set of the parameters, a cuboid or a slanted one, together with this solution over it.

* The long half `WHPL.<box>` holds the certificate as integers: the box (`pcs`), centres of the solution as polynomials of degree 5, 6 or 8 in the parameters (`cenSt`), an approximate inverse of the linear part with entries of degree 2 or 3 (`ySt`), radii (`radN`, `rinN`). Its theorem `ok : rowRinF .. = true` is one test in integer arithmetic for the whole box, a parametric Krawczyk test, evaluated by the kernel (`decide +kernel`).
* The short half `WHPF.<box>` turns the test into statements. `tube`: for all parameters of the box the doubled system has exactly one solution whose real and imaginary parts lie within `radN` of the centres. `loc`: every solution there lies within `rinN`. `held`: there is a region R with the structure `TMHPF.HeldPFJ` (for boxes at the wall where two masses are equal, names with WG, WGS or WP at the end: `ZPW.HeldPFJW`; in the scaled chart: `WHCJ.HeldPHJ`). Its fields say that for all masses of the box the doubled system has exactly one solution (c, v, D); that the solutions of the problem in R are those that come from c + n v with n^2 = D; and that each of them, and its image under the exchange `sw23`, satisfies the inequality `TriHoldQ`. This comes from discs for 29 quantities of the solution (`cs`, `disc_test`) and one test with rational numbers (`chk`).

## What the program does

`make_box.py` reads the line of the box in `data/boxes/`: name, coordinate that is set to 1, chart, form of the last test, kind of last digits, orders of the certificate, box, start value of the solution. Then

1. `certificate.py` follows the solution by Newton's method from the middle to a set of nodes of the box, fits the centres and the inverse by polynomials, rounds them to integers and looks for radii with which the exact integer test passes (`kit/`),
2. `box.py` (`box_scaled.py` for the scaled chart) computes the discs and the numbers of the last test in exact arithmetic and writes the text,
3. `light_box.py` cuts it into the two files.

## Where the tables come from

The boxes and the start values were found by several searches along the curves where solutions meet; the searches are not part of this folder. Nothing about them enters the proof: Lean checks every certificate.

## Versions and time

Python 3.14.4 with numpy 2.5.3, a C compiler, a processor with AVX-512. Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. Three to eight seconds a box. While it compiles, a file reads no data and starts no program.

## What decides the last digits

* The start value counts with all its 17 digits.
* The matrix library adds long sums in pieces whose length follows the processor's cache, so our files are of three kinds: a = AMD with AVX-512 (256 terms), b = Intel (128), c = processors without AVX-512 (192). `kit/digits.py` takes these products in pieces of fixed length, and the fixed matrices of the fit stand in `data/fit_a.xz`, `fit_b.xz` and `fit_c.xz` (computed anew they would hang on the size of the processor's second cache), so that one machine writes all three kinds; the fifth entry of every line in `data/boxes/` names the kind.
* On a processor without AVX-512 the kinds a and b come out with other last digits; `make.sh` then says so and ends with code 3. Lean accepts such a box all the same (1 of 1 tried). The short half compares numbers with the long half, so take both halves from one machine: the texts in `boxes-two-zeros-short-halves-as-texts` fit only the published long halves (tried over other digits: 3 of 3 failed).

## Neutral head

The comments `/-! .. -/` at the head of a short half named our programs. The program writes neutral words there, the same number of lines, nothing else changed. These comments are stored in the compiled file, so its checksum differs from ours; all definitions, statements and proofs are the same. The long halves have the old head line, with two short names of programs in it, and are byte for byte ours.

## What was tested

Every box named in `names/` was written by this program, both files; the neutral words of the short half were turned back into the old ones, and both texts had the SHA-256 of our list. Afterwards 1,500 boxes, drawn at random over all 41 combinations of chart, coordinate, orders, form of the last test, kind of digits, cuboid or slanted box and form of the start value, were made by `make.sh` with this folder as it stands: all 3,000 files had the sums of `NEUTRAL_SUMS.tsv.zst`. This table gives the SHA-256 of each text as this program writes it.
