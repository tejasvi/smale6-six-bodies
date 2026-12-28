# Tubes of the special solutions

These are texts, not a program: 57,457 Lean files of the package `KGS`, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what a file states. The 57,120 files `KGS.Q.._z..` stand below the closing file of input 3 (`CoreTopFinalV41`); most of the other 337 belong to two single cells.

Packed they take about 10 KB a file, about 0.5 GB together (measured on 51,000 of them).

## What a file says

`KGS.Q<i>_<j>_<k>_z<label>` belongs to one cell (three numbers) and one special solution on it. The solution is covered by pieces, each a box in three real parameters. A piece was certified in another file, which this one imports: for all parameters of the box there is a zero of seven equations inside seven rectangles. The file here adds the polynomials. For the piece `b0`, `b1`, ..:

* `P`: the seven unknowns as polynomials of degree at most six in the parameters, as digits of 96 bits, packed into one hexadecimal number for the real and one for the imaginary part, and a radius for each;
* `dig`: the polynomials of the certificate lie within these radii (one test in integer arithmetic, `decide +kernel`);
* `tubeP`: the statement. The zero of the certificate stands within the radius of its seven polynomials, everywhere on the box.

The files that close these solutions, or that join the pieces, use `tubeP`. To close a solution means here: no curve of solutions with positive masses ends at it, apart from three kinds of ends that other files treat (`RG.RestBoxKillAll`).

## Where the numbers come from

They follow from the certificate, by integer arithmetic alone: a program computes the centre polynomials of the certificate exactly as Lean does, rounds the digits to the size of the radius and adds the rounding to the radius.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What does not repeat to the byte

Nothing known for the texts. Whether every file was compiled with `-DElab.async=false` is not known to the author of this page: the question mark in `MAP.tsv`.
