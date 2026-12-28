# Tubes of the neck cells

These are texts, not a program: 35,348 Lean files, 225 MB plain and 40 MB packed (1.1 KB a file), each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. The files of the folder `cells-neck-nineteen-sectors` read them.

## What a file says

For each of the 17,634 cells there are two files. `FRS1CellU.<cell>U` holds one certified record for the pair u2, u3 over the whole box of the cell: centres as polynomials of degree at most nine in the three parameters lam, d, v, radii and an approximate inverse, all packed into long numbers (scale 2^96, slots of 256 bits). `all_ok` is its test, one evaluation by the kernel. `FRS1CellU.<cell>UFacts` turns the test into the facts that the cell reads (`root_facts`, `dep_facts`). The cell uses them for two things: its solutions have their pair u2, u3 in this tube, and the pair is unique there. The names of the cells are explained in the other folder.

`FRS1H4B.S09..` are records of one family of solutions in sector 9 that is certified only where a guard holds. The last two files are a lemma and a straight-line program of neighbouring charts.

## Where the numbers come from

They were searched: a program in floating point follows the solution to the middle of the box, fits the polynomials, rounds them to integers and enlarges the radii until the tube covers the tubes of the finer records inside the cell and the exact integer test passes. That program is not in this folder.

## Versions and time

Lean 4.35.0, Mathlib at commit 56a005855ea1, `--threads=1`; the files with records set `Elab.async` to false themselves. Nothing but the imports is read while a file compiles.

## What does not repeat to the byte

Not tested for this folder. One general file (`FRS1CellC5G.T2UV1`) names a note in a stored comment; if that comment is made neutral, its compiled file changes, all statements and proofs stay.
