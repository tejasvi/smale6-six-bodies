# Sides of tubes at the corners of the slice, for every outer mass, input 3

These are texts, not a program: 907 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. All of them stand below `RCSA1.Slice.FillLV16`. Together 553 MB, packed 148 MB (163 KB a file, measured on all of them). They are large because every part carries its own certificate. A program wrote them from the trees of a search; those trees are not part of this folder, so the texts take their place.

## What a file says

A tube is a box in three real parameters over which one solution of the equations is certified. Four tubes of the slice reach a corner where an outer mass may be as small as one likes. A side (`A` or `B`, the two halves of the box) has to be excluded there for every outer mass from 0 on, not only from a positive bound on.

* `<tube>_<side>_base` states that the three half widths of the box are positive (`hT`).
* `<tube>_<side>_p<k>` hold parts of the box, a few in each file. Each part carries a certificate of the solution over the part (its centre is a polynomial of degree up to 8, with an approximate inverse and radii, as integers) and one reason why no end of a curve of solutions has its block over it, for every outer mass with 19 m0 <= m4 (`pA<m>`, `pB<m>`, predicate `RLF1.LeafCloseDXrG 0`; ends of the kinds `CBG1.AnyIso`, `Rc0cR1.MonoACond` and `GBCore.MonoAt` are left out there, other files treat them): a mass ratio that is not real and positive, a direction or a cone, or the size of both equations at the end, where the lower term of the second equation has to be kept.
* `<tube>_<side>` puts the parts together by halving the box (`firstA`, `firstB`).

The tubes are `TPL3UC982116` and `TPL3UC982516` (both sides, beside the place where a ratio of two masses becomes infinite) and `TPL1TC962217` and `TPL1TC962218` (side B; 1,631 and 787 parts).

## Where the numbers come from

They were searched: the box was halved until each part had a reason with room to spare in floating point, then the certificate was made in integers and the test repeated exactly. The proofs are these tests, evaluated by the kernel (`decide +kernel`).

## Versions

Lean 4.35.0 and Mathlib as for the whole proof, compiled with `-DElab.async=false`.

## What does not repeat

The head comments name the program that wrote the file and its maker; they are stored in the compiled files and were left as they are.
