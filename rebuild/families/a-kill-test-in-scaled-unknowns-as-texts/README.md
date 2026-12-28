# A kill test in scaled unknowns, as a text

One Lean file, `MmInt1.EndAlgHV1M`, written by hand, with its SHA-256 in the list of the Lean sources. The other files of the package `MmInt1` with numbers (`EndData_..`, inputs 24 to 27) are written by the program of the folder `twelve-tubes-near-the-end-of-a-chart`.

## What a file says

* `MmInt1.EndAlgHV1M`: 1 file. Identities, written by hand: after a scaling by powers of r (r^2 = T) the quantities B1f, Mcf, M5x, EfC and QEf of the kill test KillH are polynomials in the scaled unknowns; and a lemma that gets the Hoelder test out of bounds for them.

## What Lean reads while it compiles such a file

The imported modules `MmInt1.EndAlgV1M` and `PTMKillBridgeM_v1`.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.
