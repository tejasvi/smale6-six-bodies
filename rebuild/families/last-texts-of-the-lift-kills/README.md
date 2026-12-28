# last-texts-of-the-lift-kills

589 modules of the package `NPKH2`, as Lean texts. `files/names.txt.zst` has the names (`texts.list.zst` is the same list).

A pair certificate describes a pair of zeros over a box in three ratios of masses; a lift is one of its two signs. Each of these files, alone or with its lemmas, proves for lifts of a certificate that every point the certificate describes lies in a set `B` with `RG.RestBoxKillAll B`: no curve of solutions with positive masses ends there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. They belong to the family `NPKH2.nr..`. Its other files are written anew by the program in the folder `pair-lift-kills`; those of the edition `o` and the single lifts lie in the folder `lift-kills-one-edition-and-single-lifts-as-texts`.

**Why texts.** 561 of these files came into the proof from other runs than the ones of which `pair-lift-kills` holds the table of jobs; for 28 more the table has no line. The program proves the same theorems, but its files could have other trees of boxes.

**Compiling.** Lean 4.35.0, `-DElab.async=false -Dlinter.all=false`. Lean reads no other file and starts no program. All texts have the SHA-256 of the list of sources.
