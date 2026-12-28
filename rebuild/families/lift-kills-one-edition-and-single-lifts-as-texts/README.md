# lift-kills-one-edition-and-single-lifts-as-texts

11,521 modules of the package `NPKH2`, as Lean texts. `texts.list.zst` has the names, `MAP.tsv` the two kinds with their numbers and one sentence for each.

A pair certificate describes the zeros over a box of masses, for one position of two of the bodies; a lift says where the remaining bodies stand. Each of these files, alone or with its lemmas, proves for the lifts of one certificate that every point the certificate describes lies in a set `B` with `RG.RestBoxKillAll B`: no curve of solutions with positive masses ends there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. They belong to the family `NPKH2.nr..`, whose other files are written anew by the program in the folder `pair-lift-kills`.

**Why texts.** In the edition with the letter `o` the search for a tree of boxes was given up after a time, between 40 and 200 seconds, and another way taken; so the result depends on the speed of the machine of that day. The single lifts (`.._s<number>`) were taken out of their groups one by one. The program proves the same theorems, but its files could have other trees. Plain they are 1.7 GB, packed 95 MB in 3 packs (sorted by name, long window).

**Compiling.** Lean 4.35.0, `-DElab.async=false -Dlinter.all=false`. Lean reads no other file and starts no program. All texts have the SHA-256 of the list of sources.
