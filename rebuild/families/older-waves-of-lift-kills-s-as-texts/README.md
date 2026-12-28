# older-waves-of-lift-kills-s-as-texts

199,501 modules of the package `NPKH2`, as Lean texts. `texts.list.zst` has the names, `MAP.tsv` the kinds with their numbers and one sentence for each.

A pair certificate describes the zeros over a box of masses, for one position of two of the bodies; a lift says where the remaining bodies stand. Each of these files, alone or with its lemmas, proves for the lifts of one certificate that every point the certificate describes lies in a set `B` with `RG.RestBoxKillAll B`: no curve of solutions with positive masses ends there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. The second part of a name is the wave in which the file was written (`NPKH2.s` (199,501)), the third the certificate.

**Why texts.** They are older waves: the trees of boxes and the numbers in them were found by earlier editions of the program that stands in the folder `pair-lift-kills`. That program proves the same theorems, but its files would have other trees. Plain they are 43.6 GB, packed 1,697 MB in one pack (sorted by name, long window).

**Compiling.** Lean 4.35.0, `-DElab.async=false -Dlinter.all=false`. Lean reads no other file and starts no program. All texts have the SHA-256 of the list of sources.
