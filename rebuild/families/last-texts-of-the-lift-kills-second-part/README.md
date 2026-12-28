# last-texts-of-the-lift-kills-second-part

26 modules of the package `NPKHL`, as Lean texts. `files/names.txt.zst` has the names (`texts.list.zst` is the same list).

A pair certificate describes a pair of zeros over a box in three ratios of masses; a lift is one of its two signs. Each of these files, with its lemmas, proves for one lift near a meeting of solutions that every point the certificate describes lies in a set `B` with `RG.RestBoxKillAll B`: no curve of solutions with positive masses ends there, apart from three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) that other files treat. They belong to seven heavy jobs of the program in the folder `pair-lift-kills`, which writes the other files of these jobs.

**Why texts.** The program finds these proofs too, but it divides them into files in another way: in these seven jobs the closing part of the proof stayed so long that branches of its tree were put into parts of their own. The 26 files are the seven closing parts and the nineteen branches.

**Compiling.** Lean 4.35.0, `-DElab.async=false -Dlinter.all=false`. Lean reads no other file and starts no program. All texts have the SHA-256 of the list of sources.

**Helper constants.** Texts of `NPKHL`, `NPKH2` and `NPKHR` that stand above the module `FEJ.FastJ1` (here the 14 texts of the wave `NPKHL.nrp212`) make helper constants whose names hold a hash over all fast forms registered in the modules below. To get exactly the constants of the proof, compile every text of these three packages with four modules below that they do not use as empty files: `FEJ.FastJ1`, `FEJ.FastK1`, `RCEP.FastP1`, `RCEP.FastQ1` (an empty file is what Lean writes for the text `prelude` alone). With all four as they are, the texts compile as well and prove the same theorems, but many make helper constants more under other names. Tried on 52 texts of 18 waves of the three packages: with the four empty modules each gave the constants of the proof; with the four as they are 29 of them made 530 to 1,174 helper constants more.
