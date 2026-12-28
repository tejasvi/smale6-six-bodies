# Mass signs at pairs of zeros, and four discs that each hold a solution (texts)

14,886 Lean files that go out as texts. `texts.list` has all names, `names/` the same names by kind, one list for each line of `MAP.tsv`; the last field there says what such a file proves. They hold finished certificates: every number that Lean checks stands in the texts.

**1. Mass signs at pairs** (`PMR1.pkcp..` to `PMR36.pkcp..`, `PMR1x.pkcp..`: 9,228 files, input 3). The files `MixPairCert.*` certify pairs of zeros: two zeros of the system close to each other, over a box of three parameters, two of them ratios of masses. A file of this kind takes one to twelve such pairs and shows that the fifth mass divided by the first is not a positive real number at either zero. So no solution with positive masses belongs to them (`MixTMS.DeadB`). The number after `PMR` is the round in which the file was written, nothing else. The texts of `PMR1` to `PMR4` open the namespace `PMK.<tag>.G<n>`, not one with the name of the module; the files above them use these names, so the namespace has to stay as it is.

**2. Four discs** (`PMR2.S4..`, `PMR2.C4..`: 5,658 files, inputs 24 to 27). The reduced system has two equations for two unknowns `u2` and `u3`; `u2` is a zero of a polynomial of degree four. Over a small box of parameters four discs, whose centres move with the parameters, each hold the `u2` of a solution, and the discs are pairwise disjoint. `S4Leaves`, `C4Leaves` and `C4DisjLeaves` hold the certificates and the answers of the kernel, `S4Routes` and `C4Routes` the facts for real numbers. The programs and theorems behind the tests (`PMR2.S4P2`, `S4L2`, `S4H2`, `S4RC` and so on) stand in the common library and among the other texts; only the nine for the system `BAND_PPp` are here.

**Why texts and no program.** The programs that wrote these files read the results of long searches in many parts. The finished texts take little room, so they go out themselves.

**Neutral head.** In 150 files (`C4Leaves`, `C4DisjLeaves`, `C4Routes`) one word of the comment at the top was taken out; the number of lines is the same and nothing else is changed. `neutral.tsv` has the SHA-256 of these 150 texts. All other texts have the sum of the list of Lean sources.

**Size.** 1.14 GB plain, 94 MB packed in one file, sorted by name (`zstd -19 --long=27`).

**Compiling.** Lean 4.35.0, one thread for each file. Lean reads nothing but the imported files and starts no program while it does so.
