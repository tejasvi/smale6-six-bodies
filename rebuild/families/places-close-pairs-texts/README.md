# The places near the curve where two solutions meet: their Lean files as texts

A *place* is a small box of parameters: the parameter s of the core of the configuration and the two coordinates (x, y) of a complex number, together with a window for two masses. Over every place the equations have 120 solutions. The files here prove for one place after the other that these solutions are all known, that they are 120 different ones at every point, and that each one is excluded. The last file of a place, `PlaceV1`, holds the theorem; nothing else of a place is used outside of it. Large places are cut into parts (`S001`, `S002`, ..) and joined again.

* 829,911 files in 12,369 places and parts of places; packed about 5.4 GB, 6.5 KB a file.
* They were written by a program out of small tables and of the certificates of the tubes (families H17LP S, Q, P, KL1T and the kill families). They are given as texts because they are small, and because the program needs the tables of all these families at once.
* The texts are the ones of the list of sources (sum by sum); names: `texts.list`.
* Compile a place in the order A, C, T0, B, T1, F, U, R, E, M, L, PlaceV1, behind its tubes and kills. One file takes from some seconds to some minutes and 2 to 6 GB of memory.
