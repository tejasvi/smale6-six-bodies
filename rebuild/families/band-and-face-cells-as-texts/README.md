# Band and face cells: 9096 files as texts

Lean files `I23Z0R.<chart>.<name>` of input 3; the charts are `B`, `D1_12`, `D1_13`, `D2_12`, `D2_13` and `Ewu`.

A file `.._M<number>` (8730 of them) holds some certificates. Each is for one small cell of its chart and has

* `z0_<key>_D`: the certificate, a polynomial centre, a linear part and radii, all in whole numbers;
* `c_<key>_<k>_ok`: its leaves. The parameter s and the cell are cut into boxes, and on each box one test is closed by `decide +kernel`;
* `case_<key>_..` and `z0_<key>_S` (or `_F`, the mirror image): the leaves together give one of four statements. `FaceZ0CheckRC`: at every point of the cell where the ratio m5/m1 is real and positive, |d12| and |d13| are below 128 and s lies in the window 1/19 < s^2 <= (2047/2048)^2, the fifth mass is not 0 and two test numbers, one pair for each of the two signs tau = s^3 and tau = -s^3, have an imaginary part that is not 0. `FaceZ0CheckRCR` allows a second way out: the imaginary part of E^3 / m5^5 is not 0 (`RayPt`; E is the number `EinvB` of the point). `FaceZ0CheckRW` and `FaceZ0CheckRR` are these two for the window (2047/2048)^2 <= s^2 <= 1. The hypothesis `kcheckA = true` says that the certificate itself is right; the file above proves it.

The files above, `I23KP` and the `I23KF` packages, read these statements and exclude the cells.

23 certificates have so many leaves that each is cut into several files: `.._B` has the numbers, `.._C<number>` (343 files) the leaves, and `.._M000` puts them together.

These are texts, not a program. A solver searched the certificates and printed the files; the texts are small, so they go out as they are. `texts.list` names all of them; each has its SHA-256 in the list of the Lean sources. The packs lie with the packs of texts under the name of this folder.

Size: 2.69 GB, 0.23 GB packed (all files, measured).

Lean 4.35.0, option `--threads=1`; the option `Elab.async false` stands in every text. Lean reads nothing but the imported files while it compiles them.
