# Face checks, chart by chart (texts)

21,754 Lean files as texts, all modules `I23Z0B.<chart>.S<run>_M<number>`. They are used by the families `I23KL1`, `I23KHY` and `I23KF`, below the module `CoreTopFinalV41` (input 3). No file has a comment.

## What a file says

The files speak about block points (`RG.BK`: masses, positions and distances of the bodies) with 1 + rho2 x2 + rho3 x3 = 0; rho2 and rho3 are two masses, x2 and x3 two positions (`faceSetG` in `ISO23S.GenV2`). A **certificate** `z0_<sum>_D` covers a part of them: a box of four parameters (real and imaginary part of a root s of 1 + p x2, and two combinations p, m of the two masses) and a tube around six complex unknowns of the chart. It holds the middle and the half widths of the box, centres and slopes of the unknowns, their radii, and an approximate inverse of the derivative, all as whole numbers with the unit 2^-80. In all files together there are 36,016 certificates, in six charts:

| chart | files |
|---|---|
| `Ewu` | 8,859 |
| `D2_12` | 3,577 |
| `D2_13` | 3,211 |
| `D1_13` | 2,262 |
| `D1_12` | 2,066 |
| `B` | 1,779 |

For a certificate the closing theorem `z0_<sum>_S` (and `z0_<sum>_F` for its mirror image, 40,734 theorems together) says: **if the tube test `kcheckA` answers `true` for the certificate, then `FaceZ0CheckRC` holds for it.** That is: take any such point in the box and the tube of the certificate, and any completion of it by the data and conditions named in the definition `FaceZ0PtC` (module `ISO23Z0.CutV1`), among them 1/19 < s^2 <= (2047/2048)^2 for a further number s. Then its fifth mass is not zero, some equations of a given program hold, and two test numbers keep a non-zero imaginary part. In a few early files the theorem has the form `FaceZ0CheckR`, without the upper limit 2047/2048. The tube test itself is run in other files.

The proof halves the box of p, m and s until one of five tests closes each part; the kernel runs them (`decide +kernel`):

* `lawOKZ`: a mass condition cannot hold on the part;
* `scoutFastOK`, `scsqLeafOK`: short tests with two unknowns;
* `tmFastOK`, `tmBothFastOK`: full tests with seven unknowns (a few with a further size or slope condition, `tmWOK`, `tmLamOK`).

Together 2.7 million parts are closed in this way.

The numbers of the certificates and of the tests were computed by a program and rounded. Nothing about it has to be trusted: the theorems say only that the exact tests pass.

## Size

500 KB a file on the average (22 KB to 7.7 MB), 11 GB together, 1.27 GB packed in four packs (sorted by name, `zstd -d --long=27`). `texts.list` names the files.

## What Lean reads while it compiles such a file

Nothing but the imported modules (`ISO23Z0.ScSqLeafV1`, `ISO23Z0.CutV1`, `ISO23SL.RowsV2`, `MixTMKitLok192V1` and others of the library). Command line option: `--threads=1`.
