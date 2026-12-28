# Half planes and covers of the corner pieces

This folder writes the 10,609 Lean files `MPCORN1.*` (103 MB plain) out of 340 templates and their tables (0.4 MB).
`bash make.sh MODULE OUT` writes one file, `bash make.sh all OUT` writes all of them in about ten seconds.

## Kinds of files

* `MPCORN1.BHM.<piece>` (5,760) and `MPCORN1.BHN.<piece>` (4,602): one piece each. A piece says that over one box of three parameters no point of the chart that satisfies the lead equations has its root pair in a small group around one of the two near roots. Such a file reads the centre and the radius of this group out of the `RecV1` file of the piece and shows (theorem `half`) that the whole group lies in one closed half plane, `Im ah <= 0` or `Im ah >= 0`, with `|ah| <= 2`, where `ah` is the scaled first coordinate. The last theorem `halfN` says without these numbers: over every base point of the piece the group holds a true root, in this half plane and with a bound on its size. The pieces themselves are the families `NPBS3C`, `PMC1P`, `PMSLAB` and `NPBS3X`.
* `MPCORN1.CovN.*`, `CovNM.*`, `CovT.*`, `CovTC.*` (85): a list of boxes and a tree of cuts; the kernel computes that the boxes cover one chart case of the corner.
* `MPCORN1.Cov.*`, `CovC.*`, `CovNG.*`, `CovNMG.*` (88): the join of such a cover with its pieces.
* `MPCORN1.<name>` (74): lemmas about the charts, the chart cases, and the owners of the corner regions of both labels.

## Program and data

`program/fill.py` puts the values of one row of a table into the places of a template; its first lines describe the form of the data files. One file `data/<first parts of the name>.xz` holds the templates and tables of one group, `data/index.json` says which.
The numbers of the half plane files follow from the pieces: the constant term of the centre, the sum of the other coefficients, the radius. The covers were found by a search over the boxes of the pieces that exist.

## Neutral head

The head comments of these files named the makers and their programs. Here a neutral wording stands in their place, with the same number of lines; nothing else is changed. So these texts have other checksums than the list of the Lean sources, and the stored head in the compiled file differs. `data/sums.tsv` gives the SHA-256 of every text as this folder writes it.

## What repeats

All 10,609 files were written by this folder, in a plain Debian 13 (Python 3.13.5) too, and each one was held against its original text, which has the checksum of the list of the Lean sources: the same number of lines, and only lines of comments differ (the neutral wording named above). Everything that Lean compiles is the same byte for byte.

## Versions, time, what Lean reads

Python 3.9 or later, standard library only. Below one second for a file. The program needs nothing from outside this folder (`INPUTS.tsv`: none). While Lean compiles such a file it reads nothing but the imported modules. The files were compiled with `--threads=1 -DElab.async=false`; some with `--tstack=1048576` besides.
