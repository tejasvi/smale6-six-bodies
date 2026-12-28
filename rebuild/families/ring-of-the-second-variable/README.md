# The ring of the second variable

824 modules of the package HE2W (input 35). They exclude solutions with x2 from 37 to 50, x3 from 37/36 x2 to 5 x2, |W3| below 17 and |W2| from half of x2 up to x2 (a ring in the plane of W2), outside the disc of W2 that another part treats. The range of x2 is cut into 13 slabs of width 1. A slab begins with one box in six real variables (`RT<k>_Root`); the box is halved again and again until a fixed test, computed by the kernel, excludes every part (`RT<k>_C<n>`, 797 files with 46,554 boxes, each with a small tree of its own), and `RT<k>_Top` puts the parts together. `ACoverR123750V1` puts the 13 slabs together.

## The texts are stored, not made anew

`data/ring_texts.tar.zst` holds all 824 texts; `bash make.sh MODULE OUT` takes one out, `bash make_many.sh NAMES OUT` many. The way in which the boxes are halved was found by a search with time limits, which gives another tree on another machine. The texts hold every halving, and they fold up well: 76 MB plain, 1.5 MB packed. So the texts are the table. All 824 have the SHA-256 of the list of the Lean sources.

## Head comment

One file, `ACoverR123750V1`, has a stored comment `/-! .. -/` at its head that names its maker and the program that wrote its first form. It stays as it is. The others have none.

## Needs, options, and what Lean reads

`zstd` and `tar`; one file takes less than a second. Lean 4.35.0 with `--threads=1 -DElab.async=false` (the files set `Elab.async false` themselves too). `make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none). Lean reads nothing but the imported files while it compiles these.

## What does not repeat to the byte

Nothing: the texts are the ones that were compiled. A new search would give other trees for the same boxes.
