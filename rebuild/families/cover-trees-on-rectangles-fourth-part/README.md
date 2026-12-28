# Cover trees on rectangles, fourth part: the older test

49,105 Lean files whose names begin with `H2SB_` (35,751), `H2HR163_` (9,573), `P2L1SB_` (3,133), `H2HRB_` (251), `P2G07SB_` (217), `HPG7SB_` (108), `P2G08SB_` (71) and `C8371SB_` (1). They stand below `GBC127B1.HpureK4FinalV1`, the last theorem of input 35. The other parts are the folders `cover-trees-on-rectangles-from-cells`, `cover-trees-on-rectangles-second-part`, `cover-trees-on-rectangles-third-part`, `cover-trees-on-rectangles-with-parts` and `cover-trees-on-4486-rectangles`; nothing of them is needed here.

## What a file says

Over a small box in two real parameters (x2, x3) the zeros of a polynomial system in seven complex unknowns (`F7_poly`) could run off to infinity only along certain cones. Every file holds one box and a certificate that they do not: the theorem `cert_<box>_ok` says that the test `certsOK` answers yes for it. From that the general theorem `hR_box` gives one number R so that every zero over the box has norm at most R; 5,087 of the files (`H2SB_g..` and two more) take this step themselves (`hR_<box>`, and `leaf_<box>` for any set U), for the others another file does it.

A certificate consists of ten trees that cut the box in the middle of x2 or x3 until the test holds:

* four trees of cuts alone, for the cones `dp7`, `t8b`, `t8a`, `e5`;
* for the cones `e1` and `e2` trees with the three roots of a cubic (w^3 + 3 c w^2 - 3 w - c) at every leaf;
* for the cone `e3` four trees (`pp`, `pm`, `mp`, `mm`: the signs of two square roots) with the five roots of a quintic at every leaf.

A root is written as a linear function of the two parameters: its value in the middle of the box and its two slopes times the half widths, as whole numbers in units of 2^-36.

## How the texts are made

```
bash make.sh MODULE OUT              # one text, OUT/MODULE.lean
bash make.sh all OUT                 # every text
bash make.sh all OUT 0 8             # one of eight equal shares: 0 8, 1 8, .. 7 8
```

`data/boxes.tsv.xz` has the boxes (exact fractions), the shapes of the ten trees (L a leaf, X and T a cut in x2 or x3; for most boxes all ten are one leaf) and the radii that were chosen for the quintics. `data/frames.xz` has the twelve forms that the text around a certificate has. `program/write_text.py` computes the roots and slopes from the box and writes the text.

The coefficients of the quintic are computed in whole numbers. The roots are found in double precision, those of the quintic step by step as a free library finds them (`program/plain_numbers.py`, whose head names the libraries that it follows; the one function after the GNU C Library stands in `program/from_glibc.py` under its licence, LGPL-2.1-or-later), because the order of the roots matters; those of the cubic by halving and Newton in whole numbers, the largest first. All of them are then rounded to multiples of 2^-36, so the last digits of a processor or a library play no part. In 31 of the texts one number stands exactly between two such multiples as far as double precision can tell, and the published text has the other one; `data/boxes.tsv.xz` names these places.

## Does the same text come out?

Yes. All 49,105 texts were written by this folder and compared with ours by SHA-256. 251 are the same byte for byte, the 48,854 others but for one comment (next paragraph). This run was made with the Python of a plain Debian 13 (3.13.5). The program holds every text against the first 8 digits of its sum; if one differs, a line says so and the exit code is 3.

**Neutral head.** In 48,854 files the first comment named a program and a file of ours. Here it is neutral, with the same number of lines; nothing else is changed. `data/new_sums.tsv.xz` has for each of them the SHA-256 of the text as it stands here and of the text as it was compiled. With the original comment put back, the sums of the compiled texts come out for all of them. It is a plain comment, which Lean does not store, so the compiled files are the same.

## Where the shapes come from

A box was cut in the middle of its longer side wherever a test failed; the shapes are what came out of that. They were read out of the texts.

## Versions and time

Python 3.8 or later with its standard library, nothing else. A text takes about .02 seconds and .3 seconds for reading the tables; all texts together took some ten minutes of one processor. Lean 4.35.0, Mathlib at commit 56a005855ea1. The files read nothing but their imports and start no program.
