# Records of certified roots: first stages, slabs beside s = 0, and covers (input 3)

A program, grade A: it writes the same text byte for byte. 101,212 Lean files of the family `MonoProd1`; the 13,929 files `MonoProd1.FPN..` of the same family come out of the folder `crossings-behind-first-stages`. As texts these files have 12.5 GB, this folder has 38 MB.

    bash make.sh MonoProd1.RY.Hg.P10000.S00 OUT

writes `OUT/MonoProd1/RY/Hg/P10000/S00.lean`. Python 3 is enough. The folder reads nothing from outside of it.

## What the files say

A record (`dP`) is a certified root of a system of equations in six complex unknowns over a small box of two parameters: centre `pc` and half widths `h` in units of 2^-80, twelve polynomials `P` of degree two in the two parameters (real and imaginary parts of the six unknowns), and a radius for each, `rR` and `rI`. That the roots of a wider certificate `c` do lie there is a hypothesis of the theorems (`TightOK c dP`); the covers below give it.

| names | number | content |
|---|---|---|
| `MonoProd1.R<k>.H<g or z>.P<n>.S<ij>` | 66,567 | first stage: record `P<n>`, quadrant `S<ij>` of its box, for the two signs `G0` and `G1` of three of the unknowns (`RN`: only `G0`). The kernel evaluates a chain of 70 steps in Taylor models of order two over 16 small boxes (`hok1b`) and that wider balls, as a rule one for the whole box, hold them all (`hgc`). `hS1H` and `hS1G` say: for every point of the record there is a number s between 0 and 1 such that the values that later files need lie in the stored balls. `RK`: another chain, with the theorem `hS1K`. 13,423 of these files also close the slab of s from 0 to 0.1, for one sign or both (`kill`) |
| `MonoProd1.WRQ4`, `HRQ<k>`, `RQ<k>` | 2,921 | the same for a part `U<ij>` of a quadrant that was cut again |
| `MonoProd1.FB`, `FC`, `FCQ`, `FT`, `FTP`, `FTE` | 20,030 | one slab of s is closed (`kill`): `FB` from 0.1 to 0.15 or from 0.15 to 0.2295, the others between 0 and 0.1. The stored balls go through a second chain of 907 steps, and the kernel evaluates that one of the clauses of each of 48 conditions holds on every piece of the slab (`hok2b`) |
| `MonoProd1.KCPB..CoverH` | 11,694 | covers: the quadrants of a parent record, or parts of them, cover its box (`hcov`), and the certificate of the parent is tight on each of them (`htight`). Every record also stands in packed form in another module; the file shows that both are the same |

`kill` has the form `RG.RestBoxKillAll (RCF2.EP.cellGPP c dP σ B0 chartK1 Rg)`: for all real masses and every end of a curve of solutions over them, if its normalized point lies over the record `dP` with sign `σ`, with the coordinates of the chart in the box `B0` and the point in the region `Rg`, and none of three special conditions holds, then `GBR9.Red9At` holds for it: positive masses and the other facts listed there lead to a contradiction, so there is no such end. Ends of the three special kinds are treated in other files.

## What the program does

* First stages: `program/first_stage.py` runs the chain (`data/r5htf3h_V1.json`, for `RK` `data/r5htf3hs_V1.json`) on the 16 parts and on the whole box (in 1,302 files the 16 parts keep a ball each, there is none for the whole box), and takes the balls at the places that later files read. All numbers of one table go into one whole number with digits of one width (`BF`, `BG`).
* Slabs: it halves the interval of s until the second chain (`data/k1h5_r5_v1.json`) closes on every piece; the tree of these cuts is all that the search adds to the text.
* Covers: `program/cover.py` writes each record in full, the comparison with its packed form, and, where quadrants were cut again, a tree of cuts of the parent's box that shows the cover.

The arithmetic is in whole numbers. One step rounds a logarithm (three scales, printed in the head of the file). Lean computes everything again; the program is not trusted.

## Files

* `program/write_one.py`: from the name to the text; `--all SUMS LANES` makes every file and compares. `program/first_stage.py`, `program/cover.py`: see above. `program/tm2mir_v1.py`, `gk_tm2_v1.py`, `gk_aa_v1.py`: arithmetic of the Taylor models.
* `data/modules.tsv.xz`: module, setting, number of the record, and for a slab the module of its first stage. `data/settings.tsv`: the 40 settings (which chain, which places, how many parts, which slab, whether it closes). `data/covers.tsv.xz`: the parts of each cover, their packed forms and the theorems that link them to the parent.
* `data/records/`: 61,426 records, 512 in a file: list and line that they come from, label of the root, centre and half widths, coefficients, radii; 848 of them are used only in covers.

The writer was changed while the family grew; the settings here were read out of the texts, and one program writes them all.

## What was compared

All 101,212 files were written by this program, and the SHA-256 of each was held against the published list of the texts that Lean had checked: all are the same, none differs. The machines had AMD processors. Three files lie in `samples/`.

## Time and versions

A file takes one to three seconds, most of it for the chains; all of them some 30 processor hours. Python 3.13.5, nothing beyond the standard library. Lean 4.35.0 and Mathlib as for the whole proof, options in `MAP.tsv`. While it compiles such a file, Lean reads nothing but the imported modules.

## Stored heads

The first comment of every file names a maker and an earlier edition of the program, and some comments use working names; they are part of the published texts and stay.
