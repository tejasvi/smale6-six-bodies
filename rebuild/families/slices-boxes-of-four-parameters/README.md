# Slices: boxes of four parameters

These are texts, not a program: 48,767 Lean files of the package `P1CLS1H` (`texts.list`) and 24 files of general theorems and definitions (`library.list`). Each has its SHA-256 in the list of the Lean sources; `MAP.tsv` says what a file states. They stand below the closing file `CaseIpB2SliceFinalTop_v14`.

Packed they take about 3.4 GB, some 70 KB a file (measured on 91 files drawn from eight charts; packed together with a long window).

## What a file says

One part of the proof runs over two real numbers `sg` and `s` and a complex number `p`; the other quantities of a chart are functions of these, up to the choice of a cube root. So the ground of a chart is a region of four real parameters: `sg`, `s`, and the real and the imaginary part of `p`. All numbers are integers in units of 2^-40.

* `P1CLS1H.GB.<chart>Defs`: the test of one box in integer interval arithmetic, and a tree of splittings with a kind of exclusion at every leaf; `<chart>Sound`: if the test of a tree gives `true`, the equations of this chart have no solution at a point of the box that meets the conditions of its theorem `boxClosed_GB<chart>_sound`: `p` (in some charts another complex coordinate in its place) lies in a disc of stated radius around 0, and further conditions of the chart hold (most of them say where it is used); `<chart>Split`, `<chart>Grid2`: two halves give the whole, and the list of the large boxes (*units*);
* `P1CLS1H.GB.<chart>K.M<unit>P<part>` (and `..S<n>`): pieces of a unit. Each theorem `q<unit>_<piece>` names a box and a tree, written as one large number, and the kernel evaluates the test (`by decide +kernel`);
* `P1CLS1H.GB.<chart>K.M<unit>` (and `..B<n>`): the unit put together from its pieces, along the splittings above them (`units_<unit>`);
* the other files: the regions that the units of a chart cover, and the joins of the charts up to the closing theorem of this part.

## Where the numbers come from

The trees were searched by a program that halves a box along one of the four axes until a test excludes it. They are not smaller than these texts: in the one unit that was compared the packed tree files took 32 MB and the packed texts 19 MB. The texts hold everything that Lean needs.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. The piece and unit files set `Elab.async` to false themselves; with which options of the command line the other files were compiled is not known to the author of this page: the question mark in `MAP.tsv`.

## What does not repeat to the byte

Nothing known for the texts. The first comment of the piece files names the program and the place of the trees; it is a plain comment and does not enter the compiled file.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 48,791 files 24 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
