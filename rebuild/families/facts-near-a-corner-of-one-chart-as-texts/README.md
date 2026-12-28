# Facts near a corner of one chart: the package K1RE1 without its leaves, as texts

This folder names 49,106 Lean modules that go out as texts, 35 MB packed. They belong to the package `K1RE1` and stand below inputs 24 to 27 of the closing theorem. `MAP.tsv` has six lines, one for each kind of
file, with 49,577 names; 471 of them stand in the library of the release.

**The other 22,087 files of `K1RE1` are its leaves; they are not here.** Their last name ends in `L` and a number, as in `K1RE1.BRD3.E3IN12K3L0057`. The folder `tubes-on-ring-charts` of this release writes them. Nearly
all files of this folder import one.

## What a file says

In the chart K1 three numbers r, eta, v describe the masses near a corner. Near this corner the solutions come in rings of 2, 3 or 5 members. A **leaf** holds up to eight records. A record is a box of r, eta, v and a
tube: centres, radii and an approximate inverse, as whole numbers. The kernel runs the test `tubeBTD` (or `tubeBC`) on them.

* `..F<n>`: in every tube of the leaf `..L<n>` with the same number the members exist (`hTex`).
* `..H<n>`: the kill conditions hold for every member of the tubes of that leaf.
* `..A<n>`: for a leaf of the neck (charts `TRI12R`, `TRI13R`, `GP12ER`), record shape, tube facts, members, kills, and that the record counts for its slot.
* `CL..`, `HL..`: in one leaf of the neck the two classes of records over one box stay apart, and bounds for the hull of their keys.
* `SE..`: records of two different charts of the neck over meeting boxes stay apart.
* The rest joins all this over the covers, or holds the programs that the tests run (`..Kinds`).

The files of `K1REHB2`, `K1REH3`, `K1REFB2` and `K1REF`, in the folder `rings-strips-and-corners-as-texts`, go on from here.

## Why texts

These files are short and follow a few templates, so they pack to almost nothing: less than a kilobyte a file.

## The packs

| pack | bytes | texts |
|---|---|---|
| `facts-near-a-corner-of-one-chart_00.tar.zst` | 35242247 | 49106 |

`packs.tsv` gives the SHA-256; `table.tsv.zst` says for every module the SHA-256 of its text and its pack. A pack is a plain tar file, packed with zstd; the text of the module `A.B.C` is the member `A/B/C.lean`. One text
comes out with

    zstd -dc --long=27 facts-near-a-corner-of-one-chart_00.tar.zst | tar -xf - --occurrence=1 K1RE1/BRD3/E3IN12K3F0057.lean

Three texts lie in `samples/`.

## What Lean reads while it compiles these files

The text and the files that it imports: no text names a program or a data file. The whole package `K1RE1`, with the leaves of the other folder, took some 1,760 processor hours.

## What comes out the same

* Every text was held against its SHA-256 in the list of the release. No comment had to be changed.
* We do not know for every file with which options it was compiled; `-DElab.async=false` is right for most.
