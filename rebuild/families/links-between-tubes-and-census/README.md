# Links between tubes and the census

This folder writes 119,424 Lean files: 114,803 modules `EKSL.Ev.*` and 4,621 modules `TCL.*`. They are used in input 3, in the count of all solutions over a region of the masses, by the modules `R0CEN.*`, `SFCR.*`, `C1MS.*` and others below `RCSA1.Slice.FillLV16`. 1,332 more files of the package `EKSL` come as texts (see the end of this page).

## What the files say

A **tube** is a small box in three real parameters with enclosures of six complex functions over it: polynomials, packed into large numbers, with a radius for the error. Its own file proves that over every point of the box exactly one solution of the equations lies in the tube. The files of this folder read off from a tube what the count needs. For each tube they contain

| name | content |
|---|---|
| `cRe`, `cIm`, `bRe`, `bIm`, `R` | a rectangle for each of the six functions, in plain whole numbers |
| `hcRe`, `hcIm`, `hbRe`, `hbIm` | the numbers of the rectangles follow from the packed polynomials and the radii (evaluated by Lean's kernel) |
| `hrectH` | at every point of the box, the six numbers of a solution that lies in the tube lie in these rectangles |
| `td` | the tube as one object |
| `bx` | its box in the units of the count |
| `hn0` .. `hn2`, `hp..`, `hA`, `hE`, .. | numbers that stand in a denominator are not zero on the box |

A tube for which one of the last statements cannot be read off from its rectangles is left out of the file.

## How to call it

```
bash make.sh EKSL.Ev.C0F0.B000 OUT                 # one file
python3 program/links.py --needs EKSL.Ev.C0F0.B000     # the tube module whose text it reads
python3 program/links.py --list                    # only the names
```

**The text of the tube module has to be there first.** The program reads the numbers out of the Lean text of the tubes, at `OUT/<path of the module>.lean`. The tubes are the packages `SMT`, `PK2` (`PK2.R0T..`, `PK2.SP1PWS..`), `R0O..`, `R0OS`, `R0Coll` and `TCP`; the folders of these packages write them. `INPUTS.tsv` says which folder gives which of the 119,384 tube texts, and the lists in `names/` name them all. When a text is missing, the program says its name and stops. For the samples the tubes lie in `data/tubes/`.

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing else is read. A file takes a tenth of a second to one second.

## The data

`data/names.tsv.zst` lists the files, each with the edition of the first program that wrote it: 0 to 6 for tubes in the ordinary coordinates, c for the tubes beside a collapse. The editions differ in a few words of the text and in which tubes they accept; `program/links.py` says how. The edition was read out of each published text and confirmed by writing that text again. `data/charts.tsv` lists eleven systems of coordinates whose names do not say how they are scaled. All other numbers come from the tubes, by exact arithmetic with fractions.

## Same bytes

All 119,424 files were written with this program from the texts of the tubes and compared with the published list of SHA-256 sums of the Lean texts: 119,424 are the same. Nothing in the texts depends on the machine, the time or the order.

The heads of the files name the program that wrote them first and its maker by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean -DElab.async=false -o B000.olean B000.lean`, with the tube module and the library modules `PK2L.AbsEncV1`, `EKSL.L.BaseV1` and, for tubes beside a collapse, `EKSL.L.CollIvV1` on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. We did not compile files out of this folder again; the texts are the published ones.

## The files that come as texts

`texts.list` names 1,332 files: 1,044 modules `EKSL.EvQ.*` (links of another kind of tube, by another small program) and 288 modules written by a person or once by a program: the coordinates (`EKSL.CE.*`, `EKSL.CQ.*`), the lemmas (`EKSL.L.*`, `EKSL.Glue*`, `EKSL.Tube*` and others) and `EKSL.Ev.TsLibR0V1`.

In three of them (`EKSL.TubeCollV1`, `EKSL.TubeExWV1`, `EKSL.TubeSlotV1`) a few working notes were taken out of the head. Lean keeps a head inside the compiled file, so the compiled files of these three have other sums than the published ones; the definitions, statements and proofs are unchanged.
