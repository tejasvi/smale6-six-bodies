# Certificates by masses and sizes

This folder writes Lean files of two packages: `EKPK.<SET>.B<nnnn>` and `EKPW.<SET>.B<nnnn>`. They are used in input 3, on curve I, by the link files `EKPL.*` and `EKPV.*`.

## What the files say

A **tube** is a small box in three real parameters together with enclosures of eight complex functions over this box: polynomials of degree 6 with a radius for the error. It stands in a file of the package `P55L`, `P55N` or `P55E`. A solution of the equations that lies in the tube has the values of these functions inside the enclosures.

A **certificate** holds the numbers of one tube and a tree of cuts: the box is halved, again where necessary, until on every small box one of two rules excludes a solution with positive masses, for both signs of a square root:

* **masses**: a mass ratio stays inside a half plane that contains no positive number;
* **sizes**: if the mass ratio is positive, the masses and the distances break an inequality that holds for all solutions in question.

| file | theorem | content |
|---|---|---|
| `EKPK` | `c<n> : chk r<n> t<n> = true` | Lean's kernel goes through the tree `t<n>` of the record `r<n>` and finds one of the rules on every small box. The meaning is the library theorem `EKPS.chk_sound` |
| `EKPW` | `c<n> : chkW w<n> r<n> t<n> bo1 = true`, `h<n> : holesW t<n> bo1 = []` | the same for solutions whose two mass ratios lie in given windows `w<n>`: a small box may also be left out because it misses a window. The second theorem says that no small box stayed open |

## How to call it

```
bash make.sh EKPK.WX100.B0000 OUT                      # one file
python3 program/certificates.py --needs EKPK.WX100.B0000   # the tubes whose texts it reads
python3 program/certificates.py --sums WX100 OUT       # writes nothing, prints the SHA-256 of all files of a set
python3 program/certificates.py --list                 # only the names
```

**The texts of the tubes have to be there first.** The program reads the numbers of a certificate out of the Lean text of its tube, at `OUT/P55L/...`, `OUT/P55N/...` or `OUT/P55E/...`. `INPUTS.tsv` and the lists `names/tubes-..` name all 220,611 tubes, in 16 parts (some tubes stand in two of them); the folder `tubes-out-of-boxes-and-rough-zeros` writes them. Which file reads which tubes, one to twenty, stands in the lists `names/needs-..`, because the files do not import their tubes. When one is missing, the program says its name and stops. For the samples the tubes lie in `data/tubes/`.

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing else is read.

## How a file is made

`program/refine.py` is needed for tubes that give a rough zero in place of finished polynomials; Lean refines it while it compiles the tube, and this is the same calculation. `program/search.py` finds the tree. Floating-point numbers only propose the next cut, a half plane or a constant; whether a small box is excluded is decided with whole numbers (`program/poly.py`), in the same steps that Lean's kernel takes. `data/<SET>.tsv.zst` says which tube belongs to which certificate, and for `EKPW` the windows.

One record takes about a tenth of a second for `EKPK` and some seconds for `EKPW`, on one processor.

## The width of the numbers

A certificate packs the 84 coefficients of a function into one large number. Each coefficient has 72 bits. In sets that were made later, a record with larger coefficients gets as many whole bytes a coefficient as it needs. The second number in the first line of a table in `data/` says which of the two rules belongs to the set.

## 48 tubes beside the proof

34 certificates also hold records of tubes that are no longer files of the published proof (the proof does not need these records). The lines with the numbers of these 48 tubes stand in `data/tubes-beside.tsv.zst`; the program takes them from there.

## Same bytes

All 121,556 files were compared with the published list of SHA-256 sums of the Lean texts, and all are the same. This was done in two passes, each over all files. First, every record (2,248,353 in all) was computed from the text of its tube and compared with the record in the published file. Second, every file was written by this program from its records, with the head, the numbering, the windows, the width of the numbers and a new search for every tree, and the whole text was compared. 3,768 of the files were also written in one go from the texts of their tubes, as `make.sh` does it.

The heads of the files name the programs that wrote them first and their maker by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

The search uses floating-point numbers of Python's own `math` module and nothing else, so it does not depend on the kind of processor. The files were made on many different machines.

## Compiling

`lean -DElab.async=false -o B0000.olean B0000.lean`, with one library module (`EKPS.TreeV1`, or `EKPS.WinV1` for windows) and what it imports on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. We did not compile files out of this folder again; the texts are the published ones.

## The files that come as texts

`texts.list` names 20 files: eighteen certificates whose tubes are not all recorded in a table, and the two library modules `EKPW.LinkW1` and `EKPW.WallV1`.
