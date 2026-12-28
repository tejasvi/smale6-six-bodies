# The lists of all files of the proof

The full proof is a set of compiled Lean files. The compiled files (127 TB) are not part of this release. They are
kept by the author for the time being; their names and SHA-256 sums are fixed by the list in the Zenodo record, so
that any file can be recognized later. A second list gives the imports of every file. The lists are in the Zenodo
record https://doi.org/10.5281/zenodo.25666396, in 16 parts each, 7.2 GB together:

| files | contents |
|---|---|
| `files.01.tsv.zst` to `files.16.tsv.zst` | one line a file: the name of the module, a tab, the SHA-256 sum of the compiled file; names in rising order (order of the bytes) |
| `imports.01.tsv.zst` to `imports.16.tsv.zst` | one line a file: the name of the module, a tab, its direct imports among the files of the list, separated by commas; imports of Lean and Mathlib are left out |
| `PARTS.tsv` | for each part the first and the last name in it, and the number of files |

The list holds 152,435,735 files. 1,505 of them were made last: the computations of `short-proofs` over the definition
files of the full proof, a part of the computation of input 6 without its four conditions that Y_1, Y_2, Y_3 and Y_4
are not 0, the lemmas that join them to the rest, and the closing text itself.

Forty modules consist of more than one compiled file. For them the list gives the sum of the `.olean` file, and
`further_files.tsv` in this folder the sums of the 83 other files (`.olean.server`, `.olean.private` and `.ir`).

Module names are arbitrary labels. The modules of Lean and Mathlib are not in the list; they are fixed by the two
commits in `README.md`.

## What the lists are good for

* Any file of the proof can be recognized by its sum.
* Whether the lists fit together can be checked by anybody: every import is a file of the list, and there is no
  circle. This does not show that a file has the sum or the imports that the list gives.
* Names can be drawn by lot, and all files can be found that have to be there before a given file can be checked.

`lists.cpp` does these three things. It needs a C++ compiler, `zstd` and the shell `bash`:

```
g++ -O2 -std=c++17 -o lists lists.cpp
./lists check  <(zstd -dc files.*.tsv.zst) <(zstd -dc imports.*.tsv.zst)
./lists below  KitesJoin <(zstd -dc files.*.tsv.zst) <(zstd -dc imports.*.tsv.zst) > below.tsv
./lists sample 100 2027 <(zstd -dc files.*.tsv.zst)
```

`check` and `below` need about 25 GB of memory and some ten minutes, `sample` almost no memory. `KitesJoin` is the
module of the full proof that holds the short proof of the kites; 5,387 files are at or below it. The answer of
`check` for the lists of this release:

```
files 152435735
imports of files of the list 1240973617
no circle; longest chain of imports 1131, ends at N6Final.SixBodiesW4
imports of modules outside the list 0, different ones 0
files that no other file imports 1: N6Final.SixBodiesW4
```
