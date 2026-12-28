# End pieces near the escape surface, computed from their boxes

This folder writes 14,295 Lean files, byte for byte: some 710 MB of text out of tables of 9 MB. They are the files of the package `B4ER1` that hold records and certificates; the 586 files `S0L` are written by the folder `tiles-in-further-charts`, the other 48,797 files of the package go out as texts in `end-pieces-near-the-escape-surface-as-texts`. All are used in input 33, below the theorem `D3ASM1.LastThmR23`. The folder `end-pieces-computed-from-their-boxes` does the same for the package `P1B4H1`, with the same programs.

## What the files say

The place where some bodies run off is cut into end pieces, small boxes of the masses. Four numbers `y0 .. y3` satisfy four quadratic equations, `y_i^2` = the sum over `j` other than `i` of `m_j y_j`, with masses `m = (1, t1, t2, n)`; they have fifteen solutions other than 0. (This is the first of five classes of such equations; in the others cube roots of unity stand as factors, and files of other packages settle them.) A body can run off only where the sum of all `m_j y_j^3` is zero as well. This happens on a surface, where the mass `n` is a function of `t1` and `t2`. A piece is cut into layers beside this surface: `n = A0 + A1 t1 + A2 t2 + u`, with `u` in one interval for each layer.

| names | files | content |
|---|---|---|
| `EPU.<piece>_L<k>` | 5,027 | a layer that does not meet the surface. All fifteen solutions over the box, each with a **record**: centre, slopes, radii, a near-inverse `Y` of the derivative, an integer matrix `Z` that shows `Y` to be injective, and what excludes the solution. The kernel computes all tests (`certOKP`: `decide +kernel`) |
| `EPX.<piece>_M`, `_N<k>`, `_P<k>` | 6,263 | the same for a piece that the surface crosses: the middle layer (`M`, where one solution stays, the one on the surface: `certOKEP`), and the layers below and above it |
| `GAP.<piece>_GAP` | 20 | the same for eight thin layers that close the gaps between the layers of a piece |
| `EPX.<piece>_X` | 586 | the box of the surface: `y0 .. y3` and `n` over the box of `t1`, `t2`. It holds exactly one zero, and it holds the record that stayed in `M` |
| `EPX.<piece>_F<k>` | 2,399 | the link to one leaf of the neighbouring cover: a certificate `DT` of thirteen unknowns over the box of the leaf, and the tests that its box lies in the fattened leaf and in the box of the surface |

## How to call it

```
bash make.sh B4ER1.EPX.NT1TGA00164_M OUT       # one file: OUT/B4ER1/EPX/NT1TGA00164_M.lean
bash make.sh --all OUT 16                      # all files, 16 processes
bash make.sh --names                           # the names of all files
bash make.sh --check SUMS.tsv 16               # writes nothing, compares SHA-256 sums (name TAB sum)
```

It needs Python 3 with numpy and mpmath (`PYTHON=/path/to/python3` names another Python), and nothing outside this folder. A single file takes one to four seconds, all files together one and a half hours of one processor.

## The tables

* `data/forms.json.xz`: the wording of the files. Files of one kind differ only in names and numbers, and in a sign or a list here and there: 46 forms, with marks where a value stands.
* `data/lines.xz`: one line a file: name, number of its form, its values, and a mark for each block that is not stored. The lines are sorted by name and cut into 5 blocks, each a stream of its own (`xz -dc` opens the whole file); `data/index.json` says where a block begins.

`program/forms.py` has the rules, `program/blocks.py` and `program/solutions.py` compute, `program/make.py` reads the tables and writes.

## What is computed, and what is stored

* **The 171,390 records** (`program/solutions.py`). Computed are the centre, the slopes, the near-inverse `Y`, the matrix `Z`, the number of the largest coordinate and the direction of the sum of all `m_j y_j^3`. The solutions are found by following paths from sixteen known start points, then made exact to 50 digits, and the numbers are rounded from these. Stored are the box and the three numbers of the surface, the order in which the solutions stand in the file, **the radii** (eight whole numbers a record), and by which of two ways a solution is excluded: by that direction (`.g`), or by its smallest and its largest coordinate (`.r`).
* **The boxes of the surface** (`sheet_box` in `program/blocks.py`): out of the record that stays in `M`; the ten radii are stored.
* **The certificates of thirteen unknowns** (`sheet_point`). Stored are the centre and the slopes, 39 double numbers, and the 26 radii; the near-inverse and `Z` are computed.

No test of Lean's kernel is computed here: the radii and the ways of exclusion were found by the makers' programs with such tests, and Lean checks them again in every file. Which boxes, layers and leaves to take came out of a search in floating point, which is not part of this folder either.

## The same bytes on every machine

The paths are followed in double precision with numpy; they only lead to a solution, whose digits come from mpmath with 50 digits, and the order of the solutions is stored. The Jacobian of such a box or point is computed with sums and products of double numbers, one after the other. So the bytes do not depend on the processor: 700 files by lot came out the same with the routines for processors without AVX-512.

**Checked.** All 14,295 files were computed out of this folder alone and compared with their SHA-256 sums: all are the same. The tables were taken out of the texts.

## What does not repeat to the byte

The 20 files `GAP` have a head comment without some words on our work that stood there; Lean keeps such a head, so their compiled files have other bytes too. `data/new_sums.tsv` has the SHA-256 of the text of this folder and of the text as it was compiled. All other texts have the sum of the list of the Lean sources. The first comment of a file names the program that wrote it first, and its maker; Lean keeps it inside the compiled file, so it stays as it is.

## Versions

Python 3.14.4, numpy 2.5.3, mpmath 1.3.0, with and without gmpy2. Lean 4.35.0, Mathlib at commit 56a005855ea1.
