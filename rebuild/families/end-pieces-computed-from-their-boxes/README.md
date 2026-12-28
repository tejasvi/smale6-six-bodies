# End pieces, computed from their boxes

This folder writes 214,235 Lean files, byte for byte: 8.1 GB of text out of tables of 102 MB. They are the package `P1B4H1` without the 9,987 files `S0L`, which the folder `tiles-in-further-charts` writes, and without the 29 files of definitions and general theorems that stand in the library. All of them are used in input 33, below the theorem `D3ASM1.LastThmR23`.

## What the files say

The place where some bodies run off is cut into end pieces, small boxes of the masses. Four numbers `y0 .. y3` satisfy four quadratic equations, `y_i^2` = the sum over `j` other than `i` of `m_j y_j`, with masses `m = (1, t1, t2, n)`; they have fifteen solutions other than 0. (This is the first of five classes of such equations; in the others cube roots of unity stand as factors, and files of other packages settle them.) A body can run off only where the sum of all `m_j y_j^3` is zero as well. Near an end piece this happens on a sheet, where the mass `n` is a function of `t1` and `t2`. A piece is therefore cut into layers beside this sheet: `n = A0 + A1 t1 + A2 t2 + u`, with `u` in one interval for each layer.

| names | files | content |
|---|---|---|
| `EPX.<piece>_M`, `_N<k>`, `_P<k>` | 103,842 | the middle layer, and the layers below and above it, each twice as thick as the one before. All fifteen solutions over the box, each with a **record**: centre, slopes, radii, a near-inverse `Y` of the derivative, an integer matrix `Z` that shows `Y` to be injective, and what excludes the solution. In `M` one solution stays, the one that lies on the sheet. The kernel computes all tests (`certOKP`, `certOKEP`: `decide +kernel`) |
| `EPU.<piece>_L..` | 12,580 | the same for layers further out |
| `GAP..`, `GAPS..` | 448 | the same for thin layers that close the gaps between the layers of a piece |
| `EPX.<piece>_X` | 9,877 | the box of the sheet: `y0 .. y3` and `n` over the box of `t1`, `t2`. It holds exactly one zero, and it holds the record that stayed in `M` |
| `EPX.<piece>_F<k>` | 41,350 | the link to one leaf of the neighbouring cover: a certificate `DT` of thirteen unknowns over the box of the leaf, and the tests that its box lies in the fattened leaf and in the box of the sheet |
| `EPX.<piece>_R`, `_EI`, `_EO`, `_G`; `EPU.<piece>_Z`, `_ZE`; `EPH`, `EPW`, `GAPW`; faces | 46,125 | the parts of a piece put together |
| `CertPX`, `S0EndX`, .. | 13 | joins and general statements, written by a person |

## How to call it

```
bash make.sh P1B4H1.EPX.P2S0A00659_M OUT       # one file: OUT/P1B4H1/EPX/P2S0A00659_M.lean
bash make.sh --all OUT 16                      # all files, 16 processes
bash make.sh --names                           # the names of all files
bash make.sh --check SUMS.tsv 16               # writes nothing, compares SHA-256 sums (name TAB sum)
```

It needs Python 3 with numpy and mpmath (`PYTHON=/path/to/python3` names another Python), and nothing outside this folder. A single file takes one to four seconds, all files together some fifteen hours of one processor.

## The tables

* `data/forms.json.xz`: the wording of the files. Files of one kind differ only in names and numbers, and in a sign or a list here and there: 2,885 forms, with marks where a value stands.
* `data/lines.xz`: one line a file: name, number of its form, its values, and a mark for each block that is not stored. The lines are sorted by name and cut into 72 blocks, each a stream of its own (`xz -dc` opens the whole file); `data/index.json` says where a block begins.

`program/forms.py` has the rules, `program/blocks.py` and `program/solutions.py` compute, `program/make.py` reads the tables and writes.

## What is computed, and what is stored

* **The 1,798,260 records** (`program/solutions.py`). Computed are the centre, the slopes, the near-inverse `Y`, the matrix `Z`, the number of the largest coordinate and the direction of the sum of all `m_j y_j^3`. The solutions are found by following paths from sixteen known start points, then made exact to 50 digits, and the numbers are rounded from these. Stored are the box and the three numbers of the sheet, the order in which the solutions stand in the file, **the radii** (eight whole numbers a record), and by which of two ways a solution is excluded: by that direction (`.g`), or by its smallest and its largest coordinate (`.r`).
* **The boxes of the sheet** (`sheet_box` in `program/blocks.py`): out of the record that stays in `M`; the ten radii are stored.
* **The certificates of thirteen unknowns** (`sheet_point`). Stored are the centre and the slopes, 39 double numbers, and the 26 radii; the near-inverse and `Z` are computed.

No test of Lean's kernel is computed here: the radii and the ways of exclusion were found by the makers' programs with such tests, and Lean checks them again in every file. Which boxes, layers and leaves to take came out of a search in floating point, which is not part of this folder either.

## The same bytes on every machine

The paths are followed in double precision with numpy; they only lead to a solution, whose digits come from mpmath with 50 digits, and the order of the solutions is stored. The Jacobian of a sheet box or a sheet point is computed with sums and products of double numbers, one after the other. So the bytes do not depend on the processor: 1,640 files by lot came out the same with the routines for processors without AVX-512.

**Checked.** All 214,235 files were computed out of this folder alone and compared with their SHA-256 sums: all are the same. The tables were taken out of the texts.

## What does not repeat to the byte

Nothing known. The first comment of a file names the program that wrote it first, and its maker; Lean keeps it inside the compiled file, so it stays as it is.

## Versions

Python 3.14.4, numpy 2.5.3, mpmath 1.3.0, with and without gmpy2 (with it a file takes less than half of the time). Lean 4.35.0, Mathlib at commit 56a005855ea1.
