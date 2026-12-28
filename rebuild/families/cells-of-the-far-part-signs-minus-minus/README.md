# Cells of the far part, signs minus and minus

This folder writes 33,826 Lean files, all modules whose names begin with `NPAMC2.V4R.`, `NPAMC2.V4RR.` and `NPAMC2.V4L.`. They belong to inputs 24 to 27; the module `G1NPA.TOP.MAV1` stands above all of them.

## What the files say

A cell is a product of three intervals for the parameters `w`, `q`, `t`. The files of one cell prove one statement together, the constant `piece : RGK1.D3G.PieceC (LeadCoreS 1)` in the file `Piece`: **no configuration of the original problem has its parameters in this cell and its distinguished root in the tube of the file `UD`.** Such a configuration would give a solution, with the signs minus and minus, of one of the polynomial systems of the far part. These have at most 120 solutions in all. The files enclose 120 solutions over the whole cell, show that no two tubes hold the same solution, and find in each tube an expression with a sign that it cannot have for a configuration of the original problem.

| form | cells | files of a cell |
|---|---|---|
| `V4R` | 2,431 | `B0` .. `B7`: fifteen solutions each, with the tube (a cubic centre curve, an approximate inverse, radii) and the tests on it, one theorem for each test; `UD`: the tube of the distinguished root; `Piece`: all tubes together, their separation, and the statement `piece` |
| `V4RR` | 33 | the same, with a wider tube around the distinguished root |
| `V4L` | 327 | the light form: `L0`, `L1`, ..: up to fifteen solutions each, one packed record and one test for each; `LU`, `PH`: the expressions that tie a tube to the one in `UD`; `B0`, `B1`, ..: what the records mean; `UD`, `Piece` as above. Where a tube over the whole cell does not pass, the cell is cut into four or eight parts for that solution |

`FmK111.P1900` is the number of a cell in our lists: `Fp` and `Fm` are the two far relations, and `K111` means that the interval in `w` begins at 111/128 or less than 1/128 above it. The box itself stands in `data/cells.tsv`.

## How to call it

```
bash make.sh NPAMC2.V4R.FmK100.P3500.B0 OUT
```

writes all files of that cell below `OUT`: 9 MB in about one minute for `V4R`, 6 seconds a file; two to five minutes for a cell `V4L`. It needs python3 with numpy, nothing else, and reads only this folder. If there is a C compiler, three small programs are built first (exact whole-number arithmetic and the small linear steps); without one the same numbers come out of python, but a cell then takes an hour and more.

`bash make.sh --all OUT 32` writes all 33,826 files with 32 processes: 24 GB, about 80 processor hours in all. `bash make_many.sh NAMES OUT 32` does it for the modules named in the file NAMES, one a line, and computes each cell once.

## How it works (`program/cell.py`)

1. `data/start/` holds the 120 solutions at 35 points (w, q, t). They are followed to the centre of the cell, along three paths as a check (`lib/mc2_seeds_v1.py`, floating point).
2. For each solution a tube of order 2 over the box is computed (`lib/npa_tm2_gen_v1.py`), and from it one of order 4 with the expression that shows that the solution cannot belong to the original problem (`lib/npa_mf2_kt4pre_v3.py`). The tests are done in whole numbers of 2^-80, exactly as Lean does them later.
3. The radius around the distinguished root is chosen, all pairs of tubes are separated, and the texts are written: `lib/writer_1.py` .. `writer_4.py` for `V4R` and `V4RR`, `lib/npa_emit_fmv4m_v4el1.py` for `V4L`. The four stages of the first writer write the same numbers; they differ in the proof lines, which became faster step by step.

`data/cells.tsv` has one line for each cell; the function `cells` in `program/cell.py` explains its fields. `data/gen_FP_MM.json` and the two files beside it hold the polynomial systems of the kinds of solutions and the expressions that exclude them. The cells were found by cutting larger ones until all steps succeed; that search is not needed here.

## Same bytes on every processor

Steps 1 and 2 use floating point. For a small linear system, for an inverse or a product of small matrices and for powers of the numbers of an array numpy takes other routines on a processor with AVX-512 than on one without, and the last digits differ. Our records were computed in three portions for each cell (solutions 0 to 39, 40 to 79, 80 to 119), on both kinds of processor: with AVX2 only (letter `h`) and with AVX-512 (letter `s`). The table has one letter for each portion, and `cell.py` computes each portion in a process of its own. `program/small_steps.c` writes out the small linear steps of both kinds one by one; `program/lib/small_steps.py` takes the same steps in plain Python where there is no C compiler. Powers occur only while the solutions are followed in step 1. The programs take them with `pow` of the C library, as numpy does without AVX-512; for the letter `s` the table `data/ends.tsv.xz` says how the ends of the paths differed in our own runs, in steps from one floating point number to the next (about half of the numbers do not differ, most others by one or two steps; `program/path_ends.py`). So the letter decides and not the processor, and every text comes out with its published SHA-256 sum on any x86-64 processor with a fused multiply-add (since about 2013).

**What was compared.** All 33,826 files were written once more with the programs and tables that lie here, on AMD processors with AVX-512, and each has its published sum (afterwards only a licence notice was added, as a comment, in the head of six program files). 29 cells drawn by lot were written again with AVX-512 switched off for numpy and its library, thirteen of them also on an Intel processor and with python 3.13.5: all their files are the same.

Versions: python 3.14.4 (3.13.5 gives the same, tried on 13 cells, 178 files), numpy 2.5.3 with the OpenBLAS that it brings (`pip install numpy==2.5.3`), Linux with glibc 2.41 (2.43 gives the same). Another numpy may give other last digits.

## Heads

The programs are the ones that wrote our files; only paths and comments were changed. The heads of the Lean texts, and one comment line in the files `Piece` of `V4L`, name programs and, in one short word each, their makers. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean reads nothing but these texts and the library while it compiles them. In our logs of 65 cells `V4R` a file `B` took 44 seconds (at most 69) with 8 GB of memory, `UD` 6 seconds, `Piece` 38 seconds with 9 GB; of 23 cells `V4L` a file `L` took 7 seconds (at most 12) with 0.8 GB, `B` 3 seconds (at most 26), `Piece` one minute (at most four) with up to 21 GB. The files of `V4R` that come from the stages 1 to 3 of the writer (field 7 of `data/cells.tsv`) were compiled with `-j 1 -DElab.async=false`, those of stage 4 and all of `V4L` also with `-Dweak.linter.all=false`. The proofs of the stages 2 and 3 try a fast form of a test first and the plain one after it (`first | .. | ..`); without the last option Lean stores a warning about the part that is never reached, and the compiled file then holds the path of the text.
