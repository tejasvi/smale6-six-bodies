# Boxes of the near part, signs minus and plus

This folder writes 87,946 Lean files, all modules whose names begin with `NPAMC2.MPN`. They belong to inputs 24 to 27; the module `G1NPA.TOP.XAV1` stands above all of them.

## What the files say

A box is a product of three intervals for the parameters `w`, `q`, `t`. The files of one box prove one statement together, the constant `piece : RGK1.D3G.PieceC (LeadCoreS 1)` in the file `Piece`: **no configuration of the original problem has its parameters in this box and its distinguished root in the tube of the file `UD`.** Such a configuration would give a solution, with the signs minus and plus, of one of nine kinds of polynomial systems of the near part. These have at most 120 solutions in all. The files enclose 120 solutions over the whole box, each in a tube of its own, show that no two tubes hold the same solution, and find in each tube an expression with a sign that it cannot have for a configuration of the original problem.

| file | content |
|---|---|
| `LU` | the parameter boxes and, for each kind, the expression that ties a tube to the one in `UD`, as packed numbers; no theorem |
| `L0` .. `L9` | twelve solutions each: for every solution one packed record (a tube: a cubic centre curve and radii, as one large number) and one theorem, `ok000` and so on: the kernel evaluates the test on the record and it answers yes |
| `UD` | the tube of the distinguished root, theorem `hUq`: for no point of the box does it hold two different roots |
| `Piece` | the 120 records together, the separation of all pairs of tubes, and the statement `piece` |
| `PH` | only in 599 boxes, see below: the nine expressions in a file of their own |

There are 6,719 boxes. In 599 of them some of the solutions come so close to each other that no tube can hold one of them alone. These are enclosed in pairs by the files `NPMPY.<box>_PNb..`, `NPMPY.<box>_PNcMP..` and `NPMPY.<box>_PNcPP..`, which are not made here; `Piece` imports them and says for each of these solutions which theorem stands for it. `data/outside.tsv` holds this list for each of the 599 boxes, together with the coordinates that are used to separate the tubes.

## The name holds the box

`NPAMC2.MPN.N1.W880_884Q8800_9000T640_672` means w from 880/1024 to 884/1024, q from 8800/10000 to 9000/10000, t from 640/1024 to 672/1024. `1855r2` stands for 1855/2. `N1` and `N2` are the two near relations. The number behind `MPN` or `MPNH` only counts the rounds in which boxes were cut smaller.

## How to call it

```
bash make.sh NPAMC2.MPN.N1.W880_884Q8800_9000T640_672.L3 OUT
```

writes the 13 (or 14) files of that box below `OUT`: 3 MB in about 75 seconds, 6 seconds a file. It needs python3 with numpy, nothing else, and reads only this folder (`INPUTS.tsv`: none). If there is a C compiler, three small programs are built first (exact whole-number arithmetic and the small linear steps); without one the same numbers come out of python, but a box then takes some hours.

`bash make.sh --all OUT 32` writes all 87,946 files with 32 processes: 20 GB, about 150 processor hours in all. `bash make_many.sh NAMES OUT 32` does it for the modules named in the file NAMES, one a line, and computes each box once.

## How it works

1. `data/sN1_d3r6.json` and `data/sN2_d3r6.json` hold the 120 solutions at one point (w, q, t). They are followed to the centre of the box (`pmc_core_v1.py`, floating point).
2. For each solution one tube over the whole box is computed: Newton's method, the Taylor coefficients of the centre curve, an approximate inverse, and radii for which the inclusion test passes. The test itself is done in whole numbers of 2^-80, exactly as Lean does it later (`npa_kt4_core_v1.py`, `npa_kt4_emit_mp_v7.py`).
3. The radius around the distinguished solution is chosen, and all pairs of tubes are separated.
4. The records are brought into the packed form and written (`npa_light_mp_v2.py`, `npa_kt4_emit_mp_v9.py`).

`data/gen_NP_MP_K3.json` holds the polynomial systems of the nine kinds of solutions and the expressions that show that a solution cannot belong to the original problem. The boxes themselves were found by cutting larger ones until steps 2 to 4 succeed; that search over boxes is not needed here, `data/boxes.tsv` is the list of the boxes that came out of it.

## Same bytes on every processor

Steps 1 and 2 use floating point. For a small linear system, for an inverse or a product of small matrices and for powers of the numbers of an array numpy takes other routines on a processor with AVX-512 than on one without, and the last digits differ. Our records were computed on both kinds of processor: with AVX2 only (letter `h` in `data/boxes.tsv`) and with AVX-512 (letter `s`). `program/small_steps.c` writes out the small linear steps of both kinds one by one; `program/lib/small_steps.py` takes the same steps in plain Python where there is no C compiler. Powers occur only while the solutions are followed in step 1. The programs take them with `pow` of the C library, as numpy does without AVX-512; for the letter `s` the table `data/ends.tsv.xz` says how the ends of the paths differed in our own runs, in steps from one floating point number to the next (nearly four numbers in five do not differ, most others by one or two steps; `program/path_ends.py`). So the letter decides and not the processor, and every text comes out with its published SHA-256 sum on any x86-64 processor with a fused multiply-add (since about 2013).

**What was compared.** All 87,946 files were written once more with the programs and tables that lie here, on AMD processors with AVX-512, and each has its published sum (afterwards only a licence notice was added, as a comment, in the head of one program file). 31 boxes drawn by lot were written again with AVX-512 switched off for numpy and its library, ten of them also on an Intel processor and with python 3.13.5: all their files are the same.

Versions: python 3.14.4 (3.13.5 gives the same, tried on ten boxes, 132 files), numpy 2.5.3 with the OpenBLAS that it brings (`pip install numpy==2.5.3`), Linux with glibc 2.41 (2.43 gives the same). Another numpy may give other last digits.

## Heads

The programs are the ones that wrote our files; only paths and comments were changed. The heads of the Lean texts name programs and, in one short word each, their makers. These words have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

Lean reads nothing but these texts and the library while it compiles them. The files `LU` and `L0` .. `L9` do not import Mathlib. In our logs of 694 boxes a file `L` took 12 seconds (at most 21) with 0.7 GB of memory, `LU` 3 seconds at most, `UD` 6 to 9 seconds, `Piece` 20 to 45 seconds with up to 9 GB. Options: field 5 of `MAP.tsv`.
