# The computations for six inputs, over Mathlib alone

The proof of the main theorem reduces it to a list of statements about the ends of curves of central configurations.
Most of this list rests on statements with long computations. There are 39 of them, and the closing text of this
release needs 23. The 39 are called *inputs* ([`inputs`](../inputs)). For six of them the whole computation is here,
from the definitions to the last number, over Mathlib alone. Together these six are two of the eighteen cases in Table
2 of the paper: input 32 is the line "88 (II)", and the other five together are the line "88 (III), X, Y kites". All
six concern diagram 88 of Chang and Chen (class 127 of the files): four bodies and a pair move apart in complex space,
and the four bodies are, to leading order, a complex central configuration of their own.

| folder | inputs | configurations of the four bodies | last theorems |
|---|---|---|---|
| [`kites`](kites) | 34, 36, 37, 38, 39 | kites: two bodies with conjugate positions, two on the axis | `KitesV1.h34`, `h36ne`, `h36eq`, `h37`, `h38`, `h39` in `texts/KitesLast.lean` |
| [`input32`](input32) | 32 | four bodies on two real null lines | `P32F.input32` in `texts/Input32.lean`, `P32F.partB` in `texts/InputPartB.lean`, `P32F.input32_all` in `Input32All.lean` |

## What is proved here, and what is not

| input | theorem here | statement | from there to the input |
|---|---|---|---|
| 34 | `KitesV1.h34` | `DegB2.DegKiteCoreN` | it is the input |
| 37 | `KitesV1.hKiteMx` (from `h37`) | `∃ c, CensusHiMx c ∧ EndLoMx c` | it is the input |
| 38 | `KitesV1.hKiteOO` (from `h38`) | `∃ c, CensusHiOO c ∧ EndLoOO c` | it is the input |
| 32 | `P32F.input32_all` | `CaseOnF .. X` for every condition `X` on the region | the input is the conjunction of six such cases, each with a condition `X` of its own ([`INPUT_32`](../inputs/INPUT_32_c127c6_resid.txt)) |
| 36 | `KitesV1.h36ne`, `KitesV1.h36eq` | `R3W5.PK4EENeN`, `R3W5.PK4EEEqN` | the lemma `R3W5.r3w5_of_pk4N` of the full proof, **not in this folder** |
| 39 | `KitesV1.h39` | `DC66.PK4A3NPCX` | the lemmas `DC66.pk4A3NPX_of_NPC`, `pk4A3NX_of_NP`, `pk4A3X_of_N` and `r3a3_of_pk4A3X` of the full proof, **not in this folder** |

The inputs 36 and 39 speak about curves of configurations of six bodies near an end. What is proved here is the
statement about the leading coefficients of such a curve, that is, about four bodies; it carries the whole
computation. The lemmas in the last column pass from the curve to its leading coefficients. They need the definitions
and the theory of curves of the full proof, some 4,700 compiled files, and are not in this repository.

The closing text of this release uses exactly these computations. In the full proof they stand over its own definition
files, from which the definitions here are copied.

The definitions stand in `kites/texts/LKiteDefs.lean` and `input32/texts/L32Defs.lean`. They are copied word for word
from the full proof, with the same names; the printed statements in [`inputs`](../inputs) show the same definitions as
Lean prints them out of the compiled files of the full proof.

## Building

In each folder:

```
lake exe cache get      # the compiled Mathlib
lake build
```

`lake exe cache get` downloads about 0.5 GB and fills 7.3 GB of disk space in the folder; all three folders use the
same Mathlib, so `.lake/packages` can be moved from one folder to the next. The compiled files of `kites` take 1.0 GB
more, those of `input32` 1.2 GB. For a single file Lean needs up to 11.4 GB of memory, a part of it for the files of
Mathlib, which all processes share. The times were measured on one machine; beside other work the same build took a
quarter longer. If the machine runs out of memory, build with fewer files at a time, for instance `LEAN_NUM_THREADS=2
lake build`; a second `lake build` goes on where the first one stopped. With 24 files at a time the build of `kites`
did not fit into 96 GiB: one file was stopped with exit code 137, and a second `lake build` with 6 at a time finished
it.

At the end Lean prints the last theorems and their axioms:

```
'KitesV1.h34' depends on axioms: [propext, Classical.choice, Quot.sound]
...
P32F.input32 : MinkK2.Vx.CaseOnF C127Asm.epsMT_pmmppp 1 (-1) 1 1 (-1) fun x => True
'P32F.input32' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Notes

* [`kites/PROOF.md`](kites/PROOF.md), [`PROOF_TYPES.md`](kites/PROOF_TYPES.md),
  [`PROOF_ENGINE.md`](kites/PROOF_ENGINE.md): from the kite to three real parameters and one equation, the possible
  shapes of a kite, and the boxes and tests that the kernel runs.
* [`input32/PART_A.md`](input32/PART_A.md), [`STRIP.md`](input32/STRIP.md): the proof without boxes that confines the
  configurations to a thin strip, in Lean in the files `PartA0` to `PartA8`, and the tiles on the strip.
  [`MAP.md`](input32/MAP.md) gives the Lean name and line of every step.

A box is a set of parameters on which one enclosed solution, or a sign, is certified with polynomials in whole
numbers. The programs that found the boxes are not here, and nothing depends on them: a wrong box makes a test of the
kernel fail.
