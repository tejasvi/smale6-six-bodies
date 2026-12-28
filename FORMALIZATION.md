# From the paper to the Lean files

This page leads from the statements of the paper to their names in Lean. `closing-text/MainAllMassesW4.lean` is the
text that puts everything together; `inputs/` holds the 39 numbered statements on which most of the residual list
rests, and `other-fields/` the other statements of the list, all as Lean prints them. Long computations stand behind
most of them.

The names of modules, definitions and theorems are arbitrary labels.

## The main theorem

| in words | Lean |
|---|---|
| For all positive masses the planar six-body problem has finitely many central configurations up to similarity | `N6Final.AllMassesW4.mainTheorem6_all_masses : C133N6.MainTheorem6` |
| The same, with body 0 at 0 and body 1 at 1 | `N6Final.SixBodiesW4.six_bodies` |
| The same for the classes modulo translation, rotation and scaling | `N6Final.SixBodiesW4.six_bodies_classes` |
| There are only finitely many classes of relative equilibria | `N6Final.SixBodiesW4.six_bodies_smale` |

The definitions are in `statement/C133N6/StatementV1.lean`. `statement/STATEMENT6.lean` proves, over Mathlib alone,
that the sentence is the textbook one:

| theorem | what it says |
|---|---|
| `STATEMENT6.forced`, `STATEMENT6.inner` | in the sentence the factor is positive and the centre is the centre of mass; the condition is the usual definition of a central configuration |
| `STATEMENT6.norm_form` | the sentence holds exactly when, for all positive masses, only finitely many central configurations have body 0 at 0 and body 1 at 1 |
| `STATEMENT6.classes`, `classes_mirror` | the same for the classes, mirror images counted apart or as one |
| `STATEMENT6.rot`, `smale` | central configurations are the figures that solve Newton's equations when they turn with constant speed |
| `STATEMENT6.hexagon` | six equal masses in a regular hexagon are a central configuration, so the sentence is not empty |

## Numbers of bodies and diagrams

The Lean files number the bodies 0 to 5 and the classes of diagrams 0 to 190. The paper numbers the bodies 1 to 6 and
uses the diagram numbers of Chang and Chen (arXiv:2303.02853, 1 to 117). The folder `dictionary/` translates between
them: for each of the 191 classes the strokes and circles, the published number or the rule that excludes the class
from the published list, and the renaming of the bodies that carries the class into the published drawing. The long
computations belong to these classes:

| class of the files | diagram | clusters that move apart |
|---|---|---|
| 3, 128 | 7, 11 | triangles whose forces cancel |
| 25 | 47 | a triangle and three strokes |
| 127 | 88 | four bodies and a pair |
| 133 | 98 | two triangles |
| 143, 146, 147 | 66, 29, 94 | four bodies and a triangle that share one body |

Seven cells of the classes 116, 167, 172 and 173 (diagrams 101, 30, 102 and 117) need a computation of their own. The
other cells that the tables leave open are excluded one by one or with their whole diagram; `cells/OTHER_CELLS.tsv`
names the reason and the theorem for each.

Some ends of the classes 167, 169 and 170 (diagrams 30, 43 and 58) are not excluded one by one: the proof shows that
they cannot be the only ends of a curve, because their exponents do not balance (theorem
`L8.Final.off170PlaceExists`).

## The parts of the proof

| part | Lean |
|---|---|
| tables of the cells of all 191 classes, with certificates checked by the kernel | `N6Final.W4R.fused_tables` |
| the main theorem from the cells that the tables leave open | `N6Final.W4R.mainTheorem6_of_tables` |
| the open cells sorted into families: classes 3 and 128, class 147, the other open cells | `N6Final.W4R.ResidualFamilies` |
| the residual list, one field for each statement that is left | `N6Final.W4NR.ResidualAllMassesV18N` |
| every field of the list is a theorem | `N6Final.AllMassesW4.residual_closed` |

## The inputs

39 statements with long computations are called *inputs* and are numbered 1 to 39. The closing text of this release
needs 23 of them: 1 to 6, 20, 22 to 27 and 30 to 39; for 32, 34 and 36 to 39 it uses the computations of
[`short-proofs`](short-proofs). Of the 41 fields of the residual list 27 rest on these inputs, some on several. Some
of these 27 fields, for instance `hB9`, `c146_ttr41`, `c143_A0` and `c127c6_SignedPS`, need further theorems of the
full proof besides the inputs; the closing text names them, their statements are not printed. Three more fields rest
on the proofs of inputs and not on their statements: `c146_ttr49` and `c146_ttr65` on that of input 6, which does not
use that S and the Y_k are different from 0, together with covers of the real solutions, and `c146_k64lteqnc2` on
parts of those of 30 and 31. The other 11 rest on none of these. The statements of these 14 fields are in
[`other-fields`](other-fields). The tables of the cells and the lemmas that join everything are proved in the full
proof and are not printed here. Some of these lemmas contain computations of their own; the largest are the case m5 =
m6 of diagram 94 inside `hcIpOff_of_mainV4` (some 1.25 million files) and a pattern of signs of diagram 88 inside
`signedPS_of_open_x5_v26` (some 0.6 million files). The table gives for each input its place in the residual list, its
statement, and the theorem that stands in the closing text or the reason why the input is not needed. The letters are
explained in [`inputs/README.md`](inputs/README.md).

| input | class, diagram | what it is about | field of the residual list | statement | theorem |
|---|---|---|---|---|---|
| 1 | 147, 94 | nondegenerate, both sides of the relation of order two are 0, the sign s_3 different from s_1 = s_2, the forces of 5 and 6 on the bodies 2 and 3 accelerate them differently, not both m5 = m6 and P_45 = P_46: no end | `hcIpOff` | `Smale6AllMasses.CaseIpB2.CanonicalMixedRed.CaseIpB2CanonicalMixedNonSliceMainTarget_v1` | `Smale6AllMasses.CaseIpB2.NSTop.FinalI6i.HMain_v1.hMain` |
| 2 | 147, 94 | nondegenerate, both sides of the relation of order two are different from 0, equal signs s_k, P_45 and P_46 different, energy of Q real, not its own mirror image after an exchange of two equal masses: no end | `hB9` | `FCC2A0B.MonoAFE.MonoAFieldE` | `STRIPTK3.V4.hMonoA` |
| 3 | 147, 94 | nondegenerate, both sides of the relation of order two are different from 0, all other solutions that are not their own mirror images and do not have X, Y real with P_45 = P_46: no end | `hB9` | `Rc0cR1.RestCellAll` | `HREST.restCellAll_final` |
| 4 | 146, 29 | t = 1, S = 0, Y_4 different from 0, signs (-,-): no degenerate solution | `c146_top41`, `c146_top49` | `L6E14.TriKill.ZD41Excl (-1) (-1)` | `I6X.hZ41Emm` |
| 5 | 146, 29 | t = 1, S = 0, Y_4 different from 0, signs (+,+): no degenerate solution | `c146_top41`, `c146_top49` | `L6E14.TriKill.ZD41Excl 1 1` | `I6X.hZ41Epp` |
| 6 | 146, 29 | t = 1, S and all Y_k different from 0, Y_k - Y_4 not proportional to X_k, not all of X, Y, P real: the linearized equations of Q are regular, or they have one further solution, unique up to a factor, and three numbers formed with it are not 0 | `c146_ttr41` | `R147KTTR.TTRComplexToReal` | `TR1I6.Final.input_6` |
| 7 | 146, 29 | t = 1, Y_4 = 0, S and X_1 Y_2 - X_2 Y_1 different from 0, signs (-,-): a degenerate solution is real up to a cube root of unity or has m2 = m3 | `c146_ttr65` | `L6E14.TriKill.ZD65ResidPosH (-1) (-1)` | not needed: the field `c146_ttr65`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 8 | 146, 29 | t = 1, Y_4 = 0, S and X_1 Y_2 - X_2 Y_1 different from 0, signs (+,+): no degenerate solution with m2 = m3 | `c146_ttr65` | `L6E14.TriKill.ZD65SliceExcl 1 1` | not needed: the field `c146_ttr65`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 9 | 146, 29 | t = 1, Y_4 = 0, S and X_1 Y_2 - X_2 Y_1 different from 0, signs (+,+): a degenerate solution is real up to a cube root of unity or has two equal masses | `c146_ttr65` | `L6E14.TriKill.ZD65ResidPosHPP` | not needed: the field `c146_ttr65`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 10 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (-,-): no real degenerate solution | `c146_ttr49` | `L6E14.TriKill.ZD49TieRealExcl (-1) (-1)` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 11 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (-,-): no degenerate solution with m2 = m3 | `c146_ttr49` | `L6E14.TriKill.ZD49TieSliceExcl (-1) (-1)` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 12 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (-,-): the remaining degenerate solutions are real up to a cube root of unity or have m2 = m3 | `c146_ttr49` | `L6E14.TriKill.ZD49TieResidPosH (-1) (-1)` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 13 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,+): no degenerate solution with m2 = m3 | `c146_ttr49` | `L6E14.TriKill.ZD49TieSliceExcl 1 1` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 14 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,+): no degenerate solution with m1 = m2 | `c146_ttr49` | `L6E14.TriKill.ZD49TieSliceExclAt 1 1 0 1` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 15 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,+): the remaining degenerate solutions are real up to a cube root of unity or have two equal masses | `c146_ttr49` | `L6E14.TriKill.ZD49TieResidPosHPP` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 16 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,-): no real degenerate solution | `c146_ttr49` | `L6E14.TriKill.ZD49TieRealExcl 1 (-1)` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 17 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,-): no degenerate solution with m2 = m3 | `c146_ttr49` | `L6E14.TriKill.ZD49TieSliceExcl 1 (-1)` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 18 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,-): no degenerate solution with m1 = m2 | `c146_ttr49` | `L6E14.TriKill.ZD49TieSliceExclAt 1 (-1) 0 1` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 19 | 146, 29 | t = 1, Y_3 = 0, S different from 0, signs (+,-): the remaining degenerate solutions are real up to a cube root of unity or have m2 = m3 or m1 = m2 | `c146_ttr49` | `L6E14.TriKill.ZD49TieResidPosHPM` | not needed: the field `c146_ttr49`, for which it was made, follows from the proof of input 6 and covers of the real solutions |
| 20 | 143, 66 | not all of X, Y, P real: the second derivative of the potential of Q is not degenerate with vanishing coefficients of the next three orders along its kernel | `c143_A0` | `X4.C143OptA5.C143A4GenC5OrderedNonReal` | `C143NRTOP.hNR_final` |
| 21 | 127, 88 | Y_1 = 0, Q not on two real null axes, Y no multiple of the conjugate of X, not all P_kl real: no end | `c127c1` | `N6Final.C127c1.C127c1SlotsV5` | not needed: the field `c127c1`, for which it was made, follows from the inputs 33 and 35 and the kites |
| 22 | 127, 88 | Q a planar central configuration with positive distances, not on a line, outside a small cube round the square with equal masses: no end | `c127c6_Part3Q` | `C127Asm.Partition127_c6_v3Q` | `P3A1BPart3.FinalV1.partition127_c6_v3Q` |
| 22b | 127, 88 | Q the square with four equal masses: no end | `c127c6_realQ` | `C127Asm.RealQNoGerm127` | `DC66Q.realQNoGerm127` |
| 23 | 127, 88 | Q real and planar with one negative inverse distance, on sixteen boxes of side 1/32: no end | `c127c6_SignedPS` | `GBSPS1.R0G16.Gaps0R5X16` | `GBSPS1B.R0Final.sps_hG16` |
| 24-27 | 146, 29 | t different from 1, S = 0, Y_4 different from 0: a displacement of the triangle against Q cannot be balanced at second order (four inputs in one statement) | `c146_k40nd`, `c146_k40eq`, `c146_k40gtnd`, `c146_gapLT3n3` | `D3Cure1.D3R4CertsRNXE` | `P3BHI1B.D3Final.hD3R4E` |
| 28 | 146, 29 | t different from 1, S different from 0, Y_4 = 0, one of the signs s_k different from the other two, 1/10 < m2/m1 <= 1, 1/16384 < m3/m1 <= 1/16: the linearized equations of Q have no solution v other than 0 at which the cubic form of the next order vanishes | `c146_k64lteqnc2` | `GBC146E1.K64Red.RegBCaseOMid` | not needed: the field `c146_k64lteqnc2`, for which it was made, follows from parts of the proofs of the inputs 30 and 31 |
| 29 | 146, 29 | the same with 1/16 < m3/m1 | `c146_k64lteqnc2` | `GBC146E1.K64Red.RegBCaseOBulk` | not needed: the field `c146_k64lteqnc2`, for which it was made, follows from parts of the proofs of the inputs 30 and 31 |
| 30 | 146, 29 | t different from 1, S and all Y_k different from 0, Q not on a line with all P_kl positive: the linearized equations of Q have no solution v other than 0 at which the cubic form of the next order vanishes | `c146_k40b` | `Smale6AllMasses.Open34Closures.C146Open.C146K40B_NC2` | `K40Asm.Fields.hK40BNC2` |
| 31 | 146, 29 | the same with Y_3 = 0 | `c146_gapEQ3` | `Smale6AllMasses.Open34Closures.C146Open.C146GapEQ3_NC2` | `K40Asm.Fields.hGapEQ3NC2` |
| 32 | 127, 88 | Q on two real null axes, for the one pattern of signs of the P_kl and the one order of the bodies that a general argument leaves: no end | `c127c6_resid` | `GBC127A1.MinkB.F.ResidPiecesC2F` | `C127C6ResidV2.c127c6_resid` |
| 33 | 127, 88 | Q complex, X no kite, not on two real null axes, Y no multiple of the conjugate of X: no end | `c127c6_nkCore`, `c127c6_degCoreB` | `GBC127A1.TH3.NonkiteCoreTH3` | `B4S2.nonkiteCoreTH3_final` |
| 34 | 127, 88 | X and Y symmetric kites: no further solution of the linearized equations of Q is orthogonal to the first order force | `c127c6_degCoreB` | `DegB2.DegKiteCoreN` | `KitesV1.input34` |
| 35 | 127, 88 | X a kite, Y no multiple of X or of its conjugate, energy of Q within the bound for four bodies: Y is, up to a factor, a kite with the same axis | `c127c6_kEE_RWT`, `c127c6_kMx_RWT`, `c127c6_kOO_RWT`, `c127c6_degCoreB` | `GBC127B1.HpureK4` | `GBC127B1.HpureK4FinalV1.hpureK4_final` |
| 36 | 127, 88 | X and Y symmetric kites, relation of order one of the class EE, outside some explicit regions, which other lemmas of the full proof exclude: no end | `c127c6_kEE_R3W5` | `C127Asm.OpenKite127L_EE_R3W5` | `KitesV1.input36` |
| 37 | 127, 88 | X and Y symmetric kites, relation of order one of the class Mixed: no end | `c127c6_kMx_R3B1`, `c127c6_kMx_R3B2` | `∃ c, GBC127C1.CensusHiMx c ∧ GBC127C1.EndLoMx c` | `KitesV1.input37` |
| 38 | 127, 88 | X and Y symmetric kites, relation of order one of the class OO without the antiphase class: no end | `c127c6_kOO_R3N` | `∃ c, GBC127C1.CensusHiOO c ∧ GBC127C1.EndLoOO c` | `KitesV1.input38` |
| 39 | 127, 88 | X and Y symmetric kites, relation of order one of the antiphase class, m5 = m6: no end | `c127c6_kOO_R3A3` | `C127Asm.OpenKite127L_OO_R3A3` | `KitesV1.input39` |

`inputs/INDEX.tsv` gives the modules. Input 24 to 27 is one statement; 22b is a second part of input 22.

The computations for the inputs 32, 34, 36, 37, 38 and 39 are in [`short-proofs`](short-proofs).

## The sections of the paper

The formal proof contains all computations and proves every statement that the theorem needs; it does not follow the
text of the paper line by line.

| statement of the paper | input or part of the proof | Lean |
|---|---|---|
| Theorem 1.1 | the main theorem | `C133N6.MainTheorem6`, proved by `N6Final.AllMassesW4.mainTheorem6_all_masses`; in textbook words `N6Final.SixBodiesW4.six_bodies` |
| Proposition 3.2 | the 191 classes of diagrams | theorem `L6CheckK.F1.F1_main_k` about the list `L6CheckK.F1.classes6L`, both printed in `dictionary/DIAGRAM_THEOREM.txt` |
| Propositions 3.4 and 3.5, Sections 3.2 and 3.3 | the 91,273 cells, single terms and certificates | `N6Final.W4R.fused_tables`; folder `cells` |
| Proposition 3.9, diagram 58 | the choice of an end whose exponents are not of a type T(a,b;c); it settles class 170 and 26 cells of the classes 167 and 169 (diagrams 30 and 43) | theorem `L8.Final.off170PlaceExists`; the system of its last step is printed in `other-fields/SYSTEM_nine_triples.txt` |
| Section 4.3 | cells of the other diagrams; folder `cells` | field `hO` of `ResidualFamilies`, which also contains the diagrams of the lines below except 94 |
| the same, the seven cells with a computation of their own | one cell each of the diagrams 30, 101, 117 and four of 102 (classes 167, 116, 173, 172) | field `hUnscaleHE` for the diagrams 102 and 117; `cells/OTHER_CELLS.tsv` names the theorems |
| Section 4.4, diagrams 7 and 11 | classes 3 and 128 | fields `hL77`, `hL103` of `ResidualFamilies`, `hP77Short` of the residual list; the equations of type (C) are printed in `other-fields/SYSTEM_type_C.txt` |
| Section 4.5, diagram 47 | class 25 | field `c25_certPhi4ClOrbM5` for three of the four cells that need more; for the fourth, cell 57, the theorems in the files `other-fields/SYSTEM_cell57_*.txt` |
| Proposition 6.5, diagram 98 | class 133 | fields `c133_D2ResAx`, `c133_NR44c1_RERE`, `c133_NR44c1_REuNC` |
| Proposition 6.8, diagram 88, case (I) | inputs 22, 22b, 23 | fields `c127c6_Part3Q`, `c127c6_realQ`, `c127c6_SignedPS` |
| the same, case (II) | input 32 | field `c127c6_resid`; the whole computation is in `short-proofs/input32` |
| the same, case (III) | inputs 34 to 39 | fields `c127c6_degCoreB` and those that begin with `c127c6_kEE`, `c127c6_kMx`, `c127c6_kOO`; the whole computations for 34 and 36 to 39 are in `short-proofs/kites` |
| the same, case (IV) | input 33 | field `c127c6_nkCore` |
| Section 6.2, last paragraph on Proposition 6.8: diagram 88 with one Y_k = 0 | inputs 33 to 39 | field `c127c1` |
| Proposition 7.3 (a), diagram 94 | class 147, force proportional to the masses | field `hcoreY1w` |
| the same, (b) | class 147, degenerate solutions | field `hCR` |
| the same, (c) | input 1 | field `hcIpOff` |
| the same, (d) | inputs 2 and 3 | field `hB9` |
| Section 7.3, diagram 94 with three equal masses | class 147 | theorem `L8.H147.noEqMass123End_proved`; `h147E_of_N` in the closing text joins it with the fields of the four lines above |
| Proposition 7.5 (a), diagram 29 | inputs 4 to 6 | fields `c146_top41`, `c146_top49`, `c146_ttr41`, `c146_ttr49`, `c146_ttr65` |
| the same, (b) | inputs 30 and 31 | fields `c146_k40b`, `c146_gapEQ3`, `c146_k64lteqnc2` |
| the same, (c) | inputs 24 to 27 | fields `c146_k40nd`, `c146_k40eq`, `c146_k40gtnd`, `c146_gapLT3n3` |
| Propositions 7.8 and 7.9, diagram 66 | class 143; input 20 | fields `c143_A0` (input 20), `c143_IC0SFree`, `c143_SJSNRC`, `c143_P25SNRC` |
