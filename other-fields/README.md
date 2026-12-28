# The other fields of the residual list

The proof reduces the main theorem to a list of statements about the ends of curves of central configurations, the
*residual list*: the 41 fields of the structure `ResidualAllMassesV18N` in the [closing text](../closing-text). 27 of
these fields rest on 23 of the inputs ([`inputs`](../inputs)). Some of these 27 fields, for instance `hB9`,
`c146_ttr41`, `c143_A0` and `c127c6_SignedPS`, need further theorems of the full proof besides the inputs; the closing
text names them, their statements are not printed. Three more rest on the proofs of inputs and not on their
statements: `c146_ttr49` and `c146_ttr65` on that of input 6, which does not use that S and the Y_k are different from
0, together with covers of the real solutions, and `c146_k64lteqnc2` on parts of those of 30 and 31. The other 11 have
proofs of their own in the full proof, some of them with long computations as well. The statements of these 14 are
printed here, and that of `hL103`, which belongs to the structure `ResidualFamilies` one step above.

| field | diagram | what it is about | theorem that closes it | file |
|---|---|---|---|---|
| `hL103` | 7 and 11 | the equations of type (C) of the paper have no solution | `Smale6AllMasses.Open34Closures.R48.P103Ival.r48_p103_lockClosed` | [`FIELD_hL103.txt`](FIELD_hL103.txt) |
| `hP77Short` | 7 and 11 | the equations of type (B) of the paper, in four real numbers and one complex number, have no solution (the paper excludes this type by hand) | `P6WD.HD.hD_closed` | [`FIELD_hP77Short.txt`](FIELD_hP77Short.txt) |
| `c25_certPhi4ClOrbM5` | 47 | cells 0, 22 and 63: the number Phi4 is not 0 at one of the solutions that the symmetries make out of a given one | `N6Fam.fam_c25_certPhi4ClOrbM5` | [`FIELD_c25_certPhi4ClOrbM5.txt`](FIELD_c25_certPhi4ClOrbM5.txt) |
| `c133_D2ResAx` | 98 | one triangle has a complex shape, the cases that no general argument excludes | `P1S6D2.d2ChartKA_Master_holds` | [`FIELD_c133_D2ResAx.txt`](FIELD_c133_D2ResAx.txt) |
| `c133_NR44c1_RERE` | 98 | both triangles real and collinear, not both with three equal masses | `NR44Canon.CloseRERE.nr44C1_RERE_Canon_proved` | [`FIELD_c133_NR44c1_RERE.txt`](FIELD_c133_NR44c1_RERE.txt) |
| `c133_NR44c1_REuNC` | 98 | one triangle real and collinear, the other equilateral with masses that are not all equal | `NR44Canon.CloseREuNC.nr44C1_REuNC_Canon_proved` | [`FIELD_c133_NR44c1_REuNC.txt`](FIELD_c133_NR44c1_REuNC.txt) |
| `c143_IC0SFree` | 66 | cells 13, 15, 17 and 19: a solution of the equations of Q whose moment of inertia is 0 does not satisfy the relation of order one | `P1G1.Inst.p1Gen_closed` | [`FIELD_c143_IC0SFree.txt`](FIELD_c143_IC0SFree.txt) |
| `c143_SJSNRC` | 66 | cell 19: a solution that no symmetry makes real is not degenerate if it satisfies the relation of order one with m5 = m6 and 11 (m1 + m2 + m3) < 5 m4 | `GBC143.c143_SJSNRC` | [`FIELD_c143_SJSNRC.txt`](FIELD_c143_SJSNRC.txt) |
| `c143_P25SNRC` | 66 | cell 19: for a solution that no symmetry makes real, with the relation of order one for m5 = m6, with 11 (m1 + m2 + m3) < 5 m4 and with m1 q1 + m2 q2 + m3 q3 not 0 in this relation, a further relation between the moment of inertia of Q, this sum and the masses does not hold (`A25Lock`) | `N6Final.Adapt.c143_P25SNRC_closed` | [`FIELD_c143_P25SNRC.txt`](FIELD_c143_P25SNRC.txt) |
| `hCR` | 94 | degenerate solutions, in which the matrix of the linearized equations of Q is singular | `RK909OWN.DownFinal7fTopV17.caseIRoutes6_downFinal7fV17` | [`FIELD_hCR.txt`](FIELD_hCR.txt) |
| `hcoreY1w` | 94 | the force of the pair of bodies on Q is proportional to the masses | `RouteC.P1SE2T0.Final.e2target` | [`FIELD_hcoreY1w.txt`](FIELD_hcoreY1w.txt) |
| `hUnscaleHE` | 102 and 117 | five cells, with the energy inequality | `Smale6AllMasses.Open34Closures.C128.hUnscaleHE_holds` | [`FIELD_hUnscaleHE.txt`](FIELD_hUnscaleHE.txt) |
| `c146_ttr49` | 29 | cell 49, t = 1, Y_3 = 0, S different from 0, Y_k - Y_4 not proportional to X_k: the linearized equations of Q are regular, or they have one further solution, unique up to a factor, and three numbers formed with it are not 0 | `R64.C41B.c146_ttr49` | [`FIELD_c146_ttr49.txt`](FIELD_c146_ttr49.txt) |
| `c146_ttr65` | 29 | cell 65, t = 1, Y_4 = 0, S and X_1 Y_2 - X_2 Y_1 different from 0: the linearized equations of Q are regular, or they have one further solution, unique up to a factor, and three numbers formed with it are not 0 | `R64.C41B.c146_ttr65` | [`FIELD_c146_ttr65.txt`](FIELD_c146_ttr65.txt) |
| `c146_k64lteqnc2` | 29 | cell 64, t different from 1, S different from 0, Y_4 = 0, p = 2/3, Y no multiple of X, outside some explicit regions, which other lemmas exclude: no end | `N6Final.K64NoLead.c146_k64lteqnc2` | [`FIELD_c146_k64lteqnc2.txt`](FIELD_c146_k64lteqnc2.txt) |

These lines describe the statements in short, and normalizations are left out; what is proved is the printed
statement.

A field is a definition of a statement (`Prop`). Its file holds the definition and every definition of the project
below it, printed by Lean out of the compiled files, in the form that [`inputs/README.md`](../inputs/README.md)
explains; the letters are explained there too. Diagrams are those of Chang and Chen, cells are named by their number
in the table of their class.

## The full systems for three places of the paper

The paper refers to this folder for the full systems of equations at three places. They are printed here with every
definition. These statements are not fields. The first is used in the proof of the field `hL103`, and the four of
diagram 47 in the proof of `hO`. The last one is used before the fields: there the proof chooses an end whose
exponents are not of a type T(a,b;c) (theorem `L8.Final.off170PlaceExists`).

| file | place in the paper | what it is about | theorem |
|---|---|---|---|
| [`SYSTEM_type_C.txt`](SYSTEM_type_C.txt) | diagram 7, type (C) | all unknowns and equations of type (C), the two relations of the next orders among them, as the structure `P103AlgData`; the theorem on top says that there is no solution in one piece of the parameters (`r` at most 1/64, with bounds for `X`, `Y` and the cube roots) | `Smale6AllMasses.Open34Closures.R48.P103Ival.r48_t0_pair10_false` |
| [`SYSTEM_cell57_defined.txt`](SYSTEM_cell57_defined.txt) | diagram 47, the fourth cell | cell 57, real roots `r` with the same cube root of unity in P_16, P_25 and P_34, where 1 - m5 d^2 is not 0: in the quotient that gives lambda the sum above (`Nt`) and the sum below (`Dt`) are not both 0 | `N6Fam.fam_c25_57_noZeroOverZeroA` |
| [`SYSTEM_cell57_simple.txt`](SYSTEM_cell57_simple.txt) | diagram 47, the fourth cell | cell 57, roots `r` that are not real, where 1 - m5 d^2 is not 0: where lambda is real and lies between 0 and 1, the root is a simple root of its polynomial (`elimSimpleFactor` is not 0) | `N6Fam.fam_c25_57_simpleRootsB` |
| [`SYSTEM_cell57_A.txt`](SYSTEM_cell57_A.txt) | diagram 47, the fourth cell | cell 57, real roots `r` with the same cube root of unity in P_16, P_25 and P_34: where lambda is real and lies between 0 and 1, the coefficient at the exponent 3/2 is not 0 | `N6Fam.fam_c25_57_claimA` |
| [`SYSTEM_cell57_B.txt`](SYSTEM_cell57_B.txt) | diagram 47, the fourth cell | cell 57, all other cases: the same | `N6Fam.fam_c25_57_claimB` |
| [`SYSTEM_nine_triples.txt`](SYSTEM_nine_triples.txt) | the types T(a,b;c), last step | the equations of the cluster and the four polynomials of degree 4, for t = 4 and for t^3 = 44 t^2 + 80 t + 64; the theorem says that they have no common solution | `Smale6AllMasses.Cell170FourMc.cell170_4mC_blockK_and_quartic_impossible` |

These lines too describe the statements in short; what is proved is the printed statement.

For the three other cells of diagram 47 the condition is the field `c25_certPhi4ClOrbM5` above: `Bad22` in its file
holds the leading equations and the relations at which an end would lie, and `Phi4Cl` is the number that is not 0.

[`nine_triples.py`](nine_triples.py) computes the last system again (Python, standard library, a few seconds). It
begins with the equations, eliminates all unknowns but one, and shows modulo two primes that no solution is left. Its
text explains each step.

Names in the files and letters of the paper:

* type (C): the bodies 1, 2, 3, 4, 5, 6 of the paper have the numbers 0, 5, 4, 1, 2, 3 in the file. `r` is r; `m4` and
  `m5` are m_3 and m_2; `X` and `Y` are kappa and kappa'; `u1`, `u2`, `u3` are P_34, P_35, P_36 times `a4`, and `v1`,
  `v2`, `v3` are P_24, P_25, P_26 times `a5`. In the scale in which P_14 = 1, `s2` and `s3` are P_15 and P_16, `P23h`
  is P_56, and P_23 is i, after a complex conjugation if necessary. `p103P12` is the polynomial of degree twelve for
  kappa and kappa'. The relation at the exponent 1 is the equation with `sig`. The relation at the exponent 2 is
  `p103F1Alg = p103UA2Alg`; it is asked only where the two determinants `p103DetJAlg` are not 0, and `hL103` covers
  the other case too.
* diagram 47, three cells: `m 0` to `m 5` are m_1 to m_6; `X72` is X and `X73` is x; `Vfar` is V(x); `E0ppCl`, `VfpCl`
  and `E2Cl` stand for E_0''(x), V'(x) and E_2, up to factors.
* diagram 47, the fourth cell: `m 0`, `m 1`, `m 2` are m_1, m_2, m_3 up to one factor, and `m 3`, `m 4`, `m 5` are
  m_4, m_5, m_6 up to another; `lamM`, which is lambda, fixes the ratio of the two. `onF` says that the ratios of the
  masses lie on one of the curves (`sig` are the signs, `m5` and `d` the parameters), and `farAdmM` is V = 0. `r` is
  P_13/P_12 and `elimM` its polynomial of degree twelve; `KD` and `ph` are the cube roots of unity in P_12 and in
  P_16, P_25, P_34. `qM` is the coefficient of U = E at the exponent 3/2.
* the types T(a,b;c): the bodies 2, 3, 6, 1 of the paper have the numbers 1, 2, 3, 5 in the file; `x2` is x, and `t`
  is 4 mu. The statement itself does not name the masses; the theorem
  `Smale6AllMasses.Cell170FourMc.ray170_4mC_op_outer_impossible`, which uses it, does.

The other parts of the proof are not printed: the tables of the cells ([`cells`](../cells) lists them), the exclusion
of the other cells that the tables leave open ([`cells/OTHER_CELLS.tsv`](../cells/OTHER_CELLS.tsv) names a theorem for
each), and the lemmas that join everything. Some of these lemmas contain computations of their own; the largest are
the case m5 = m6 of diagram 94 inside `hcIpOff_of_mainV4` (some 1.25 million files) and a pattern of signs of diagram
88 inside `signedPS_of_open_x5_v26` (some 0.6 million files).
