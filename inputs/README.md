# The printed statements of the 39 inputs

The proof reduces the main theorem to a list of statements about the ends of curves of central configurations, the
residual list. Most of this list rests on statements with long computations. There are 39 of them, and the closing
text of this release needs 23. The 39 are the *inputs*. Each file here holds one of them as Lean prints it: the name
of the theorem that proves it, or the reason why it is not needed, its statement, and below that every definition of
the project that the statement uses, down to the names of Lean and Mathlib. The head of the file says if it was
printed out of an earlier, longer version of the proof. The other fields of the residual list are printed in
[`other-fields`](../other-fields).

`INDEX.tsv` lists them: number, class of the files and diagram of Chang and Chen, what the statement is about, the
statement, the theorem, its module, whether [`short-proofs`](../short-proofs) holds a proof of it over Mathlib alone,
and the file. Four inputs (24 to 27) stand in one statement, and input 22 has a second part, 22b. `MAIN_THEOREM.txt`
holds the main theorem in the same form.

## Words in the column "what"

They are the words of Section 7 of the paper. Q is the cluster of four bodies, {1, 2, 3, 4} there. To leading order
the body k of Q has the far coordinate X_k and the near coordinate Y_k, and P_kl is the inverse distance of k and l. A
*solution* is a solution of the leading equations of Q with positive masses, together with the relation of order one,
whose signs are s_1, s_2, s_3 (not in 20 and 35), and with the energy condition that the statement prints. In 4 to 19
and 24 to 31 this condition is: the energy E of Q is real and positive, and sigma^3 <= M E^3, where M is the sum of
all six masses and sigma the sum of their products in pairs. A solution is *degenerate* if the linearized equations of
Q, with X_4 = 0 kept in the diagrams 29 and 94, have further solutions besides those that come from the symmetries,
and otherwise they are *regular*. In diagram 29 the masses of the triangle satisfy m5 = t^2 m6 and m4 (t^2 + 1)^2 =
t^3 m6 with t > 0 (the paper writes lambda for t), and S = 0 says that the triangle moves as one body at this order.
For t = 1 the signs (+,-) mean that s_2 = s_1 and s_3 is different from s_1; the statements write this as X_2 = a_2^2
X_1 and X_3 = -a_3^2 X_1. "No end" says that no curve of central configurations has an end of this kind. In a kite the
bodies 1 and 2 of Q are mirror images of each other, and 3 and 4 lie on the axis. Each body of Q has one sign in the
relation of order one for body 5 and one for body 6. When the inverse distances of 1 and 2 are written as mirror
images of each other (complex conjugates up to one common factor), the signs of 1 and 2 are equal or opposite: in the
class EE (even, even) equal for both 5 and 6, in the class OO (odd, odd) opposite for both, in the class Mixed equal
for one and opposite for the other. The antiphase class is the part of OO in which the product of the two signs of
body 3, and that of body 4, is opposite to the product of the two signs of body 1; there m5 = m6.
[`PROOF.md`](../short-proofs/kites/PROOF.md), Section 2, gives the equations. These lines describe the statements in
short; what is proved is the printed statement.

In the inputs 4, 5 and 7 to 19 a point `x` has 15 coordinates. Body 4, the common body of the two clusters, has mass 1
and lies at X_4 = 0, and X_1 = 1: x 0, x 1, x 2 are the masses m1, m2, m3; x 3 and x 4 are a_2 and a_3; x 5, x 6, x 7,
x 8 are Y_1, Y_2, Y_3, Y_4; and x 9 to x 14 are P_12, P_13, P_14, P_23, P_24, P_34.

In input 6 the letters are A_k = X_k with A_1 = 1 and B_k = Y_k, for the bodies 1, 2, 3 and 5 of the files; body 5
there is body 4 of the paper. The 12 unknowns of the linearized equations are the changes of A2, A3, B1, B2, B3, B5,
P12, P13, P15, P23, P25 and P35, in this order. The 13 equations are the distance equations of the pairs 12, 13, 15,
23, 25 and 35, the X-equations of the bodies 1, 2, 3 and 5, and the Y-equations of the bodies 1, 2 and 3.

The names of modules, definitions and theorems are arbitrary labels.

How to read a file:

```
## MODULE | def | NAME : TYPE
   := VALUE
```

is a definition of the project with its module, its type and its value. `theorem` lines name small facts that a
definition carries inside, such as `NeZero (3 + 1)`; they have no influence on the meaning. The last lines list the
names that belong to Lean and Mathlib.

The closing text of this release needs 23 of the inputs: 1 to 6, 20, 22 to 27 and 30 to 39. For 32, 34 and 36 to 39 it
uses the computations of [`short-proofs`](../short-proofs). 4 and 5 follow from the proof of input 6, which does not
use that S and the Y_k are different from 0; 4 needs a cover of the real solutions besides. The inputs 7 to 19, 21, 28
and 29 are not needed. The fields `c146_ttr65` and `c146_ttr49`, for which 7 to 19 were made, follow from the same
proof of input 6 and from covers of the real solutions, the field `c127c1`, for which 21 was made, from the inputs 33
and 35 and the kites, and the field `c146_k64lteqnc2`, for which 28 and 29 were made, from parts of the proofs of 30
and 31. The statements of these 16 stay here, because the numbers are used in the files; their proofs are not in the
list of this release.
