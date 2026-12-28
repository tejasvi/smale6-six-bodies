# The boxes and the checking program

Every sentence names the Lean text behind it (folder `texts/`).

## 1. What a record says

A record is one line of a data module, for example `runOk (lf1 3) 6 0x9009a0.. ⟨c0, c1, c2, h0, h1, h2⟩ = true := by decide +kernel`.

- `⟨c0, c1, c2, h0, h1, h2⟩` is a box: centres and half widths in units 2^-40 (`Bx`, KT.lean).
- The number is a tree, read from its lowest hexadecimal digit (`run`, KT.lean): 8, 9, a = cut the box in the middle in direction 0, 1, 2, first the lower half; 0 to 7 = a leaf with this mode.
- `6` is a bound for the depth. Nothing else is stored. At a leaf the kernel computes the test itself.
- `lf1 rel` is the test of chart 1 for the relation `rel`, `lfC ch ep rel` of the charts 3 (`ch = false`) and 4 (`ch = true`), `ep` is the sign of `arg Ph02`, `lfS` the test next to the kites with `H = 0`.

## 2. The numbers of the kernel (KE.lean, KES1 to KES3)

1. A model (`RM`) stands for a real function on the box, `z` in `[-1, 1]^3`: whole coefficients of a polynomial of degree 4 packed into one integer `P`, a bound `L` of the sum of their sizes,
   a remainder `e`, a guard `ok`. It holds `x` at `z` (`Hd`): `|x - (sum c_a z^a) / 2^40| <= e / 2^40`.
2. Sums and products: what has degree above 4 and every rounding goes into `e` (`Rl.add`, `Rl.mul`). A guard fails if a packed coefficient could overflow its 112 bits.
3. Roots `f^(-1)`, `f^(-1/2)`, `f^(-1/3)`: a polynomial `y` is computed without any claim, then `|1 - y^k f| <= s < 1` and `y > 0` are checked, which gives `|v - y| <= L s / (1 - s)` (`RM.fin`).
   So a wrong start value can only make a test fail.
4. `x > 0` on the box is `2 c_0 > L + e` (`RM.pos`, `pos_sound`).
5. Scaled numbers (`SM`) `X^k Y^l h` for the charts 3 and 4: the powers of the two small coordinates are taken out exactly, `h` is a model. So a test can pass on a box that touches the edge `X = 0`.

## 3. The program and why its real value is meant (KP.lean, KPRel.lean, KR.lean)

One straight line program, written once over abstract operations (`Num`), is read three times: with models (`numRM`), with scaled models (`numSM`), with real numbers (`numR`, roots are the real roots).

- `KPRel`, `KTRel`: if the operations respect a relation, the whole program respects it (one lemma for each stage, written by the generator, checked by Lean).
- `numRM_rl`, `numSM_rl`: the operations respect "the model holds the real number".
- So a passed test is a true statement about the program over the real numbers at every point of the box: `lf1_sound`, `lfC_sound` (KES4), `leafS_sound` (KES5), and for whole trees `run_sound`.
- That the program over the real numbers computes the numbers of a kite (`F`, masses, positions, roots, relation, `D3`, `Abr`, `H`, `K0`, ..) is proved apart from all boxes:
  `chart1_link`, `chartC_link` (CB, CC), `rest_link`, `rest_link5`, `rest_link9` (RF).

## 4. From the trees to every kite (KC1 .. KC9, KMain.lean)

1. `Cov Q b`: the statement `Q` holds at every point of the box `b`. `Cov.cut`: two halves give the whole. The modules KC<rel> put the subtrees together to the root boxes `R1`, `R3`, `R4`.
2. The root boxes contain every kite (`chart_dom`): `T^2 < 3`, `-6 < tau2 < 0 < tau3 < 5/16` for `|Ph02| >= 9/16`, else `-p/4 <= dk <= 9/4` with `p = |Ph02|`.
   For `p < 9/16` chart 3 is used if `dk <= 13/4 p`, chart 4 if not (`prg_small`).
3. A kite with a T1 relation and `P01 > 0` lies in a passed leaf. The modes 0 to 4 say something false about a kite with this relation, so the mode is 5 and all last signs hold (`kite_end`).
4. For `P01 < 0` the relation 9 gives `n y3 > m y2 + 2 |y0|`, so no T1 relation holds (`kite_neg`).

## 5. What is not used

No floating point number, no compiled code, no file outside the Lean texts. The C++ programs that found the trees are not part of the package and nothing depends on them. If they had an error, a record would not pass or the cover would have a hole, and Lean would refuse it.
