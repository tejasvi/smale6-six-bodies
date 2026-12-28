0
import sys, ast
FLD = 'm1 m2 m3 m5 Ms Wt z2 x3 c12 c13 h12 h13 P12 P13 P15 C0 Q Y1 Yc y3 A3 Dy a2 a3 o3 x23'.split(); LAB = 'r3 ep ep3 sb sc al ze rK'.split()
DEF = '''a22 = a2*a2
a23 = a22*a2
a32 = a3*a3
a33 = a32*a3
W1 = 1 - r3 # force on body 1
W2 = ((1 - ep*r3)*sb)*a23 # force on body 2
W3 = ((1 - ep3*r3)*sc)*a33 # force on body 3
w = W2 - W1
om = 1 - (rK*rK)*ze
al2 = al*al
cc = al2*al # alpha^3
iQ = inv(Q)
nq = m1*iQ # 3 nu
V = Yc - cc*(m5*Y1)
ML1 = (m2*(c12*P12 - 3*(h12*z2)) + m3*(c13*P13 - 3*(h13*x3))) + m5*P15 # row of body 1
e1 = ML1 + 2*P15
l1 = (Ms*ML1 + 2*(m2*P12)) + 2*(m3*P13)
q1 = (m2*(W2*a22))*(z2*z2) + (m3*W3)*x3
U = (m1 + sb*(m2*a2)) + sc*(m3*a3) # leading sum
o3a = (m1*o3)*a32
e2a = ((sb*(m2*a23))*a32)*x23
S = ((U*a32 - o3a) - e2a) + (rK*ze)*(U*a32 - r3*(o3a + ep*e2a)) # S through U
d2 = (sb*(m2*a2))*Dy
Yp = Y1 + y3
fY = ((U*Yp + m1*A3) + d2) + rK*(U*Yp + r3*(m1*A3 + ep*d2)) # sum m a Y through U
k5 = (cc - 1)*m5
wn = w*nq
GA = V*(9*(iQ*q1) - (wn*iQ)*C0)
GB = 9*(k5*W1 - Ms*W1) - 3*(wn*(k5*e1 - l1))
G9 = om*(GA - GB) - 9*((1 + rK)*S) # 9 (b C30 - C21) / (12 rK orz N)
mw = m1*w
mw2 = mw*mw
iw2 = inv(mw2)
ba = -(3*((om*V)*(Q*iw2))) # slot times alpha^2
ia2 = inv(al2)
b = ba*ia2 # the slot
Wt2 = Wt*Wt
Wt3 = Wt2*Wt
V3 = (m5*cc)*Wt3 # bm5 alpha^3 W^3
V4 = (1 + rK)*(Wt2*Wt2) # (1 + rK) W^4
T0 = 9*(ba*(Yc*U))
T1 = 9*(ba*(fY*Wt))
T2 = -(9*((m5*cc)*(S*Wt2)))
T3 = G9*Wt3'''
INV = ['Q', 'mw2', 'al2']; names = []; F = []; V = []; M = []
def ex(t):
    if isinstance(t, ast.Constant): return ('(MQ.int %d)' % t.value, '(mem_iM σ p %d)' % t.value, '(%d : ℂ)' % t.value)
    if isinstance(t, ast.Name):
        if t.id in FLD: return ('A.%s' % t.id, 'h.%s' % t.id, 'a.%s' % t.id)
        if t.id in LAB: return ('L.%s' % t.id, 'hL.%s' % t.id, 'l.%s' % t.id)
        assert t.id in names, t.id; return ('(F_%s A L)' % t.id, '(q_%s h hL ho)' % t.id, '(V_%s a l)' % t.id)
    if isinstance(t, ast.UnaryOp): f, p, v = ex(t.operand); return ('(%s.neg)' % f, '(mem_negM %s)' % p, '(-%s)' % v)
    if isinstance(t, ast.Call): f, p, v = ex(t.args[0]); return ('(%s.inv)' % f, '(mem_invM h.H (okA_%s ho) %s)' % (t.args[0].id, p), '(%s)⁻¹' % v)
    a, b = ex(t.left), ex(t.right); o = {ast.Mult: ('(%s.mul %s)', '(mem_mulM h.H %s %s)', '(%s * %s)'), ast.Add: ('(%s.add A.E %s)', '(mem_addM h.H %s %s)', '(%s + %s)'), ast.Sub: ('(%s.sub A.E %s)', '(mem_subM h.H %s %s)', '(%s - %s)')}[type(t.op)]; return tuple(o[i] % (a[i], b[i]) for i in range(3))
for l in DEF.split('\n'):
    l, _, com = l.partition('#'); n, e = (x.strip() for x in l.split('=', 1)); f, p, v = ex(ast.parse(e, mode='eval').body); doc = '/-- %s -/\n' % com.strip() if com.strip() else ''
    F.append(doc+'def F_%s (A : AF) (L : LF) : MQ := %s' % (n, f)); V.append(doc+'def V_%s (a : AV) (l : LV) : ℂ := %s' % (n, v)); M.append('theorem q_%s (h : OkA A σ p a) (hL : OkL L σ p l) (ho : okAs A L = true) : (F_%s A L).mem σ p (V_%s a l) :=\n  MQ.mem.of_eq %s (by simp only [V_%s] <;> push_cast <;> ring)' % (n, n, n, p, n)); names.append(n)
H1 = '''set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
'''
val = '''import Mathlib

'''+H1+'''
/-! # RKOMK.AsmValV1 (input 3, corners): THE SEVEN NUMBERS OF A LABEL, VALUES

From the block numbers `AV` (masses, `Ms = m1 + m2 + m3`, `Wt = Ms + m5`, `z2 = - m3 x3 / m2`, cubes `c`, `h = d^5 dy^2`, potential differences `P12 P13 P15` in the gauge `xi_1 = 0`, pair sums `C0`, `Q`, moments) and the label `LV`:
the slot `V_b`, `V_V3`, `V_V4`, and `V_T0 .. V_T3` = `9 b alpha^2 Yc U`, `9 b alpha^2 fY W`, `- 9 m5 alpha^3 S W^2`, `9 G W^3` (closed form RKOMX.EndV1 / X1V1). Link: RKOMK.LinkV1. Mathlib only. -/

namespace RKOMK

noncomputable section

/-- block numbers -/
structure AV where
  ('''+' '.join(FLD)+''' : ℂ)
/-- a label: `r3 = rho^3`, signs, `alpha`, `zeta`, `rK` -/
structure LV where
  ('''+' '.join(LAB)+''' : ℂ)

'''+'\n'.join(V)+'''

end

end RKOMK
'''
frm = '''import RKOMK.AsmValV1
import COLT.MQV1

'''+H1+'''
/-! # RKOMK.AsmFormV1 (input 3, corners): THE SEVEN NUMBERS OF A LABEL AS FORMS IN `COLT.MQ`

`AF`, `LF`: block numbers and label as forms; `OkA`, `OkL` memberships; `okAs` the three reciprocals `Q`, `(m1 w)^2`, `alpha^2`; `F_x`, `q_x : (F_x A L).mem sigma p (V_x a l)`; sizes `lo_x`, `up_x`; `w_ne`, `al_ne`, `Q_ne`. Standard axioms only. -/

namespace RKOMK

open COLT XGQ
open XGA (PU PU.Box)

/-- block numbers as forms -/
structure AF where
  E : EV
  ('''+' '.join(FLD)+''' : MQ)
/-- a label as forms -/
structure LF where
  ('''+' '.join(LAB)+''' : MQ)

'''+'\n'.join(F)+'''
/-- the three reciprocals -/
def okAs (A : AF) (L : LF) : Bool := A.Q.ok && (F_mw2 A L).ok && (F_al2 A L).ok

/-- the forms hold the block numbers -/
structure OkA (A : AF) (σ : Sc) (p : PU) (a : AV) : Prop where
  H : A.E.Mem σ p
'''+'\n'.join('  %s : A.%s.mem σ p a.%s' % (x, x, x) for x in FLD)+'''
/-- the forms hold the label -/
structure OkL (L : LF) (σ : Sc) (p : PU) (l : LV) : Prop where
'''+'\n'.join('  %s : L.%s.mem σ p l.%s' % (x, x, x) for x in LAB)+'''

noncomputable section
variable {A : AF} {L : LF} {σ : Sc} {p : PU} {a : AV} {l : LV}
theorem okA_Q (ho : okAs A L = true) : (A.Q).ok = true := by simp only [okAs, Bool.and_eq_true] at ho; exact ho.1.1
theorem okA_mw2 (ho : okAs A L = true) : (F_mw2 A L).ok = true := by simp only [okAs, Bool.and_eq_true] at ho; exact ho.1.2
theorem okA_al2 (ho : okAs A L = true) : (F_al2 A L).ok = true := by simp only [okAs, Bool.and_eq_true] at ho; exact ho.2
'''+'\n'.join(M)+'''
theorem w_ne (h : OkA A σ p a) (hL : OkL L σ p l) (ho : okAs A L = true) : V_w a l ≠ 0 := by
  intro e0; exact ok_ne h.H (okA_mw2 ho) (q_mw2 h hL ho) (by simp only [V_mw2, V_mw]; rw [e0, mul_zero, mul_zero])
theorem al_ne (h : OkA A σ p a) (hL : OkL L σ p l) (ho : okAs A L = true) : l.al ≠ 0 := by
  intro e0; exact ok_ne h.H (okA_al2 ho) (q_al2 h hL ho) (by simp only [V_al2]; rw [e0, mul_zero])
theorem Q_ne (h : OkA A σ p a) (ho : okAs A L = true) : a.Q ≠ 0 := ok_ne h.H (okA_Q ho) h.Q
'''+'\n'.join('theorem lo_%s (h : OkA A σ p a) (hL : OkL L σ p l) (ho : okAs A L = true) : σ.V (F_%s A L).i (F_%s A L).j (F_%s A L).k * ((XGQ.L.lQ (F_%s A L).g : ℚ) : ℝ) ≤ ‖V_%s a l‖ := lo_M h.H (q_%s h hL ho)\ntheorem up_%s (h : OkA A σ p a) (hL : OkL L σ p l) (ho : okAs A L = true) : ‖V_%s a l‖ ≤ σ.V (F_%s A L).i (F_%s A L).j (F_%s A L).k * ((XGQ.L.uQ (F_%s A L).g : ℚ) : ℝ) := up_M h.H (q_%s h hL ho)' % ((q,)*14) for q in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3'))+'''
end

end RKOMK

'''+''.join('#print axioms RKOMK.q_%s\n' % q for q in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3'))
open(sys.argv[1]+'/AsmValV1.lean', 'w').write(val); open(sys.argv[1]+'/AsmFormV1.lean', 'w').write(frm); print('written', len(names), 'nodes')
