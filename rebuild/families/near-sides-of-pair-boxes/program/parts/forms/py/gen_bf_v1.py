0
import sys, ast
FLD = [('m1', 'b.m1'), ('m2', 'b.m2'), ('m3', 'b.m3'), ('m5', 'b.m5'), ('c12', 'b.d12 ^ 3'), ('c13', 'b.d13 ^ 3'), ('c23', 'b.d23 ^ 3'), ('c25', 'b.e ^ 3'), ('c35', 'b.f ^ 3'), ('d12', 'b.d12'), ('d13', 'b.d13'), ('d23', 'b.d23'), ('d25', 'b.e'), ('d35', 'b.f'),
    ('x2', 'b.x2'), ('x3', 'b.x3'), ('y2', 'b.y2'), ('y3', 'b.y3'), ('o2', '(1 - b.x2)'), ('o3', '(1 - b.x3)'), ('x23', '(b.x2 - b.x3)'), ('A2', '(1 - b.y2)'), ('A3', '(1 - b.y3)'), ('Dy', '(b.y2 - b.y3)'), ('Y1', 'b.Y1'), ('Yc', '(b.m5 * b.Y1 + b.Yb)'), ('z2', '(z2 b)'), ('a2', 'a2'), ('a3', 'a3'),
    ('dc1', '(b.d13 ^ 3 - b.d12 ^ 3)'), ('dc5', '(b.f ^ 3 - b.e ^ 3)')]; VAL = dict(FLD)
DEF = '''s12 = d12*d12
s13 = d13*d13
s23 = d23*d23
s25 = d25*d25
s35 = d35*d35
w12 = (m1*m2)*((c12*s12)*(o2*o2)) | b.w12
w13 = (m1*m3)*((c13*s13)*(o3*o3)) | b.w13
w15 = m1*m5 | b.w15
w23 = (m2*m3)*((c23*s23)*(x23*x23)) | b.w23
w25 = (m2*m5)*((c25*s25)*(x2*x2)) | b.w25
w35 = (m3*m5)*((c35*s35)*(x3*x3)) | b.w35
qx = (m3*x3)*inv(3) | b.qx
S1 = qx*(m1*dc1) | b.S1
S5 = qx*(m5*dc5) | b.S5
S2 = qx*(((2 + m1*c12) + (m2 + m3)*c23) + m5*c25) | b.S2
S3 = -(qx*(((2 + m1*c13) + (m2 + m3)*c23) + m5*c35)) | b.S3
S12 = qx*(((2 + m1*c13) + (m2 + m3)*c23) + m5*c25) | b.S12
S13 = -(qx*(((2 + m1*c12) + (m2 + m3)*c23) + m5*c35)) | b.S13
S15 = qx*(m1*dc1 + m5*dc5) | b.S15
F2 = m2*x2
F3 = m3*x3
e12 = (m1*m2)*d12
e13 = (m1*m3)*d13
e23 = (m2*m3)*d23
e25 = (m2*m5)*d25
e35 = (m3*m5)*d35
Ms = (m1 + m2) + m3 | b.Ms
Wt = Ms + m5
h12 = (c12*s12)*(A2*A2) | b.h12
h13 = (c13*s13)*(A3*A3) | b.h13'''

REL = '''iA2 = o2*s12 | (1 - b.y2)⁻¹ | inv_of b.d12 B.p12
iA3 = o3*s13 | (1 - b.y3)⁻¹ | inv_of b.d13 B.p13
iDy = x23*s23 | (b.y2 - b.y3)⁻¹ | inv_of b.d23 B.p23
iy2 = x2*s25 | (b.y2)⁻¹ | inv_of b.e B.p25
iy3 = x3*s35 | (b.y3)⁻¹ | inv_of b.f B.p35
u12 = (-z2)*(A2*s12) | -(z2 b) / (1 - b.x2) | div_of (-(z2 b)) B.p12
u13 = (-x3)*(A3*s13) | -b.x3 / (1 - b.x3) | div_of (-b.x3) B.p13
u23 = (z2 - x3)*(Dy*s23) | (z2 b - b.x3) / (b.x2 - b.x3) | div_of (z2 b - b.x3) B.p23
u25 = z2*(y2*s25) | z2 b / b.x2 | div_of (z2 b) B.p25'''
names = {}; F = []; M = []
def ex(t):
    if isinstance(t, ast.Constant): return ('(MQ.int %d)' % t.value, '(mem_iM σ p %d)' % t.value, '((%d : ℤ) : ℂ)' % t.value)
    if isinstance(t, ast.Name):
        if t.id in VAL: return ('X.%s' % t.id, 'h.%s' % t.id, VAL[t.id])
        assert t.id in names, t.id; return ('X.F_%s' % t.id, '(b_%s h h3)' % t.id, names[t.id])
    if isinstance(t, ast.UnaryOp): f, p, v = ex(t.operand); return ('(%s).neg' % f, '(mem_negM %s)' % p, '(-%s)' % v)
    if isinstance(t, ast.Call): return ('(MQ.int 3).inv', '(mem_invM h.H h3 (mem_iM σ p 3))', '((3 : ℤ) : ℂ)⁻¹')
    a, b = ex(t.left), ex(t.right); o = {ast.Mult: ('(%s.mul (%s))', '(mem_mulM h.H %s %s)', '(%s * %s)'), ast.Add: ('(%s.add X.E (%s))', '(mem_addM h.H %s %s)', '(%s + %s)'), ast.Sub: ('(%s.sub X.E (%s))', '(mem_subM h.H %s %s)', '(%s - %s)')}[type(t.op)]; return tuple(o[i] % (('('+a[0]+')' if i == 0 and '.neg' in a[0] or i == 0 and '.inv' in a[0] else a[i]), b[i]) for i in range(3))
SIMP = 'BV.w12, BV.w13, BV.w15, BV.w23, BV.w25, BV.w35, BV.a12, BV.a13, BV.a23, BV.a25, BV.a35, BV.qx, BV.S1, BV.S2, BV.S3, BV.S5, BV.S12, BV.S13, BV.S15, BV.Ms, BV.h12, BV.h13'
for l in DEF.split('\n'):
    n, e = (x.strip() for x in l.split('=', 1)); e, _, v = (x.strip() for x in e.partition('|')); f, p, w = ex(ast.parse(e, mode='eval').body); v = v or w
    F.append('def F_%s (X : BF) : MQ := %s' % (n, f)); M.append('theorem b_%s (h : OkB X σ p b a2 a3) (h3 : (MQ.int 3).ok = true) : (X.F_%s).mem σ p (%s) :=\n  MQ.mem.of_eq %s (by first | (push_cast <;> ring1) | (simp only [%s] <;> push_cast <;> ring1))' % (n, n, v, p, SIMP)); names[n] = v if v.startswith('b.') else '('+v+')'
for l in REL.split('\n'):
    l, v, pr = (x.strip() for x in l.split('|')); n, e = (x.strip() for x in l.split('=', 1)); f, p, w = ex(ast.parse(e, mode='eval').body)
    F.append('def F_%s (X : BF) : MQ := %s' % (n, f)); M.append('theorem b_%s (h : OkB X σ p b a2 a3) (h3 : (MQ.int 3).ok = true) (B : b.Ok) : (X.F_%s).mem σ p (%s) :=\n  MQ.mem.of_eq %s (by rw [%s] <;> push_cast <;> ring1)' % (n, n, v, p, pr)); names[n] = '('+v+')'
nets = {3: dict(wab='w12', wac='w15', wbc='w25', waf='w13', wbf='w23', wcf='w35', yab='A2', yac='1', ybc='y2', yaf='A3', ybf='Dy', ycf='-y3', iyab='iA2', iybc='iy2', iyaf='iA3', iybf='iDy', iycf='-iy3', Fa='m1', Fb='F2', Fc='0', Ff='F3', Fab='-F3', Faf='-F2', Ka='S1', Kb='S2', Kc='S5', Kf='S3', Kab='S12', Kaf='S13',
        eab='e12', eac='w15', ebc='e25', eaf='e13', ebf='e23', ecf='e35', uab='u12', uac='0', ubc='u25', uaf='u13', ubf='u23', ucf='1'),
    2: dict(wab='w13', wac='w15', wbc='w35', waf='w12', wbf='w23', wcf='w25', yab='A3', yac='1', ybc='y3', yaf='A2', ybf='-Dy', ycf='-y2', iyab='iA3', iybc='iy3', iyaf='iA2', iybf='-iDy', iycf='-iy2', Fa='m1', Fb='F3', Fc='0', Ff='F2', Fab='-F2', Faf='-F3', Ka='S1', Kb='S3', Kc='S5', Kf='S2', Kab='S13', Kaf='S12',
        eab='e13', eac='w15', ebc='e35', eaf='e12', ebf='e23', ecf='e25', uab='u13', uac='0', ubc='1', uaf='u12', ubf='u23', ucf='u25'),
    1: dict(wab='w23', wac='w35', wbc='w25', waf='w13', wbf='w12', wcf='w15', yab='-Dy', yac='y3', ybc='y2', yaf='-A3', ybf='-A2', ycf='-1', iyab='-iDy', iybc='iy2', iyaf='-iA3', iybf='-iA2', iycf='-1', Fa='F3', Fb='F2', Fc='0', Ff='m1', Fab='-m1', Faf='-F2', Ka='S3', Kb='S2', Kc='S5', Kf='S1', Kab='-S15', Kaf='S13',
        eab='e23', eac='e35', ebc='e25', eaf='e13', ebf='e12', ecf='w15', uab='u23', uac='1', ubc='u25', uaf='u13', ubf='u12', ucf='0')}
RL = [r.split('=')[0].strip() for r in REL.split('\n')]
def fe(x):
    if x[0] == '-': return '(%s).neg' % fe(x[1:])
    if x in ('0', '1'): return '(MQ.int %s)' % x
    return 'X.%s' % x if x in VAL else 'X.F_%s' % x
def pe(x):
    if x[0] == '-': return '(mem_negM %s)' % pe(x[1:])
    if x in ('0', '1'): return '(mem_iM σ p %s)' % x
    return 'h.%s' % x if x in VAL else ('(b_%s h h3 B)' % x if x in RL else '(b_%s h h3)' % x)
N = []
P = {3: ('X.nf3.F_Pab', 'X.nf3.F_Paf', 'X.nf3.F_Pac', '(m_Pab hN ho)', '(m_Paf hN ho)', '(m_Pac hN ho)'), 2: ('X.nf2.F_Paf', 'X.nf2.F_Pab', 'X.nf2.F_Pac', '(m_Paf hN ho)', '(m_Pab hN ho)', '(m_Pac hN ho)'),
    1: ('X.nf1.F_Pbf.neg', 'X.nf1.F_Paf.neg', 'X.nf1.F_Pcf.neg', '(mem_negM (m_Pbf hN ho))', '(mem_negM (m_Paf hN ho))', '(mem_negM (m_Pcf hN ho))')}
for k in (3, 2, 1):
    d = nets[k]
    N.append('/-- the network with far body %d -/\ndef BF.nf%d (X : BF) : NF where\n  E := X.E\n' % (k, k)+'\n'.join('  %s := %s' % (a, fe(v)) for a, v in d.items()))
    N.append('/-- the seven numbers\' inputs, far body %d -/\ndef BF.af%d (X : BF) : AF where\n  E := X.E\n' % (k, k)+'\n'.join('  %s := %s' % z for z in [('m1', 'X.m1'), ('m2', 'X.m2'), ('m3', 'X.m3'), ('m5', 'X.m5'), ('Ms', 'X.F_Ms'), ('Wt', 'X.F_Wt'), ('z2', 'X.z2'), ('x3', 'X.x3'), ('c12', 'X.c12'), ('c13', 'X.c13'), ('h12', 'X.F_h12'), ('h13', 'X.F_h13'), ('P12', P[k][0]), ('P13', P[k][1]), ('P15', P[k][2]), ('C0', 'X.nf%d.F_C0' % k), ('Q', 'X.nf%d.F_Q' % k), ('Y1', 'X.Y1'), ('Yc', 'X.Yc'), ('y3', 'X.y3'), ('A3', 'X.A3'), ('Dy', 'X.Dy'), ('a2', 'X.a2'), ('a3', 'X.a3'), ('o3', 'X.o3'), ('x23', 'X.x23')]))
T = []
for k in (3, 2, 1):
    d = nets[k]
    T.append('theorem okN%d (h : OkB X σ p b a2 a3) (h3 : (MQ.int 3).ok = true) (B : b.Ok) : OkN X.nf%d σ p (nv%d b) where\n  H := h.H\n' % (k, k, k)+'\n'.join('  %s := MQ.mem.of_eq %s (by simp only [nv%d, BV.w15] <;> push_cast <;> ring)' % (a, pe(v), k) for a, v in d.items()))
    T.append('''/-- **far body %d**: the forms of the seven numbers' inputs hold the block numbers -/
theorem okA%d (h : OkB X σ p b a2 a3) (h3 : (MQ.int 3).ok = true) (B : b.Ok) (ho : X.nf%d.okN = true) : OkA X.af%d σ p (av b a2 a3) ∧ b.T ≠ 0 := by
  have hN := okN%d h h3 B
  have n1 := ne_nF hN ho; have n2 := ne_det hN ho; have n3 := ne_Nf hN ho
  have hT := T_ne%d B n1
  obtain ⟨v12, v13, v15, v0, vQ⟩ := vals%d B hT n1 n2 n3
  refine ⟨?_, hT⟩
  exact OkA.mk h.H h.m1 h.m2 h.m3 h.m5 (b_Ms h h3) (b_Wt h h3) h.z2 h.x3 h.c12 h.c13 (b_h12 h h3) (b_h13 h h3) (MQ.mem.of_eq %s v12.symm) (MQ.mem.of_eq %s v13.symm) (MQ.mem.of_eq %s v15.symm) (MQ.mem.of_eq (m_C0 hN ho) v0.symm) (MQ.mem.of_eq (m_Q hN ho) vQ.symm)
    h.Y1 h.Yc h.y3 h.A3 h.Dy h.a2 h.a3 h.o3 h.x23''' % ((k,)*7+P[k][3:]))
out = '''import RKOMK.LinkV2
import RKOMK.NetFormV1
import RKOMK.AsmFormV1

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-! # RKOMK.BlockFV1 (input 3, corners): A BLOCK AS FORMS IN `COLT.MQ` -> THE SEVEN NUMBERS

`BF`: masses, cubes, distances, `x`, `y` and their differences, `Y1`, `Yc`, `z2 = - m3 x3/m2`, `a2`, `a3`, `c13 - c12`, `c35 - c25` as forms (any chart with three real scales); `OkB` their memberships at a block `b : BV`.
`nf3 nf2 nf1`: the network with far body 3, 2, 1; `af3 af2 af1`: the inputs of RKOMK.AsmFormV1. No reciprocal except `1/3` and those of `okN`, `okAs` (all others by `dx dy d^2 = 1`).
**`okA3`, `okA2`, `okA1`**: `OkA (af ..) (av b a2 a3)` and `T /= 0` from the test `okN`. Standard axioms only. -/

namespace RKOMK

open COLT XGQ
open XGA (PU PU.Box)
open PHCR KGP1.PB RKOMX

/-- a block as forms -/
structure BF where
  E : EV
  ('''+' '.join(a for a, _ in FLD)+''' : MQ)

namespace BF
'''+'\n'.join(F)+'''
end BF

'''+'\n'.join(N)+'''

/-- the forms hold the block -/
structure OkB (X : BF) (σ : Sc) (p : PU) (b : BV) (a2 a3 : ℂ) : Prop where
  H : X.E.Mem σ p
'''+'\n'.join('  %s : X.%s.mem σ p %s' % (a, a, v if v[0] == '(' or ' ' not in v else '('+v+')') for a, v in FLD)+'''

noncomputable section

theorem inv_of {dx dy : ℂ} (d : ℂ) (h : dx * dy * d ^ 2 = 1) : dy⁻¹ = dx * d ^ 2 := by
  have e : dx * d ^ 2 * dy = 1 := by linear_combination h
  exact (eq_inv_of_mul_eq_one_left e).symm
theorem div_of {d dx dy : ℂ} (z : ℂ) (h : dx * dy * d ^ 2 = 1) : z / dx = z * (dy * d ^ 2) := by
  have hx : dx ≠ 0 := by rintro rfl; simp at h
  rw [div_eq_iff hx]; linear_combination (-z) * h

variable {X : BF} {σ : Sc} {p : PU} {b : BV} {a2 a3 : ℂ}
'''+'\n'.join(M)+'''

theorem T_ne3 (B : b.Ok) (h : (nv3 b).V_nF ≠ 0) : b.T ≠ 0 := by
  intro h0; apply h
  have com := com' B
  obtain ⟨f1, f2, f3, f5⟩ := rowsY B
  have e : (nv3 b).V_nF = b.T := by
    have t : b.T = tau b.w12 b.w13 b.w15 b.w23 b.w25 b.w35 := rfl
    rw [t]; simp only [NV.V_nF, NV.V_tc, NV.V_ta, nv3]; unfold tau
    rw [f1, f2, f3]; linear_combination (-(b.w12 * b.w35 + b.w13 * b.w25 + b.w12 * b.w13 + b.w12 * b.w23 + b.w13 * b.w23)) * f5
  rw [e, h0]
theorem T_ne2 (B : b.Ok) (h : (nv2 b).V_nF ≠ 0) : b.T ≠ 0 := by
  intro h0; apply h
  obtain ⟨f1, f2, f3, f5⟩ := rowsY B
  have e : (nv2 b).V_nF = b.T := by
    have t : b.T = tau b.w12 b.w13 b.w15 b.w23 b.w25 b.w35 := rfl
    rw [t]; simp only [NV.V_nF, NV.V_tc, NV.V_ta, nv2]; unfold tau
    rw [f1, f2, f3]; linear_combination (-(b.w12 * b.w35 + b.w13 * b.w25 + b.w12 * b.w13 + b.w12 * b.w23 + b.w13 * b.w23)) * f5
  rw [e, h0]
theorem T_ne1 (B : b.Ok) (h : (nv1 b).V_nF ≠ 0) : b.T ≠ 0 := by
  intro h0; apply h
  obtain ⟨f1, f2, f3, f5⟩ := rowsY B
  have e : (nv1 b).V_nF = b.T * b.y3 := by
    have t : b.T = tau b.w12 b.w13 b.w15 b.w23 b.w25 b.w35 := rfl
    rw [t]; simp only [NV.V_nF, NV.V_tc, NV.V_ta, nv1]; unfold tau
    rw [f1, f2, f3]; linear_combination (-(b.w23 * b.w15 + b.w13 * b.w25 + b.w12 * b.w13 + b.w12 * b.w23 + b.w13 * b.w23)) * f5
  rw [e, h0, zero_mul]

'''+'\n\n'.join(T)+'''

end

end RKOMK

#print axioms RKOMK.okA3
#print axioms RKOMK.okA2
#print axioms RKOMK.okA1
'''
open(sys.argv[1]+'/BlockFV1.lean', 'w').write(out); print('written', len(F), 'forms')
