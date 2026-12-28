0
import sys, ast
FLD = 'wab wac wbc waf wbf wcf yab yac ybc yaf ybf ycf iyab iybc iyaf iybf iycf Fa Fb Fc Ff Fab Faf Ka Kb Kc Kf Kab Kaf eab eac ebc eaf ebf ecf uab uac ubc uaf ubf ucf'.split()
DEF = '''tc = (wbc*wbf + wbc*wcf) + wbf*wcf # trees on b, c, f
ta = (wab*waf + wab*wbf) + waf*wbf # trees on a, b, f
nF = ((Fa*tc + Fab*(wab*wcf)) + Faf*(waf*wbc)) - Fc*ta # tree sum times y_a - y_c
nK = ((Ka*tc + Kab*(wab*wcf)) + Kaf*(waf*wbc)) - Kc*ta # tree sum times P_a - P_c
inF = inv(nF)
al = nK*inF # the common slope of the cluster
Nb = (wab + wbc) + wbf
Nf = (waf + wcf) + wbf
kb = Kb - al*Fb
kf = Kf - al*Ff
det = Nb*Nf - wbf*wbf
idet = inv(det)
iNf = inv(Nf)
rb = (Nf*kb + wbf*kf)*idet # the rest on body b
rf = (kf + wbf*rb)*iNf # the rest on the far body
Pab = al*yab - rb
Pac = al*yac
Pbc = al*ybc + rb
Paf = al*yaf - rf
Pbf = (al*ybf + rb) - rf
Pcf = al*ycf - rf
ga = Fa - waf*yaf
gb = Fb - wbf*ybf
Ec = yac*ga + ybc*gb # energy of the cluster
dab = -(rb*iyab)
dbc = rb*iybc
rb2 = rb*rb
s1 = rb*gb # sum e d
s2 = rb2*(wab + wbc) # sum e d^2
s3 = (rb2*rb)*(wbc*iybc - wab*iyab) # sum e d^3
xab = eab*uab
xbc = ebc*ubc
xac = eac*uac
zab = xab*uab
zbc = xbc*ubc
zac = xac*uac
qab = xab*dab
qbc = xbc*dbc
eu = (xab + xbc) + xac
eud = qab + qbc
eudd = qab*dab + qbc*dbc
euu = (zab + zbc) + zac
euud = zab*dab + zbc*dbc
euuu = (zab*uab + zbc*ubc) + zac*uac
al2 = al*al
C0a = (al2*al)*(5*Ec) + (15*(al2*s1) + 3*(al2*eu))
C0b = al*((15*s2 + 6*eud) + 3*euu)
C0c = ((5*s3 + 3*eudd) + 3*euud) + 5*euuu
vaf = Paf*iyaf
vbf = Pbf*iybf
vcf = Pcf*iycf
caf = eaf*((uaf*uaf)*(5*uaf + 3*vaf) + (vaf*vaf)*(3*uaf + 5*vaf))
cbf = ebf*((ubf*ubf)*(5*ubf + 3*vbf) + (vbf*vbf)*(3*ubf + 5*vbf))
ccf = ecf*((ucf*ucf)*(5*ucf + 3*vcf) + (vcf*vcf)*(3*ucf + 5*vcf))
C0 = ((C0a + C0b) + C0c) + ((caf + cbf) + ccf) # pair sum of cubes
qaf = eaf*(uaf*uaf - vaf*vaf)
qbf = ebf*(ubf*ubf - vbf*vbf)
qcf = ecf*(ucf*ucf - vcf*vcf)
Q = ((euu - al2*Ec) - (2*(al*s1) + s2)) + ((qaf + qbf) + qcf) # pair sum of squares'''
INV = ['nF', 'det', 'Nf']; names = []; F = []; V = []; M = []
def ex(t):
    if isinstance(t, ast.Constant): return ('(MQ.int %d)' % t.value, '(mem_iM σ p %d)' % t.value, '(%d : ℂ)' % t.value)
    if isinstance(t, ast.Name):
        if t.id in FLD: return ('N.%s' % t.id, 'h.%s' % t.id, 'n.%s' % t.id)
        assert t.id in names, t.id; return ('(N.F_%s)' % t.id, '(m_%s h ho)' % t.id, '(n.V_%s)' % t.id)
    if isinstance(t, ast.UnaryOp): f, p, v = ex(t.operand); return ('(%s.neg)' % f, '(mem_negM %s)' % p, '(-%s)' % v)
    if isinstance(t, ast.Call): f, p, v = ex(t.args[0]); return ('(%s.inv)' % f, '(mem_invM h.H (ok_%s ho) %s)' % (t.args[0].id, p), '(%s)⁻¹' % v)
    a, b = ex(t.left), ex(t.right); o = {ast.Mult: ('(%s.mul %s)', '(mem_mulM h.H %s %s)', '(%s * %s)'), ast.Add: ('(%s.add N.E %s)', '(mem_addM h.H %s %s)', '(%s + %s)'), ast.Sub: ('(%s.sub N.E %s)', '(mem_subM h.H %s %s)', '(%s - %s)')}[type(t.op)]; return tuple(o[i] % (a[i], b[i]) for i in range(3))
for l in DEF.split('\n'):
    l, _, com = l.partition('#'); n, e = (x.strip() for x in l.split('=', 1)); f, p, v = ex(ast.parse(e, mode='eval').body); doc = '/-- %s -/\n' % com.strip() if com.strip() else ''
    F.append(doc+'def F_%s (N : NF) : MQ := %s' % (n, f)); V.append(doc+'def V_%s (n : NV) : ℂ := %s' % (n, v)); M.append('theorem m_%s (h : OkN N σ p n) (ho : N.okN = true) : (N.F_%s).mem σ p (n.V_%s) :=\n  MQ.mem.of_eq %s (by simp only [NV.V_%s] <;> push_cast <;> ring)' % (n, n, n, p, n)); names.append(n)
H1 = '''set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
'''
val = '''import Mathlib

'''+H1+'''
/-! # RKOMX.NetValV1 (input 3, corners): FOUR NODES WITH A TIGHT CLUSTER, VALUES

Nodes `a, b, c` (cluster) and `f` (far body), conductances `w`, an exact solution `y` with sources `F` and the wanted solution `P` with sources `K`.
`P = al y + r`, `al = n(K)/n(F)`, `r_a = r_c = 0`; energy of the cluster `Ec` from the sources; `C0 = sum e P3(u, P/y)`, `Q = sum e (u^2 - (P/y)^2)` without the sums that cancel.
**`net_vals`**: these are the potential differences and the two pair sums of ANY solution `P` (network equations of `y` and `P`, `e = w y^2`, `n(F), det, N_f /= 0`). Mathlib only; standard axioms only. -/

namespace RKOMX

noncomputable section

/-- the numbers of a network with a cluster -/
structure NV where
  ('''+' '.join(FLD)+''' : ℂ)

namespace NV
'''+'\n'.join(V)+'''
end NV

/-- `P3 (u, v) = 5 u^3 + 3 u^2 v + 3 u v^2 + 5 v^3` -/
def pp3 (u v : ℂ) : ℂ := 5 * u ^ 3 + 3 * u ^ 2 * v + 3 * u * v ^ 2 + 5 * v ^ 3

/-- the network equations of `y` (sources `F`) and `P` (sources `K`) and the weights `e = w y^2` -/
structure NetOk (n : NV) (ya yb yc yf Pa Pb Pc Pf : ℂ) : Prop where
  yab : n.yab = ya - yb
  yac : n.yac = ya - yc
  ybc : n.ybc = yb - yc
  yaf : n.yaf = ya - yf
  ybf : n.ybf = yb - yf
  ycf : n.ycf = yc - yf
  iab : n.iyab * n.yab = 1
  ibc : n.iybc * n.ybc = 1
  Fa : n.Fa = n.wab * (ya - yb) + n.wac * (ya - yc) + n.waf * (ya - yf)
  Fb : n.Fb = n.wab * (yb - ya) + n.wbc * (yb - yc) + n.wbf * (yb - yf)
  Fc : n.Fc = n.wac * (yc - ya) + n.wbc * (yc - yb) + n.wcf * (yc - yf)
  Ff : n.Ff = n.waf * (yf - ya) + n.wbf * (yf - yb) + n.wcf * (yf - yc)
  Fab : n.Fab = n.Fa + n.Fb
  Faf : n.Faf = n.Fa + n.Ff
  Ka : n.Ka = n.wab * (Pa - Pb) + n.wac * (Pa - Pc) + n.waf * (Pa - Pf)
  Kb : n.Kb = n.wab * (Pb - Pa) + n.wbc * (Pb - Pc) + n.wbf * (Pb - Pf)
  Kc : n.Kc = n.wac * (Pc - Pa) + n.wbc * (Pc - Pb) + n.wcf * (Pc - Pf)
  Kf : n.Kf = n.waf * (Pf - Pa) + n.wbf * (Pf - Pb) + n.wcf * (Pf - Pc)
  Kab : n.Kab = n.Ka + n.Kb
  Kaf : n.Kaf = n.Ka + n.Kf
  eab : n.eab = n.wab * n.yab ^ 2
  eac : n.eac = n.wac * n.yac ^ 2
  ebc : n.ebc = n.wbc * n.ybc ^ 2

variable {n : NV} {ya yb yc yf Pa Pb Pc Pf : ℂ}

/-- the tree sum -/
def ntau (n : NV) : ℂ := n.wab * n.wac * n.wbf + n.wab * n.wac * n.wcf + n.wab * n.wac * n.waf + n.wab * n.wbc * n.waf + n.wab * n.wbc * n.wbf + n.wab * n.wbc * n.wcf + n.wab * n.waf * n.wcf + n.wab * n.wbf * n.wcf +
  n.wac * n.wbc * n.waf + n.wac * n.wbc * n.wbf + n.wac * n.wbc * n.wcf + n.wac * n.waf * n.wbf + n.wac * n.wbf * n.wcf + n.wbc * n.waf * n.wbf + n.wbc * n.waf * n.wcf + n.waf * n.wbf * n.wcf

theorem nF_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) : n.V_nF = ntau n * (ya - yc) := by
  simp only [NV.V_nF, NV.V_tc, NV.V_ta, ntau]
  rw [h.Fab, h.Faf, h.Fa, h.Fb, h.Fc, h.Ff]; ring
theorem nK_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) : n.V_nK = ntau n * (Pa - Pc) := by
  simp only [NV.V_nK, NV.V_tc, NV.V_ta, ntau]
  rw [h.Kab, h.Kaf, h.Ka, h.Kb, h.Kc, h.Kf]; ring

theorem al_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) : n.V_al * (ya - yc) = Pa - Pc := by
  have e := nF_eq h; have e' := nK_eq h
  have hT : ntau n ≠ 0 := by intro h0; apply h1; rw [e, h0, zero_mul]
  have hi : n.V_inF * n.V_nF = 1 := by simp only [NV.V_inF]; exact inv_mul_cancel₀ h1
  simp only [NV.V_al]
  apply mul_left_cancel₀ hT
  linear_combination (-(n.V_nK * n.V_inF)) * e + n.V_nK * hi + e'

theorem kb_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) :
    n.V_kb = n.V_Nb * ((Pb - Pc) - n.V_al * (yb - yc)) - n.wbf * ((Pf - Pc) - n.V_al * (yf - yc)) := by
  have a := al_eq h h1
  simp only [NV.V_kb, NV.V_Nb]
  rw [h.Kb, h.Fb]; linear_combination n.wab * a
theorem kf_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) :
    n.V_kf = n.V_Nf * ((Pf - Pc) - n.V_al * (yf - yc)) - n.wbf * ((Pb - Pc) - n.V_al * (yb - yc)) := by
  have a := al_eq h h1
  simp only [NV.V_kf, NV.V_Nf]
  rw [h.Kf, h.Ff]; linear_combination n.waf * a

theorem rb_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) (h2 : n.V_det ≠ 0) : n.V_rb = (Pb - Pc) - n.V_al * (yb - yc) := by
  have e1 := kb_eq h h1; have e2 := kf_eq h h1
  have hi : n.V_idet * n.V_det = 1 := by simp only [NV.V_idet]; exact inv_mul_cancel₀ h2
  have hd : n.V_det = n.V_Nb * n.V_Nf - n.wbf * n.wbf := rfl
  have hr : n.V_rb = (n.V_Nf * n.V_kb + n.wbf * n.V_kf) * n.V_idet := rfl
  rw [hr, e1, e2]
  generalize (Pb - Pc) - n.V_al * (yb - yc) = X
  generalize (Pf - Pc) - n.V_al * (yf - yc) = Y
  rw [hd] at hi
  linear_combination X * hi
theorem rf_eq (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) (h2 : n.V_det ≠ 0) (h3 : n.V_Nf ≠ 0) : n.V_rf = (Pf - Pc) - n.V_al * (yf - yc) := by
  have e1 := rb_eq h h1 h2; have e2 := kf_eq h h1
  have hi : n.V_iNf * n.V_Nf = 1 := by simp only [NV.V_iNf]; exact inv_mul_cancel₀ h3
  have hr : n.V_rf = (n.V_kf + n.wbf * n.V_rb) * n.V_iNf := rfl
  rw [hr, e1, e2]
  generalize (Pb - Pc) - n.V_al * (yb - yc) = X
  generalize (Pf - Pc) - n.V_al * (yf - yc) = Y
  linear_combination Y * hi

/-- **the six potential differences** -/
theorem net_P (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) (h2 : n.V_det ≠ 0) (h3 : n.V_Nf ≠ 0) :
    n.V_Pab = Pa - Pb ∧ n.V_Pac = Pa - Pc ∧ n.V_Pbc = Pb - Pc ∧ n.V_Paf = Pa - Pf ∧ n.V_Pbf = Pb - Pf ∧ n.V_Pcf = Pc - Pf := by
  have a := al_eq h h1; have b := rb_eq h h1 h2; have f := rf_eq h h1 h2 h3
  simp only [NV.V_Pab, NV.V_Pac, NV.V_Pbc, NV.V_Paf, NV.V_Pbf, NV.V_Pcf]
  rw [h.yab, h.yac, h.ybc, h.yaf, h.ybf, h.ycf, b, f]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination a
  · linear_combination a
  · ring
  · linear_combination a
  · ring
  · ring

/-- the sums over the cluster -/
theorem clus_sums (h : NetOk n ya yb yc yf Pa Pb Pc Pf) :
    n.V_Ec = n.eab + n.eac + n.ebc ∧ n.V_s1 = n.eab * n.V_dab + n.ebc * n.V_dbc ∧ n.V_s2 = n.eab * n.V_dab ^ 2 + n.ebc * n.V_dbc ^ 2 ∧
      n.V_s3 = n.eab * n.V_dab ^ 3 + n.ebc * n.V_dbc ^ 3 := by
  have i1 := h.iab; have i2 := h.ibc
  have ga : n.V_ga = n.wab * n.yab + n.wac * n.yac := by simp only [NV.V_ga]; rw [h.Fa, h.yab, h.yac, h.yaf]; ring
  have gb : n.V_gb = n.wbc * n.ybc - n.wab * n.yab := by simp only [NV.V_gb]; rw [h.Fb, h.yab, h.ybc, h.ybf]; ring
  have t : n.yac = n.yab + n.ybc := by rw [h.yac, h.yab, h.ybc]; ring
  have r1 : n.V_dab = -(n.V_rb * n.iyab) := rfl
  have r2 : n.V_dbc = n.V_rb * n.iybc := rfl
  rw [h.eab, h.eac, h.ebc, r1, r2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [NV.V_Ec]; rw [ga, gb, t]; ring
  · simp only [NV.V_s1]; rw [gb]; linear_combination (n.wab * n.yab * n.V_rb) * i1 - (n.wbc * n.ybc * n.V_rb) * i2
  · simp only [NV.V_s2, NV.V_rb2]; linear_combination (-(n.wab * n.V_rb ^ 2 * (n.iyab * n.yab + 1))) * i1 - (n.wbc * n.V_rb ^ 2 * (n.iybc * n.ybc + 1)) * i2
  · simp only [NV.V_s3, NV.V_rb2]; linear_combination (n.wab * n.V_rb ^ 3 * n.iyab * (n.iyab * n.yab + 1)) * i1 - (n.wbc * n.V_rb ^ 3 * n.iybc * (n.iybc * n.ybc + 1)) * i2

/-- **the two pair sums** (`P/y` in the cluster is `al + d`) -/
theorem net_sums (h : NetOk n ya yb yc yf Pa Pb Pc Pf) (h1 : n.V_nF ≠ 0) (h2 : n.V_det ≠ 0) (h3 : n.V_Nf ≠ 0) (iac : ℂ) (hac : iac * n.yac = 1) :
    n.V_C0 = n.eab * pp3 n.uab ((Pa - Pb) * n.iyab) + n.eac * pp3 n.uac ((Pa - Pc) * iac) + n.ebc * pp3 n.ubc ((Pb - Pc) * n.iybc) +
        n.eaf * pp3 n.uaf ((Pa - Pf) * n.iyaf) + n.ebf * pp3 n.ubf ((Pb - Pf) * n.iybf) + n.ecf * pp3 n.ucf ((Pc - Pf) * n.iycf) ∧
      n.V_Q = n.eab * (n.uab ^ 2 - ((Pa - Pb) * n.iyab) ^ 2) + n.eac * (n.uac ^ 2 - ((Pa - Pc) * iac) ^ 2) + n.ebc * (n.ubc ^ 2 - ((Pb - Pc) * n.iybc) ^ 2) +
        n.eaf * (n.uaf ^ 2 - ((Pa - Pf) * n.iyaf) ^ 2) + n.ebf * (n.ubf ^ 2 - ((Pb - Pf) * n.iybf) ^ 2) + n.ecf * (n.ucf ^ 2 - ((Pc - Pf) * n.iycf) ^ 2) := by
  obtain ⟨pab, pac, pbc, paf, pbf, pcf⟩ := net_P h h1 h2 h3
  obtain ⟨e0, e1, e2, e3⟩ := clus_sums h
  have wab : (Pa - Pb) * n.iyab = n.V_al + n.V_dab := by rw [← pab]; simp only [NV.V_Pab, NV.V_dab]; linear_combination n.V_al * h.iab
  have wbc : (Pb - Pc) * n.iybc = n.V_al + n.V_dbc := by rw [← pbc]; simp only [NV.V_Pbc, NV.V_dbc]; linear_combination n.V_al * h.ibc
  have wac : (Pa - Pc) * iac = n.V_al := by rw [← pac]; simp only [NV.V_Pac]; linear_combination n.V_al * hac
  have waf : (Pa - Pf) * n.iyaf = n.V_vaf := by rw [← paf]; rfl
  have wbf : (Pb - Pf) * n.iybf = n.V_vbf := by rw [← pbf]; rfl
  have wcf : (Pc - Pf) * n.iycf = n.V_vcf := by rw [← pcf]; rfl
  rw [wab, wbc, wac, waf, wbf, wcf]
  constructor
  · simp only [NV.V_C0, NV.V_C0a, NV.V_C0b, NV.V_C0c, NV.V_caf, NV.V_cbf, NV.V_ccf, NV.V_eu, NV.V_eud, NV.V_eudd, NV.V_euu, NV.V_euud, NV.V_euuu, NV.V_al2, NV.V_qab, NV.V_qbc, NV.V_zab, NV.V_zbc, NV.V_zac, NV.V_xab, NV.V_xbc, NV.V_xac, pp3]
    rw [e0, e1, e2, e3]; ring
  · simp only [NV.V_Q, NV.V_qaf, NV.V_qbf, NV.V_qcf, NV.V_euu, NV.V_al2, NV.V_zab, NV.V_zbc, NV.V_zac, NV.V_xab, NV.V_xbc, NV.V_xac]
    rw [e0, e1, e2]; ring

end

end RKOMX

#print axioms RKOMX.net_P
#print axioms RKOMX.net_sums
'''
frm = '''import RKOMX.NetValV1
import COLT.MQV1

'''+H1+'''
/-! # RKOMX.NetFormV1 (input 3, corners): THE NETWORK WITH A TIGHT CLUSTER, FORMS IN `COLT.MQ`

`NF`: the numbers of RKOMX.NetValV1 as forms; `OkN` their memberships; `okN` the three reciprocals `n(F)`, `det`, `N_f`; `F_x` the forms, `m_x : (N.F_x).mem sigma p (n.V_x)`. Standard axioms only. -/

namespace RKOMX

open COLT XGQ
open XGA (PU PU.Box)

/-- the network as forms -/
structure NF where
  E : EV
  ('''+' '.join(FLD)+''' : MQ)

namespace NF
'''+'\n'.join(F)+'''
/-- the three reciprocals -/
def okN (N : NF) : Bool := N.F_nF.ok && N.F_det.ok && N.F_Nf.ok
end NF

/-- the forms hold the numbers of a point -/
structure OkN (N : NF) (σ : Sc) (p : PU) (n : NV) : Prop where
  H : N.E.Mem σ p
'''+'\n'.join('  %s : N.%s.mem σ p n.%s' % (x, x, x) for x in FLD)+'''

noncomputable section
variable {N : NF} {σ : Sc} {p : PU} {n : NV}
theorem ok_nF (ho : N.okN = true) : (N.F_nF).ok = true := by simp only [NF.okN, Bool.and_eq_true] at ho; exact ho.1.1
theorem ok_det (ho : N.okN = true) : (N.F_det).ok = true := by simp only [NF.okN, Bool.and_eq_true] at ho; exact ho.1.2
theorem ok_Nf (ho : N.okN = true) : (N.F_Nf).ok = true := by simp only [NF.okN, Bool.and_eq_true] at ho; exact ho.2
'''+'\n'.join(M)+'''
theorem ne_nF (h : OkN N σ p n) (ho : N.okN = true) : n.V_nF ≠ 0 := ok_ne h.H (ok_nF ho) (m_nF h ho)
theorem ne_det (h : OkN N σ p n) (ho : N.okN = true) : n.V_det ≠ 0 := ok_ne h.H (ok_det ho) (m_det h ho)
theorem ne_Nf (h : OkN N σ p n) (ho : N.okN = true) : n.V_Nf ≠ 0 := ok_ne h.H (ok_Nf ho) (m_Nf h ho)
end

end RKOMX

#print axioms RKOMX.m_C0
#print axioms RKOMX.m_Q
#print axioms RKOMX.ne_nF
'''
open(sys.argv[1]+'/NetValV1.lean', 'w').write(val.replace('RKOMX', 'RKOMK')); open(sys.argv[1]+'/NetFormV1.lean', 'w').write(frm.replace('RKOMX', 'RKOMK')); print('written', len(names), 'nodes')
