#!/usr/bin/env python3
"""bm_follow_v1.py OUTDIR KEY PARTDIR: the module that states the exclusion at both members, from signm<SUFFIX>.json of follow_rows_v1.py"""
import json, os, sys
sys.set_int_max_str_digits(0); od, tag, pd = sys.argv[1:4]; d = json.load(open(os.path.join(pd, 'signmW.json'))); C = json.load(open(os.path.join(pd, 'cert.json'))); J = int(C['J']); assert d['ok'] and d['J'] == J and os.path.basename(d['nzfile']) == 'nz_w0S_v1.py' and [d['oX'], d['oY']] == [103, 104], (d['ok'], d['nzfile'], d['oX'], d['oY']); mod = 'N3BW.W' + tag


def ins(t):
    k = t[0]; return '.kmul %d (%d) (%d)' % (t[1], t[2], t[3]) if k == 'kmul' else '.cst (%d) (%d)' % (t[1], t[2]) if k == 'cst' else '.cstD (%d) (%d) %d' % (t[1], t[2], t[3]) if k == 'cstD' else '.neg %d' % t[1] if k == 'neg' else '.%s %d %d' % (k, t[1], t[2])


B = d['SB']; sb = ', '.join('%s := %d' % (k, B[k]) for k in ('p0', 'q0', 'u0', 'v0', 'p1', 'q1', 'u1', 'v1', 'p2', 'q2', 'u2', 'v2', 'Dn', 'Nn', 'g0', 'dl', 'g1', 'x2', 'y2', 'g2')); nz = 'KDWS.NzS0'; a = '8 %d (%s.nzB ++ ext) [%d, %d, %s.oC]' % (J, nz, d['rw'], d['rt'], nz); rows = 'rowsF (symReg %s) 19 b' % a
t = '''import %(mod)sPOS
import %(mod)sPT
import FLS.SignBothV1
import KDWS.NzS0V1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # %(mod)sBM (farLink1, pd/KDPAIR_F1/bmf_v1.py): BOTH MEMBERS of the pair box %(tag)s of the kind without w (weight 0, J = %(J)d) by the sign of the tail mass (route S, X / Y = mu),
with a multiplier that follows the members (FLS.SignBothV1): `ext` = A = A0 + A1 z_%(J)d close to 1 / Y at both zeros, w = X A, t = Y A.  The rows N3BW.WNORM%(tag)s are `FLS.rowsF` over the pair values of w, t, C23
(kernel comparison), positive on the tube (%(mod)sPOS.pos).  **`both`**: Re (X conj Y) < 0 and C23 is not 0 at c + eta v for every root eta of eta ^ 2 = D: the statement of KDWS.signC_root.  Standard axioms only. -/

namespace %(mod)sBM

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG RT2PAIR RT2PAIR.ChartP E3KP NTCHART1.PN FLS ComplexConjugate

/-- the multiplier and the two products -/
def ext : List Ins := [%(ext)s]

/-- the constants of the rows -/
def b : SB := { %(sb)s }

theorem hS : SymT %(a)s (%(rows)s) %(mod)sPT.T :=
  symT_mk (nzB := N3BW.WNORM%(tag)s.nzBody) (nzO := N3BW.WNORM%(tag)s.nzOut) (M := N3BW.WNORM%(tag)s.M) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun q y hy i hi => %(mod)sPOS.pos q y hy i hi)

/-- **both members** -/
theorem both {p : Fin 3 → ℝ} (hp : p ∈ QT %(mod)sPT.T) {c v : RT2PAIR.Vec 8} {D η : ℂ}
    (hb : (bx %(mod)sPT.T 8 %(J)d).In p c v D) (h1 : v ⟨%(J)d, %(mod)sPT.pt.hJ⟩ = 1) (hη : η ^ 2 = D) :
    (chartRow 8 %(nz)s.nzB [%(nz)s.oX, %(nz)s.oY] (pad (c + η • v)) (pp p) 0 * conj (chartRow 8 %(nz)s.nzB [%(nz)s.oX, %(nz)s.oY] (pad (c + η • v)) (pp p) 1)).re < 0 ∧
      ∀ i < [%(nz)s.oC].length, chartRow 8 %(nz)s.nzB [%(nz)s.oC] (pad (c + η • v)) (pp p) i ≠ 0 :=
  FLS.both (rA := %(rA)d) %(mod)sPT.pt hS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp hb h1 hη

end %(mod)sBM

#print axioms %(mod)sBM.both
''' % dict(mod=mod, tag=tag, J=J, ext=', '.join(ins(x) for x in d['ext']), sb=sb, a=a, rows=rows, nz=nz, rA=d['rA'])
open(os.path.join(od, 'N3BW', 'W%sBM.lean' % tag), 'w').write(t); print('wrote BM (multiplier)', tag, 'J', J, 'ext', len(d['ext']))
