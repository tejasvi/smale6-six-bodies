#!/usr/bin/env python3
"""bm_follow_v2.py OUTDIR KEY PARTDIR: the module that states the exclusion at both members, from signm<SUFFIX>.json of follow_rows_v2.py"""
import json, os, sys
sys.set_int_max_str_digits(0); od, tag, pd = sys.argv[1:4]; suf, PRG, BM, NO, PO = sys.argv[4:9] if len(sys.argv) > 4 else ('W', 'KDWS.NzS0', 'BM', 'WNORM', 'POS'); d = json.load(open(os.path.join(pd, 'signm%s.json' % suf))); C = json.load(open(os.path.join(pd, 'cert.json'))); J = int(C['J']); assert d['ok'] and d['J'] == J; mod = 'N3BW.W' + tag


def ins(t):
    k = t[0]; return '.kmul %d (%d) (%d)' % (t[1], t[2], t[3]) if k == 'kmul' else '.cst (%d) (%d)' % (t[1], t[2]) if k == 'cst' else '.cstD (%d) (%d) %d' % (t[1], t[2], t[3]) if k == 'cstD' else '.neg %d' % t[1] if k == 'neg' else '.%s %d %d' % (k, t[1], t[2])


B = d['SB']; lit = lambda x: 'true' if x is True else 'false' if x is False else '%d' % x; sb = ', '.join('%s := %s' % (k, lit(B[k])) for k in ('u0', 'n0', 'v0', 'u1', 'n1', 'v1', 'u2', 'n2', 'v2', 'c', 'g0', 'm', 'h0', 'dl', 'g1', 'h1', 'ax', 's', 'g2')); nz = PRG; a = '8 %d (%s.nzB ++ ext) [%d, %d, %s.oC]' % (J, nz, d['rw'], d['rt'], nz); rows = 'rowsG (symReg %s) 19 b' % a
t = '''import %(mod)s%(PO)s
import %(mod)sPT
import FLS.SignBothV2
import %(nz)sV1

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # %(mod)s%(BM)s (farLink1, pd/KDPAIR_F1/bmf_v2.py): BOTH MEMBERS of the pair box %(tag)s of the kind without w (weight 0, J = %(J)d) by the sign of X / Y of the program %(nz)s,
with a multiplier that follows the members (FLS.SignBothV2): `ext` = A = A0 + A1 z_%(J)d close to 1 / Y at both zeros, w = X A, t = Y A.  The rows N3BW.%(NO)s%(tag)s are `FLS2.rowsG` over the pair values of w, t, C23
(kernel comparison), positive on the tube (%(mod)s%(PO)s.pos).  **`both`**: Re (X conj Y) < 0 and C23 is not 0 at c + eta v for every root eta of eta ^ 2 = D: the statement of KDWS.signC_root.  Standard axioms only. -/

namespace %(mod)s%(BM)s

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG RT2PAIR RT2PAIR.ChartP E3KP NTCHART1.PN FLS FLS2 ComplexConjugate

/-- the multiplier and the two products -/
def ext : List Ins := [%(ext)s]

/-- the constants of the rows -/
def b : SB2 := { %(sb)s }

theorem hS : SymT %(a)s (%(rows)s) %(mod)sPT.T :=
  symT_mk (nzB := N3BW.%(NO)s%(tag)s.nzBody) (nzO := N3BW.%(NO)s%(tag)s.nzOut) (M := N3BW.%(NO)s%(tag)s.M) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun q y hy i hi => %(mod)s%(PO)s.pos q y hy i hi)

/-- **both members** -/
theorem both {p : Fin 3 → ℝ} (hp : p ∈ QT %(mod)sPT.T) {c v : RT2PAIR.Vec 8} {D η : ℂ}
    (hb : (bx %(mod)sPT.T 8 %(J)d).In p c v D) (h1 : v ⟨%(J)d, %(mod)sPT.pt.hJ⟩ = 1) (hη : η ^ 2 = D) :
    (chartRow 8 %(nz)s.nzB [%(nz)s.oX, %(nz)s.oY] (pad (c + η • v)) (pp p) 0 * conj (chartRow 8 %(nz)s.nzB [%(nz)s.oX, %(nz)s.oY] (pad (c + η • v)) (pp p) 1)).re < 0 ∧
      ∀ i < [%(nz)s.oC].length, chartRow 8 %(nz)s.nzB [%(nz)s.oC] (pad (c + η • v)) (pp p) i ≠ 0 :=
  FLS2.both2 (rA := %(rA)d) %(mod)sPT.pt hS (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hp hb h1 hη

end %(mod)s%(BM)s

#print axioms %(mod)s%(BM)s.both
''' % dict(mod=mod, tag=tag, J=J, ext=', '.join(ins(x) for x in d['ext']), sb=sb, a=a, rows=rows, nz=nz, BM=BM, NO=NO, PO=PO, rA=d['rA'])
open(os.path.join(od, 'N3BW', 'W%s%s.lean' % (tag, BM)), 'w').write(t); print('wrote BM (multiplier)', tag, 'J', J, 'ext', len(d['ext']))
