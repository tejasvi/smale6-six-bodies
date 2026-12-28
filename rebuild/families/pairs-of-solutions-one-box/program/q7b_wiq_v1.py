#!/usr/bin/env python3
"""writes the module that states the box in the parameters"""


import json
import os
import sys
from fractions import Fraction as Fr
sys.set_int_max_str_digits(0)


def q(x):
    return '(%d / %d : ℚ)' % (x.numerator, x.denominator) if x.denominator != 1 else '(%d : ℚ)' % x.numerator


def main():
    od, t, cp = sys.argv[1:4]
    depth = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    C = json.load(open(cp))
    S = int(C.get('SDATA', 64))
    lo, hi = [], []
    for k in range(3):
        terms = {tuple(m): int(v) for m, v in C['pcs'][k]}
        c = terms.get((0, 0, 0), 0)
        e = [0, 0, 0]
        e[k] = 1
        h = terms[tuple(e)]
        assert set(terms) <= {(0, 0, 0), tuple(e)}, 'parameter map not affine in its own pin'
        lo.append(Fr(c - abs(h), 2 ** S))
        hi.append(Fr(c + abs(h), 2 ** S))
    note = ''
    if 'table_' + 'cell' in C or 'p0' in C:
        p0, H = C['p0'], C['H']
        dev = max(abs(float(lo[k]) - (p0[k] - H[k])) + abs(float(hi[k]) - (p0[k] + H[k])) for k in range(3))
        note = 'box = p0 -+ H of the certificate up to %.1e' % dev
    m = 'N3BW.W%sIQ' % t
    pt = 'N3BW.W%sPT' % t
    lot, hit = '(%s, %s, %s)' % tuple(q(x) for x in lo), '(%s, %s, %s)' % tuple(q(x) for x in hi)
    txt = '''import %(pt)s
import SM1K.XGBoxMcsV1c

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # %(m)s: the parameter box of the W pair box %(t)s and **`inQT`**
`box ρ`: e, s = q^4, v of ρ in the tube's own parameter box (exact rationals; %(note)s).  `inQT`: every such ρ lies in `E3KP.QT %(pt)s.T`, by the kernel check
`PK2.RG.boxMcs` (stripMass1's copy SM1K.XGBoxMcsV1c of evalXtree1's PK2R.XGBoxMcsV1) and `PTube1.boxMcs_sound`.  Standard axioms only. -/

namespace %(m)s

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG RT2PAIR RT2PAIR.ChartP E3KP

/-- the parameter box of the tube (e, s = q^4, v) -/
def box : (Fin 3 → ℝ) → Prop := fun ρ =>
  ((%(e0)s : ℚ) : ℝ) ≤ ρ 0 ∧ ρ 0 ≤ ((%(e1)s : ℚ) : ℝ) ∧ ((%(s0)s : ℚ) : ℝ) ≤ ρ 1 ∧ ρ 1 ≤ ((%(s1)s : ℚ) : ℝ) ∧ ((%(v0)s : ℚ) : ℝ) ≤ ρ 2 ∧ ρ 2 ≤ ((%(v1)s : ℚ) : ℝ)

theorem hbox : boxMcs %(pt)s.T.K %(pt)s.T.al %(pt)s.T.pcs %(lot)s %(hit)s %(d)d = true := by decide +kernel

/-- **the box lies in the tube's parameter set** -/
theorem inQT : ∀ ρ, box ρ → ρ ∈ QT %(pt)s.T := by
  intro ρ hρ
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hρ
  show pp ρ ∈ %(pt)s.T.Mcs
  refine PTube1.boxMcs_sound %(pt)s.T %(pt)s.ok _ _ %(d)d hbox (pp ρ) (fun b hb => by unfold pp; rw [dif_neg (by omega)]) (fun b hb => ?_)
  have e : pp ρ b = ((ρ ⟨b, hb⟩ : ℝ) : ℂ) := by unfold pp; rw [dif_pos hb]
  rw [e, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · interval_cases b
    · first | exact a1 | simpa [triQ] using a1
    · first | exact a3 | simpa [triQ] using a3
    · first | exact a5 | simpa [triQ] using a5
  · interval_cases b
    · first | exact a2 | simpa [triQ] using a2
    · first | exact a4 | simpa [triQ] using a4
    · first | exact a6 | simpa [triQ] using a6

end %(m)s

#print axioms %(m)s.inQT
''' % dict(m=m, pt=pt, t=t, note=note, e0=q(lo[0]), e1=q(hi[0]), s0=q(lo[1]), s1=q(hi[1]), v0=q(lo[2]), v1=q(hi[2]), lot=lot, hit=hit, d=depth)
    os.makedirs(os.path.join(od, 'N3BW'), exist_ok=True)
    open(os.path.join(od, 'N3BW', 'W%sIQ.lean' % t), 'w').write(txt)
    print('wrote', m, note)


if __name__ == '__main__':
    main()
