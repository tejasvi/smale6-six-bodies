#!/usr/bin/env python3
"""Lean text of a one-zero box WITHOUT a kill from its certificate (FWSG.K.box_factsK / box_factsZ, module FWSG.FactsB), and small boxes round a given zero at a parameter point (helpers for joins, FWSG.PairC.pair_of_two).
lines(s, C, c, h, CH, UNK) -> (light certificate, facts): names FWSG.D.<s>, FWSG.C.<s> (T, c, h, okc, loc, cell).
Helper(rows_text, folder).box(P, x) -> dict(C, c, h, worst) or None: certificate of the finished kernel (pk2fast_v4) over the box of half width 2^-30 round the point P (whole numbers / 2^64)."""
import os, sys
from fractions import Fraction
AM = 'none/'
lst = lambda L: '[' + ', '.join(L) + ']'; pr = lambda t: '(%d, %d)' % (int(t[0]), int(t[1]))
def lines(s, C, c, h, CH, UNK):
    es = ('(1, 0, 0)', '(0, 1, 0)', '(0, 0, 1)'); KD = '(FWSG.K.kZ FWSG.%s.C.σ)' % CH if UNK[0] == 'Z' else 'FWSG.%s.Kd' % CH; fa = 'box_factsZ' if UNK[0] == 'Z' else 'box_factsK'
    L = ['namespace FWSG.D.' + s, 'noncomputable def radN : List Nat := %s' % lst(str(int(v)) for v in C['radN']), 'noncomputable def rinN : List Nat := %s' % lst(str(int(v)) for v in C['rinN']), 'noncomputable def pcs : List (List ((Nat × Nat × Nat) × Int)) := %s' % lst('[((0, 0, 0), (%d)), (%s, (%d))]' % (c[a], es[a], h[a]) for a in range(3)),
         'noncomputable def parSt : List (List (Nat × Nat)) := %s' % lst(['[]'] * 10), 'noncomputable def lamSt : List (List (Nat × Nat)) := []', 'noncomputable def cenSt : List (List (Nat × Nat)) := %s' % lst(lst(pr(t) for t in q_) for q_ in C['cen_st']), 'noncomputable def ySt : List (List (List (Nat × Nat))) := %s' % lst(lst(lst(pr(t) for t in q_) for q_ in w) for w in C['Y_st']),
         'theorem ok : certOKF K10 K6 10 6 96 FWSG.Ch.ts FWSG.Ch.tsY pcs parSt lamSt cenSt ySt radN rinN 10 FWSG.%s.body FWSG.%s.outB FWSG.%sJ.prog2 FWSG.%sJ.out2 = true := by decide +kernel' % (CH, CH, CH, CH), 'end FWSG.D.' + s, '']
    H = ['namespace FWSG.C.' + s, 'noncomputable def T : PTube1 := FWSG.Z.TOfZ FWSG.%s.body FWSG.%s.outB D.%s.pcs D.%s.parSt D.%s.lamSt D.%s.cenSt D.%s.radN' % (CH, CH, s, s, s, s, s), 'def c : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(c), 'def h : ℤ × ℤ × ℤ := (%d, %d, %d)' % tuple(h),
         'theorem all : OKC T c h ∧ LocP T D.%s.rinN ∧ FWSG.K.BoxK %s FWSG.%s.C T :=' % (s, KD, CH), '  FWSG.K.%s FWSG.%s.ch D.%s.ok%s' % (fa, CH, s, ' (by decide +kernel)' * 7), 'theorem okc : OKC T c h := all.1', 'theorem loc : LocP T D.%s.rinN := all.2.1' % s, 'theorem cell : FWSG.K.BoxK %s FWSG.%s.C T := all.2.2' % (KD, CH), 'end FWSG.C.' + s, '']
    return '\n'.join(L), '\n'.join(H)
class Helper:
    def __init__(s, rows_text, folder):
        import numpy as np
        p = os.path.dirname(os.path.abspath(__file__)) + '/pk2fast'   
        if p not in sys.path: sys.path.insert(0, p)
        import pk2fast_v4 as Fk
        os.makedirs(folder, exist_ok=True); f = folder + '/rows_base_%d.py' % os.getpid(); open(f, 'w').write(rows_text); s.np, s.K = np, Fk.Kernel(f, 8, 3, 10, 6)
    def box(s, P, x, e=30):
        np = s.np; c = np.array([float(Fraction(int(v), 1 << 64)) for v in P]); h = np.array([2. ** -e] * 3); x0, r = s.K.zero(c, np.array(x, complex), 40)
        if not (r < 1e-9 and np.all(np.isfinite(x0)) and np.max(np.abs(x0 - np.array(x)) / np.maximum(np.abs(x0), 1e-2)) < 1e-4): return None
        g = s.K.cell(c, h, x0, facs=(3., 1.7), certout=True)
        if g['rc'] != 0 or not g.get('cert'): return None
        ci = [int(Fraction(float(v)) * (1 << 64)) for v in c]; hi = [int(Fraction(float(v)) * (1 << 64)) for v in h]; C = g['cert']
        return dict(C={q: C[q] for q in ('radN', 'rinN', 'cen_st', 'Y_st')}, c=ci, h=hi, worst=float(g['worst'])) if all(abs(p - a) <= b for p, a, b in zip(P, ci, hi)) else None
