#!/usr/bin/env python3
"""HOLD OR NUMBER 71 ON EVERY ROTATION OVER A BOX WITH TWO ZEROS, unknowns P or Z<k> (Lean: FWSG.Pair71.trix_two;
kill2(inv, body, outs, full, stream, w, c, h, EX, SS) -> dict(r, sm, sp, ml, mh, mu, cs, room) or None: body, outs = the kill program of the pair chart (fwb1_pair_v3.killprog), inv(ph, mu) = the values it starts from, w = size of the odd part at the nodes (S = 1).
lean2(k, CH, Q, UNK, J, Kd, s) -> Lean lines behind okc in the namespace FWSG.C.<box>: cs71, D71, theorem kx (kill C31K.KAX)."""
import math, numpy as np
import k71box_v1 as K71, fwb1_t1box_v1 as TB
from fwb1_chartZ_v1 import X, XT, MT, KR, IR, OR
rw = lambda t: (*t, math.isqrt(t[1] ** 2 + t[2] ** 2) + 1)   # C31K.rw71
co = lambda t: (448 * (129 * t[0] - 128 * t[3]), (2 * t[2], -2 * (193 * t[0] - 192 * t[3] + t[1])), 224 * (t[3] - t[0]))   # FWSG.K.fm5
def picker2(o0, Bm, A, sm, sp):   # as K71.picker, the rows with their room b mu^2 S
    (c0, e0), (cb, eb), (ca, ea) = K71.flt(o0), K71.flt(Bm), K71.flt(A); L_, B20, tR, tI = K71.L_, K71.B20, K71.tR, K71.tI
    def share(t): al, (x, y), g = co(rw(t)); v = al * c0 + complex(x, y) * cb + g * ca; z = v[0].real; m = float(np.abs(v[1:].real).sum() + np.abs(v[1:].imag).sum()) + abs(al) * e0 + (abs(x) + abs(y)) * eb + abs(g) * ea; return m / z if z > 0 else 99.
    r, worst = [], 0.
    for k in range(3):
        w = max(share(tR(B20, k, e)) for e in (0, 1))
        if w < L_: r.append(('hold',)); worst = max(worst, w); continue
        b_ = None
        for sg in (1, -1):
            ok = lambda y: max(share(tI(y, sg, k, e)) for e in (0, 1)) < L_
            if not ok(1): continue
            lo, hi = 1, 1 << 23
            while hi - lo > 1: m = (lo + hi) // 2; lo, hi = (m, hi) if ok(m) else (lo, m)
            t, ep = K71.best(lo, sm, sp)
            if ep <= 0: continue
            v = max(share(tR(ep, k, e)) for e in (0, 1))
            if b_ is None or v < b_[0]: b_ = (v, ('k71', ep, lo, sg, t))
        if b_ is None or b_[0] >= L_: return None, 99. if b_ is None else b_[0]
        assert K71.num(*b_[1][1:], sm, sp); r.append(b_[1]); worst = max(worst, b_[0], L_)
    return r, worst
def kill2(inv, body, outs, full, fit, w, c, h, EX, why=None):
    M = TB.masses(c, h, EX)
    if M is None: return None
    ml, mh = M; sm, sp = K71.smp(ml, mh); best = None
    if sm <= 0: return None
    n = 25 + len(body); P0 = full(body, outs)
    for f, g_ in ((1.05, .01), (1.05, .003), (1.1, .03), (1.03, .001), (1.02, .0003)):   # room for the odd part: mu^2 S = f w + g_
        mu = fit(np.sqrt(f * w + g_)); st = inv(mu); regs = X.tvalues(OR, st, P0[0]); mo = [X.tget(OR, regs, q) for q in P0[1]]; bad = False
        for m in mo[3:]:
            a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); e = int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64)))); bad |= not (a > 0 and e < .98 * a)
        if bad:
            if why is not None: why.append('odd part %.2f %.4f' % (f, g_))
            continue
        A, Bm = OR.add(mo[1], mo[2]), OR.sub(mo[1], mo[2]); r, wo = picker2(mo[0], Bm, A, sm, sp)
        if why is not None: why.append('%.2f %.4f: %.3f' % (f, g_, wo))
        if r is None: continue
        b5 = list(body) + [('add', outs[1], outs[2]), ('sub', outs[1], outs[2])]; o5 = []; k = n + 2
        for t in map(rw, K71.forms(r)):
            al, (x, y), g = co(t); b5 += [('kmul', outs[0], al, 0), ('kmul', n + 1, x, y), ('add', k, k + 1), ('kmul', n, g, 0), ('add', k + 2, k + 3)]; o5.append(k + 4); k += 5
        P5 = full(b5, o5 + list(outs[3:11])); regs = X.tvalues(OR, st, P5[0]); cs = []
        for q in P5[1]: m = X.tget(OR, regs, q); a, b = int(MT.c0(KR, m.cs[0][0])), int(MT.c0(KR, m.cs[0][1])); cs.append((a, b, 64, int(XT.gmagN(IR, XT.gsub(IR, m, XT.gcstD(IR, a, b, 64))))))
        room = max(q[3] / q[0] if q[0] > 0 else 99. for q in cs)
        if room < 1 and (best is None or room < best['room']): best = dict(r=r, sm=sm, sp=sp, ml=ml, mh=mh, mu=mu, cs=cs, room=room)
        if best: break
    return best
def lean2(k, CH, Q, UNK, J, Kd):
    li = lambda l: '[' + ', '.join('%d' % v for v in l) + ']'; e3 = 'C31K.e3P' if UNK == 'P' else '(C31K.e3Z FWSG.%s.C.σ)' % CH
    return ['noncomputable def cs71 : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % ', '.join('((%d), (%d), %d, %d)' % q for q in k['cs']), 'def D71 : FFarGap1.T1Disc.Dat := ⟨%s, %s, [], [], [], 0, 0, [], [], [], [], [], 0, 0, 0, 0⟩' % (li(k['ml']), li(k['mh'])),
            '/-- HOLD or number 71 on every rotation at both zeros -/', 'theorem kx : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.Z2 %d (FWSG.K.ZK FWSG.%s.C T) → (%s).Rel x u → Z10 ρ u → C31K.KAX (ρ, u) :=' % (J, CH, Kd),
            '  FWSG.K.kl2 (FWSG.K.trix_two %s rfl FWSG.%s.ch okc (xs := D.@S@.xs) (%s) (bm := 3) (Sc := %d) (D := D71) (sm := %d) (sp := %d) (cs := cs71)%s)' % (e3, Q, ', '.join(K71.rtx(q) for q in k['r']), 1 << 40, k['sm'], k['sp'], ' (by decide +kernel)' * 15)]
