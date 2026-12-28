#!/usr/bin/env python3
"""input 33b): THE KILL "HOLD OR NUMBER 71 ON EVERY ROTATION" OVER A WHOLE BOX WITH ONE ZERO, unknowns P or Z<k>: exact numbers and Lean text (C31K.K71ChartZV1: kl_P, kl_Z).
kill(C, c, h, EX, UNK) -> dict(r, sm, sp, ml, mh, ps, cs, room) or None      C: cen_st, radN of the box (certificate of the maker), c, h: centre and half widths (whole numbers / 2^64)
lean(k, CH, UNK, name) -> lines of Lean behind `okc` in the namespace FWSG.C.<box>: ps71, cs71, D71 and  theorem <name> : (rho, x) in ZK C T -> K.Rel x u -> Z10 rho u -> C31K.KAX (rho, u)
quick(T, S, M, rad, iv) -> least room at the nodes (floating point, for the loop of a maker): T, S, rad as in mono_make_v4.TS, M = masses at the nodes (rows), iv = (lo, hi) of the box; above .01: try kill()
Imports of the Lean module: FWSG.FactsB, C31K.K71ChartZV1."""
import sys, os, math, itertools
import numpy as np
sys.set_int_max_str_digits(0); FW = os.environ.get('FWB', 'none'); sys.path[:0] = [p for p in (FW, FW + '/t1') if p not in sys.path]
import fwb1_chartZ_v1 as Z, fwb1_chartK_v1 as ZK, fwb1_t1box_v1 as TB
from fwb1_chartZ_v1 import T6, X, XT, MT, KR, IR, OR, full, others
B20, Q3, L_ = 1 << 20, (908093, 908094), .97; T6 = [tuple(m) for m in T6]; I0 = T6.index((0, 0, 0)); W3 = complex(-.5, math.sqrt(3) / 2)
tR = lambda a, k, e: (a, -B20, 0) if k == 0 else (a, 1 << 19, -Q3[e]) if k == 1 else (a, 1 << 19, Q3[e])              # C31K.tR
tI = lambda y, sg, k, e: (-y, 0, -sg * B20) if k == 0 else (-y, sg * Q3[e], sg << 19) if k == 1 else (-y, -sg * Q3[e], sg << 19)   # C31K.tI
def forms(r):   # C31K.F71
    o = []
    for k, q in enumerate(r): o += [tR(B20, k, 0), tR(B20, k, 1)] if q[0] == 'hold' else [tR(q[1], k, 0), tR(q[1], k, 1), tI(q[2], q[3], k, 0), tI(q[2], q[3], k, 1)]
    return o
def num(ep, y0, sg, tN, sm, sp): return sg in (1, -1) and min(y0, sm, sp) > 0 and 27 * tN ** 10 << 40 <= 262144 * (y0 * sm) ** 6 and (B20 + tN) * ep ** 3 * sp ** 3 < (sp + tN) ** 3 << 80   # C31K.numK
def e2(m): return m[0] * m[1] + m[0] * m[2] + m[0] * m[3] + m[1] * m[2] + m[1] * m[3] + m[2] * m[3]
def smp(ml, mh): return (B20 * e2(ml)) // sum(mh) ** 2, -(-(B20 * e2(mh)) // sum(ml) ** 2)   # C31K.smOK
def best(y0, sm, sp):   # the best tau and epsilon for y0
    t = int((262144. * float(y0 * sm) ** 6 / (27. * 2. ** 40)) ** .1) + 2
    while t > 0 and 27 * t ** 10 << 40 > 262144 * (y0 * sm) ** 6: t -= 1
    ep = int((2. ** 80 * float(sp + t) ** 3 / (float(B20 + t) * float(sp) ** 3)) ** (1 / 3)) + 2
    while ep > 0 and not (B20 + t) * ep ** 3 * sp ** 3 < (sp + t) ** 3 << 80: ep -= 1
    return t, ep
def flt(m):   # exact mixed model -> coefficients (complex, constant first) and error, in units of 1
    re, im = m.cs[0]; a, b = MT.digits(KR, re), MT.digits(KR, im); ks = [(0, 0, 0)] + [t for t in a if t != (0, 0, 0)]; return np.array([complex(a[t], b[t]) for t in ks]) / 2. ** 64, float(re.e + im.e + m.er) / 2. ** 64
def picker(o0, A, sm, sp):
    (co, eo), (ca, ea) = flt(o0), flt(A)
    def share(t):   # radius / value of the form (a, b, c)
        a, b, c = t; q1, q2 = complex(a + b, c), complex(128 * a - 256 * b, -256 * c); v = q1 * ca + q2 * co; z = v[0].real; m = float(np.abs(v[1:].real).sum() + np.abs(v[1:].imag).sum()) + (abs(a + b) + abs(c)) * ea + (abs(128 * a - 256 * b) + 256 * abs(c)) * eo; return m / z if z > 0 else 99.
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
            t, ep = best(lo, sm, sp)
            if ep <= 0: continue
            v = max(share(tR(ep, k, e)) for e in (0, 1))
            if b_ is None or v < b_[0]: b_ = (v, ('k71', ep, lo, sg, t))
        if b_ is None or b_[0] >= L_: return None, 99. if b_ is None else b_[0]
        assert num(*b_[1][1:], sm, sp); r.append(b_[1]); worst = max(worst, b_[0], L_)
    return r, worst
enc = lambda v: 2 * abs(v) + (v < 0); T4 = [tuple(m) for m in MT.monos(4)]; ix4 = [T6.index(m) for m in T4]; nd = np.cos(np.pi * (np.arange(6) + .5) / 6); UU = np.array(list(itertools.product(nd, nd, nd))); E4 = np.array(T4); P4 = np.linalg.pinv(UU[:, 0:1] ** E4[:, 0] * UU[:, 1:2] ** E4[:, 1] * UU[:, 2:3] ** E4[:, 2]); PG = {}
def kill(C, c, h, EX, UNK, why=None):
    if UNK[0] not in 'PZ': return None
    c, h = [int(v) for v in c], [int(v) for v in h]; EX = [list(map(int, r)) for r in EX]; key = (UNK, str(EX))
    if key not in PG: PG[key] = full(*(Z.killprog(EX, int(UNK[1])) if UNK[0] == 'Z' else ZK.killprog(EX, UNK)))
    P_, O_ = PG[key]; M = TB.masses(c, h, EX)
    if M is None: return None
    ml, mh = M; sm, sp = smp(ml, mh)
    if sm <= 0: return None
    pc = [float(v) / 2. ** 64 for v in c]; ph = [float(v) / 2. ** 64 for v in h]; p = np.array(pc) + np.array(ph) * UU; ms = [np.prod([p[:, a] ** EX[a][j] for a in range(3)], axis=0) for j in range(4)]; S = e2(ms); psi = P4 @ S ** -.5
    ps = (sum(enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(psi, ix4)), 0); rad = [int(v) for v in C['radN']]; e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    inv = [XT.gparX(KR, [((0, 0, 0), c[a]), (e[a], h[a])]) for a in range(3)] + [XT.gdataX(KR, 96, T6, [])] * 11 + [XT.gwiden(XT.gdataX(KR, 96, T6, [(int(a), int(b)) for a, b in C['cen_st'][l]]), rad[l] + rad[10 + l]) for l in range(10)] + [XT.gdataX(KR, 96, T6, [ps])]
    regs = X.tvalues(OR, inv, P_); o0, o1, o2 = [X.tget(OR, regs, q) for q in O_]; A = OR.add(o1, o2); r, w = picker(o0, A, sm, sp)
    if why is not None: why.append(w)
    if r is None: return None
    cs = []
    for a, b, d in forms(r):
        v = OR.add(OR.kmul(A, a + b, d), OR.kmul(o0, 128 * a - 256 * b, -256 * d)); x, y = int(MT.c0(KR, v.cs[0][0])), int(MT.c0(KR, v.cs[0][1])); cs.append((x, y, 64, int(XT.gmagN(IR, XT.gsub(IR, v, XT.gcstD(IR, x, y, 64))))))
    room = max(q[3] / q[0] if q[0] > 0 else 99. for q in cs)
    if why is not None: why.append(room)
    return dict(r=r, sm=sm, sp=sp, ml=ml, mh=mh, ps=ps, cs=cs, room=room) if room < 1 else None
rtx = lambda q: '.hold' if q[0] == 'hold' else '.k71 %d %d (%d) %d' % q[1:]
def lean(k, CH, UNK, name='kl', T='T'):
    li = lambda l: '[' + ', '.join('%d' % v for v in l) + ']'; KD = '(FWSG.K.kZ FWSG.%s.C.σ)' % CH if UNK[0] == 'Z' else 'FWSG.%s.Kd' % CH
    return ['noncomputable def ps71 : List (ℕ × ℕ) := [(%d, %d)]' % k['ps'], 'def cs71 : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % ', '.join('((%d), (%d), %d, %d)' % q for q in k['cs']), 'def D71 : FFarGap1.T1Disc.Dat := ⟨%s, %s, [], [], [], 0, 0, [], [], [], [], [], 0, 0, 0, 0⟩' % (li(k['ml']), li(k['mh'])),
            'theorem %s : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK FWSG.%s.C %s → (%s).Rel x u → Z10 ρ u → C31K.KAX (ρ, u) :=' % (name, CH, T, KD),
            '  C31K.kl_%s FWSG.%s.ch okc (ps := ps71) (%s) (bm := 3) (Sc := %d) (D := D71) (sm := %d) (sp := %d) (cs := cs71)%s' % (UNK[0], CH, ', '.join(rtx(q) for q in k['r']), 1 << 40, k['sm'], k['sp'], ' (by decide +kernel)' * 14)]
def quick(T, S, M, rad, iv=None):
    """least room over the nodes: min over the rotations of max(HOLD, number 71); rad = effect of the tube radii on T; M = masses at the nodes (nodes x 4)"""
    E = T / S; d = rad / float(S.min()); s = S / M.sum(1) ** 2; sm, sp = float(s.min()) * .98, float(s.max()) * 1.02; g = 9.
    for k in range(3):
        e = W3 ** k * E; a = 1. - float(e.real.max()) - d; b = -9.
        for sg in (1., -1.):
            y = float((sg * e.imag).min()) - d
            if y > 0: t = (262144. * (y * sm) ** 6 / 27.) ** .1; b = max(b, ((sp + t) ** 3 / ((1. + t) * sp ** 3)) ** (1 / 3) - float(e.real.max()) - d)
        g = min(g, max(a, b))
    return g
# ---------------------------------------------------------------- two zeros on one box (T = Te +- sqrt(D) To): numbers for both zeros at once, floating point with room; exact check:
def rows(r):   # C31K.R71: (c, p, q, b) stands for c S + (p + q i) T, p^2 + q^2 <= b^2
    return [(a, b, d, math.isqrt(b * b + d * d) + 1) for a, b, d in forms(r)]
def two(b, UNK, EX, ROOM=.012):
    """b: piece with two zeros (ci, hi_, J, C with cen_st, radN) -> dict(r, sm, sp, ml, mh, rows, room) or None"""
    if UNK[0] not in 'PZ': return None
    import fwb1_killtest_v1 as KT
    M, e, o, D, rad = KT.values(b, UNK, EX); mm = np.array([M[i] * M[j] for i, j in KT.PQ]); S = mm.sum(0); Te, To = (mm * e).sum(0) / S, (mm * o).sum(0) / S; w = np.sqrt(np.abs(D)) * np.abs(To) + 20 * rad + ROOM
    m = TB.masses([int(v) for v in b['ci']], [int(v) for v in b['hi_']], [list(map(int, q)) for q in EX])
    if m is None: return None
    ml, mh = m; sm, sp = smp(ml, mh)
    if sm <= 0: return None
    r, room = [], 9.
    for k in range(3):
        z = W3 ** k * Te; top = float((z.real + w).max())
        if top < 1.: r.append(('hold',)); room = min(room, 1. - top); continue
        bs = None
        for sg in (1, -1):
            y = int(float((sg * z.imag - w).min()) * B20) - 1
            if y <= 0: continue
            t, ep = best(y, sm, sp); v = ep / B20 - top
            if v > 0 and (bs is None or v > bs[0]): bs = (v, ('k71', ep, y, sg, t))
        if bs is None: return None
        assert num(*bs[1][1:], sm, sp); r.append(bs[1]); room = min(room, bs[0])
    return dict(r=r, sm=sm, sp=sp, ml=ml, mh=mh, rows=rows(r), room=room)
