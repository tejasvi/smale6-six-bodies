#!/usr/bin/env python3
"""HOLD OR NUMBER 71 AT BOTH ZEROS OF A BOX, rows straight from the registers of S, Te and w, test of the real part alone (Lean: FWSG.K71D.trix_twoD of FWSG.K71DirV1).
v1 / v2 (FWSG.K.trix_two) computed the rows back out of the outputs O0 O1 O2, about 200 times larger than S: the tube radii came in 200 times too large, and the imaginary part was counted; tight rows failed.
kill(C, c, h, EX, body, regs, outs, fit, w, ph) -> dict(r, deg, cs, sm, sp, ml, mh, mu, room) or None: Lean checks everything exactly.
kill_one(C, c, h, EX, UNK), lean_one(k, CH, UNK, name) -> the same for a box with ONE zero (FWSG.K71D.kl_PD, kl_ZD: rows as in C31K, real part alone).
lean3(k, CH, Q, UNK, J, Kd, DQ) -> lines behind okc in FWSG.C.<box> (theorem kx);  regmod(DQ, CH, Q, J, fk, regs, simp) -> the module with the register lemma of the cell (one per J)."""
import math, numpy as np
import k71box_v1 as K71, fwb1_t1box_v1 as TB, fz_float_v4 as FL
from fz_float_v1 import S64, tab, M, cut, km, add, run, dec
KITS, L_, U = (2, 3, 4, 5, 6, 7, 8, 10), .97, 448   # U: factor of the rows (FWSG.K71D.cv)
rw = lambda t: (*t, math.isqrt(t[1] ** 2 + t[2] ** 2) + 1)   # C31K.rw71
PG = {}
def form(t, X): c, p, q, b = rw(t); return add(add(km(X['S'], U * c, 0), km(X['T'], U * p, U * q)), km(X['W'], -U * b, 0))
def sh(v):   # radius of the real part / value
    z = float(v.c[0, 0].real); return float(np.abs(v.c[0, 1:].real).sum() + v.er[0] + v.ei[0] + v.E[0]) / z if z > 0 else 99.
def big(v): return float(np.abs(v.c[0, 1:].real).sum() + np.abs(v.c[0, 1:].imag).sum()) > 2. ** 28 * .99   # FZLT.Dt.lim
def pick(X, sm, sp, L, form=form):
    r, worst = [], 0.
    for k in range(3):
        w = max(sh(form(K71.tR(K71.B20, k, e), X)) for e in (0, 1))
        if w < L: r.append(('hold',)); worst = max(worst, w); continue
        b_ = None
        for sg in (1, -1):
            ok = lambda y: max(sh(form(K71.tI(y, sg, k, e), X)) for e in (0, 1)) < L
            if not ok(1): continue
            lo, hi = 1, 1 << 23
            while hi - lo > 1: m = (lo + hi) // 2; lo, hi = (m, hi) if ok(m) else (lo, m)
            t, ep = K71.best(lo, sm, sp)
            if ep <= 0: continue
            v = max(sh(form(K71.tR(ep, k, e), X)) for e in (0, 1))
            if b_ is None or v < b_[0]: b_ = (v, ('k71', ep, lo, sg, t))
        if b_ is None or b_[0] >= L: return None, 99. if b_ is None else b_[0]
        assert K71.num(*b_[1][1:], sm, sp); r.append(b_[1]); worst = max(worst, b_[0], L)
    return r, worst
def kill(C, c, h, EX, key, body, regs, outs, fit, w, ph, why=None):
    ms = TB.masses(c, h, EX)
    if ms is None: return None
    ml, mh = ms; sm, sp = K71.smp(ml, mh)
    if sm <= 0: return None
    if key not in PG: PG[key] = FL.full(body, list(regs) + list(outs[3:11]), 22)
    P, O = PG[key]; T = tab(10); t8 = tab(8); z = np.zeros(1); rad = [float(int(v)) * S64 for v in C['radN']]; par = []; cen = []
    for k in range(3): q = np.zeros((1, T.n), complex); q[0, 0] = float(int(c[k])) * S64; q[0, 1 + k] = float(int(h[k])) * S64; par.append(M(q, z, z, z))
    zero = M(np.zeros((1, T.n), complex), z, z, z)
    for l in range(20): q = np.zeros((1, T.n), complex); q[0, :t8.n] = dec(C['cen_st'][l][0][0], t8.n) + 1j * dec(C['cen_st'][l][0][1], t8.n); cen.append(M(q, z, z, z))
    def poly(s): q = np.zeros((1, T.n), complex); q[0, :t8.n] = dec(s[0], t8.n); return M(q, z, z, z)
    wm = float(np.max(w))
    for g_ in (.004, .0015, .0005, .012, -1.4, -1.2, -1.7, -2.1, -2.7):   # room for the odd part: mu^2 S = 1.04 w + g_; g_ < 0:
        mu = fit(np.sqrt(1.04 * w + g_ if g_ > 0 else np.full(len(w), -g_ * wm))); xs = [poly(ph), poly(mu)]
        for d in KITS:
            t = tab(d); wd = lambda x, l: M(x.c, x.er, x.ei, x.E + rad[l] + rad[20 + l]); env = [cut(T, x, t) for x in par] + [cut(T, zero, t)] * 22 + [wd(cut(T, x, t), l) for l, x in enumerate(cen)] + [cut(T, x, t) for x in xs]
            g = run(t, env, P, 1); o = [g[i] for i in O]; X = dict(S=o[0], T=o[1], W=o[2]); w8 = max(sh(v) for v in o[3:11])
            if w8 >= L_:
                if why is not None: why.append('%.4f d%d half planes %.2f' % (g_, d, w8))
                continue
            r, wo = pick(X, sm, sp, L_)
            if why is not None: why.append('%.4f d%d: %.3f' % (g_, d, wo))
            if r is None: continue
            vs = [form(f, X) for f in K71.forms(r)] + o[3:11]
            if any(big(v) for v in vs): why is not None and why.append('a value over the limit'); continue
            return dict(r=r, deg=d, cs=[(int(round(float(v.c[0, 0].real) * 2. ** 64)), int(round(float(v.c[0, 0].imag) * 2. ** 64))) for v in vs], sm=sm, sp=sp, ml=ml, mh=mh, mu=mu, ph=ph, room=max(wo, w8))
    return None
def lean3(k, CH, Q, UNK, J, Kd, DQ):
    li = lambda l: '[' + ', '.join('%d' % v for v in l) + ']'; e3 = 'C31K.e3P' if UNK == 'P' else '(C31K.e3Z FWSG.%s.C.σ)' % CH
    return ['def cs71 : List (ℤ × ℤ) := [%s]' % ', '.join('((%d), (%d))' % q for q in k['cs']), 'def D71 : FFarGap1.T1Disc.Dat := ⟨%s, %s, [], [], [], 0, 0, [], [], [], [], [], 0, 0, 0, 0⟩' % (li(k['ml']), li(k['mh'])),
            '/-- HOLD or number 71 on every rotation at both zeros, rows from the registers -/', 'theorem kx : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.Z2 %d (FWSG.K.ZK FWSG.%s.C T) → (%s).Rel x u → Z10 ρ u → C31K.KAX (ρ, u) :=' % (J, CH, Kd),
            '  FWSG.K.kl2 (FWSG.K71D.trix_twoD %s rfl FWSG.%s.ch FWSG.%s.krowD okc FZLT.kit%d (xs := D.@S@.xs) (%s) (bm := 3) (Sc := %d) (D := D71) (sm := %d) (sp := %d) (cs := cs71) (by decide +kernel))' % (e3, Q, DQ, k['deg'], ', '.join(K71.rtx(q) for q in k['r']), 1 << 40, k['sm'], k['sp'])]
def regmod(DQ, CH, Q, J, fk, regs, simp, opt):   # the text of the chart's own lemma krow with the three registers
    return '\n'.join(['import FWSG.%sK' % Q, 'import FWSG.K71DirV1', '', opt % 40000000 + '/-! # FWSG.%s (famsWrapB1, generated by py/fwb1_pair71_v3.py): the registers of S, Te, w in the kill program of FWSG.%s, J = %d -/' % (DQ, Q, J), '', 'namespace FWSG.%s' % DQ, '',
        'open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG UTRS0M FWSG.Z FWSG.K FWSG.K.N2 FWSG.%s FWSG.%s' % (CH, Q), '', 'def nzD : List ℕ := [%d, %d, %d]' % tuple(regs), '',
        'theorem krowD (y p : ℕ → ℂ) : ∀ i < 3, chartRow 22 FWSG.%s.nzB nzD y p i = FWSG.K71D.pkD (%s) (fun j => y 20 * y 20 * FWSG.%s.C.M p j) (qx (mOf y) (hOf %d y)) (y 19) (y 21) i := by' % (Q, fk, CH, J), '  rw [FWSG.%s.WM, hK_eq]' % Q, '  intro i hi', '  unfold chartRow',
        '  generalize hR : FWSG.%s.nzB.foldl (cstep (chartEnv 22 y p)) (ceval (chartEnv 22 y p) (varsP (22 + 3))) = R' % Q, '  ' + simp % ('FWSG.%s.nzB' % Q), '  subst hR', '  interval_cases i <;>',
        '    simp (config := { maxSteps := 400000000 }) only [nzD, rget, List.length_cons, List.length_nil,', '      Nat.reduceAdd, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ, zero_add, tsub_zero] <;>', '    rfl', '', 'end FWSG.' + DQ, '', '#print axioms FWSG.%s.krowD' % DQ, ''])

def form1(t, X): a, b, c = t; return add(km(X['A'], a + b, c), km(X['O'], 128 * a - 256 * b, -256 * c))   # C31K.fm: 384 (a S + b Re T - c Im T)
def kill_one(C, c, h, EX, UNK, why=None):
    if UNK[0] not in 'PZ': return None
    c, h = [int(v) for v in c], [int(v) for v in h]; EX = [list(map(int, r)) for r in EX]; ms = TB.masses(c, h, EX)
    if ms is None: return None
    ml, mh = ms; sm, sp = K71.smp(ml, mh)
    if sm <= 0: return None
    key = ('one', UNK, str(EX))
    if key not in PG: PG[key] = FL.full(*(K71.Z.killprog(EX, int(UNK[1])) if UNK[0] == 'Z' else K71.ZK.killprog(EX, UNK)), 11)
    P, O = PG[key]; pc = [float(v) / 2. ** 64 for v in c]; ph = [float(v) / 2. ** 64 for v in h]; p = np.array(pc) + np.array(ph) * K71.UU; mn = [np.prod([p[:, a] ** EX[a][j] for a in range(3)], axis=0) for j in range(4)]; psi = K71.P4 @ K71.e2(mn) ** -.5
    ps = (sum(K71.enc(int(round(float(v) * 2. ** 40)) << 24) << (96 * a) for v, a in zip(psi, K71.ix4)), 0); T = tab(10); t8 = tab(8); z = np.zeros(1); rad = [float(int(v)) * S64 for v in C['radN']]; par = []; cen = []
    for k in range(3): q = np.zeros((1, T.n), complex); q[0, 0] = float(c[k]) * S64; q[0, 1 + k] = float(h[k]) * S64; par.append(M(q, z, z, z))
    zero = M(np.zeros((1, T.n), complex), z, z, z)
    for l in range(10): q = np.zeros((1, T.n), complex); q[0, :t8.n] = dec(C['cen_st'][l][0][0], t8.n) + 1j * dec(C['cen_st'][l][0][1], t8.n); cen.append(M(q, z, z, z))
    q = np.zeros((1, T.n), complex); q[0, :t8.n] = dec(ps[0], t8.n); xs = [M(q, z, z, z)]
    for d in KITS:
        t = tab(d); wd = lambda x, l: M(x.c, x.er, x.ei, x.E + rad[l] + rad[10 + l]); env = [cut(T, x, t) for x in par] + [cut(T, zero, t)] * 11 + [wd(cut(T, x, t), l) for l, x in enumerate(cen)] + [cut(T, x, t) for x in xs]
        g = run(t, env, P, 1); o = [g[i] for i in O]; X = dict(O=o[0], A=add(o[1], o[2])); rr, wo = pick(X, sm, sp, L_, form1)
        if why is not None: why.append('d%d: %.3f' % (d, wo))
        if rr is None: continue
        vs = [form1(f, X) for f in K71.forms(rr)]
        if any(big(v) for v in vs): continue
        return dict(dir=1, r=rr, deg=d, cs=[(int(round(float(v.c[0, 0].real) * 2. ** 64)), int(round(float(v.c[0, 0].imag) * 2. ** 64))) for v in vs], sm=sm, sp=sp, ml=ml, mh=mh, ps=ps, room=wo)
    return None
def lean_one(k, CH, UNK, name='kl', T='T'):
    li = lambda l: '[' + ', '.join('%d' % v for v in l) + ']'; KD = '(FWSG.K.kZ FWSG.%s.C.σ)' % CH if UNK[0] == 'Z' else 'FWSG.%s.Kd' % CH
    return ['noncomputable def ps71 : List (ℕ × ℕ) := [(%d, %d)]' % k['ps'], 'def cs71 : List (ℤ × ℤ) := [%s]' % ', '.join('((%d), (%d))' % q for q in k['cs']), 'def D71 : FFarGap1.T1Disc.Dat := ⟨%s, %s, [], [], [], 0, 0, [], [], [], [], [], 0, 0, 0, 0⟩' % (li(k['ml']), li(k['mh'])),
            'theorem %s : ∀ (ρ : Fin 3 → ℝ) (u : Fin 10 → ℂ) (x : ℕ → ℂ), (ρ, x) ∈ FWSG.K.ZK FWSG.%s.C %s → (%s).Rel x u → Z10 ρ u → C31K.KAX (ρ, u) :=' % (name, CH, T, KD),
            '  FWSG.K71D.kl_%sD FWSG.%s.ch okc FZLT.kit%d (ps := ps71) (%s) (bm := 3) (Sc := %d) (D := D71) (sm := %d) (sp := %d) (cs := cs71) (by decide +kernel)' % (UNK[0], CH, k['deg'], ', '.join(K71.rtx(q) for q in k['r']), 1 << 40, k['sm'], k['sp'])]
