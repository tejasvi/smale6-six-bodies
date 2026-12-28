#!/usr/bin/env python3
"""maker11 h84/lc/emit_lc_v40.py (2026-12-25: = v36 with FOUR CURES: (1) klogh_v1.py of maker03: the centre of a factor rounded to 24 bits as Lean R0SC.Box.khint does it, so that phases near 1e-6 no longer pass here and fail in the kernel; (2) the leaf mu = 16 (kinds A, B beside s = 1, class FKD of thin_v24.py) counts the errors of a repeated factor as Lean does, too: FKD had taken over the old FK.prod before prod2_ was put in its place; (3) the leaf mu = 9 is taken only with k5 >= 1: Lean R0SC CD.sizeLe is false for the bound 1 / 0, so every tree with a leaf mu = 9 and k5 = 0 was refused; (4) the numbers k3, k5 of the rules rp = 1, rm = 1 (label 1 by a size and by powers of 1 - s^4) had been cut off at e^60; beside s = 1 Lean (CSL1.numB) wants more, so such leaves were FALSE: the limit is e^600 now; the same Lean library; v36 = maker05's emit_lc_c35.py with thin_v24.py: new way to grow the trees, STRAT=o; the same Lean library E1FLC.LeafT11; v35 = v34 with thin_v23.py: the reserve of the sizes grows with the radii; the same Lean library E1FLC.LeafT11; v34 = v33 with the leaf mu = 19, thin_v22.py; module E1FLC.LeafT11, trees E1FLC.treeLQ; = v32 with thin_v21.py: two faults of the twin cured; = v31 with the leaf mu = 18, thin_v20.py; module E1FLC.LeafT10, trees E1FLC.treeLP; = v30 with thin_v19.py; = v25 with the leaf mu = 17 for every kind, thin_v18.py; module E1FLC.LeafT9, trees E1FLC.treeLR; = v23 with the leaves mu = 15, 16 for the kinds A, B, thin_v13.py; module E1FLC.LeafT8, trees E1FLC.treeLS; = v22 with more reserve for the angle in rule3; = v21 with thin_v12.py: leaf mu = 15; module E1FLC.LeafT7, trees E1FLC.treeLY; = v20 with thin_v11.py and STRAT=ec as defaults: look-ahead with all rules for the kinds A, B too; SECOND NEW LEAF mu = 14, Lean E1FLC.LeafT6, KillT7: label 1 by masses and energy with a threshold t0 (E1FLC.MassC2), trees E1FLC.treeLV, thin_v10.py; = v19: NEW LEAF mu = 13, Lean E1FLC.LeafT5, KillT6: label 1 by the sharp sizes of the mass ratios (E1FLC.MassC1), windows or sizes at the labels w, every kind; trees E1FLC.treeLW for all kinds; thin_v9.py; = v17 v16 with a wider reserve in the mass-ratio leaf mu = 10: the angle of y stays RATM = 1.3 of its width away from the real line (the kernel refused 5 of 45 such pieces with 1.06: notRealQ), sizes at least 5 percent; = v15 with v15 with thin_v8.py: look-ahead for the kinds C, D2, D1 too; = v14 with generous bounds in the mass-ratio leaf mu = 10; = v13 with thin_v7.py: steps of empty leaves written down; = v12 with windows at the labels w in the thin leaf, thin_v7.py, trees E1FLC.treeLU, module E1FLC.LeafT4; = v8 with movable paths: env H84 = folder that holds lc/ and fc/; = v7 with maker12's thin leaf for the kinds A and B: env THIN=1; then the trees are E1FLC.treeLT, module E1FLC.LeafT3, and a leaf mu = 11 is FE1THIN.run4 with the way k1 and theta or delta = k2 / k3; thin_v2.py) OUTDIR PKG CELLFILE PER CERT.lean.. (2026-12-24; input 3, light cells): KILLS OF CERTIFICATES OF THE LIGHT CHART gcp (maker01's root modules GCPL.*): trees of halvings of the certificate's box with the leaf E1FLC.treeLC (maker07's rules and windows in T, maker03's model of q, my sector rule).
CERT.lean: text of a root module (c<n>_pc, _h, _x0, _y0, _rR, _rI, _B, _nw, kind from progK).  The polynomials are those of Lean: exact twin CC.newton; digits rounded, the rounding added to the radius (maker09's G1.entry).
CELLFILE: one line, name and ten integers (ranges of rho2, rho3, s, re a2, im a2, units 2^-64: E1FLC.CB); new against v5: maker12's rule by the known mass ratios at label 1 (mu = 10; Lean E1FLC.LeafV5): y = E^3 / (m5^2 m1^3), sizes of y and of m1 / m5, a phase that is not real for both signs of alpha; new against v4: Newton steps with the seven rows of the light chart on the sub-box (Lean E1FLC.NewV1, a leaf with 1 or 2 steps); new against v3: the range of s on the sub-box from its model (Lean E1FLC.loS, upS, LeafV3); new against v2: maker07's leaf near q = 0 (emit_tree_w2, win_v4; Lean CSL1.boxTX in E1FLC.LeafV2); new against v1: a sub-box without a place of the cell is closed by mu = 8 (E1FLC.emV).  Per certificate: data `pd` (KGS.PD), kill data `d` (E1FLC.dA .. with the root polynomial), trees tp, tm in pieces, kchk / kjoin lines  h : headLC,  p : treeLC .. false tp,  m : treeLC .. true tm.
Float twin = maker07's emit_tree_w2.py (functions up to the records are taken over by exec) with the models computed as E1FLC.vLC does.  Env as there (RAT DMX MAXL MAXP PC QLIM RW WINV RSZ ONLY)."""
import builtins as _b, os as _o, sys as _s      # maker05, 2026-12-24: emit_lc_c35.py = maker11's emit_lc_v35.py, movable (every open() of the old place goes to this folder), and FK.prod / FG.prod with the errors as Lean adds them (prod2_ below)
_R, _O, _op = _o.path.dirname(_o.path.dirname(_o.path.abspath(__file__))), "old/maker11/h84", _b.open
_b.open = lambda f, *a, **k: _op(f.replace(_O, _R) if isinstance(f, str) else f, *a, **k)
_s.path += [d for d, _, f in _o.walk(_R + "/fc") if any(x.endswith(".py") for x in f)]
import sys, os, re, json, math, time, ast, collections
A = sys.argv[1:]; LOUT, LPK, LPER = A[0], A[1], float(A[3]); CELL = open(A[2]).read().split('\n')[0].split('\t'); CNM, CBX = CELL[0], [int(x) for x in CELL[1:11]]; assert len(CBX) == 10; SLO, SHI = CBX[4], CBX[5]; FILES = A[4:]; RSC = float(os.environ.get('RSC', '1')); ONLYL = os.environ.get('LIFTS'); LC = os.environ.get('H84', 'old/maker11/h84') + '/lc/'
src = open(LC + 'emit_tree_w2.py').read(); src = src[:src.index('rec = []; seen = {}')]
def rep(t, a, b, n=1): assert t.count(a) == n, (t.count(a), n, a[:80]); return t.replace(a, b)
src = rep(src, "R0 = 'old/maker03/hk/kit'; sys.path[:0] = [R0 + '/heavy', R0 + '/fc/py', R0 + '/fc/ext/kgl']", "R0 = os.environ.get('H84', 'old/maker11/h84'); sys.path[:0] = [R0 + '/fc/py', R0 + '/fc/ext/kgl', R0 + '/fc/ext/kgl/fz', R0 + '/lc']")
src = rep(src, "PYD = 'old/maker03/hk/kit/q1/'", "PYD = R0 + '/lc/'"); src = rep(src, "old/maker07/l1/py/win_v%s.py", LC + "win_v%s.py")
src = rep(src, ", 60.)", ", 600.)", 4); src = rep(src, "exec(_kr.replace('if not q < .999'", "assert _kr.count('/ 2, 60.)') == 2; exec(_kr.replace('/ 2, 60.)', '/ 2, 600.)').replace('if not q < .999'")      # cure (4)
sys.argv = ['x', '/dev/null', '/dev/null', '/dev/null', '1']; exec(src); KLQ_ = float(os.environ.get('QLIM', '.72')); exec(open(LC + 'klogh_v1.py').read())
import mixtm4_twin_v1 as T4, mixcore_twin_v4 as CC, twin_fast_v2 as TF, gcp_rows_v2 as GP, gen_cert_v1 as G1
TF.install(T4); KITS = {}; NMK = {'A': ('A', 1), 'B': ('B', 1), 'Cp': ('C', 1), 'Cm': ('C', -1), 'D2p': ('D2', 1), 'D2m': ('D2', -1), 'D1p': ('D1', 1), 'D1m': ('D1', -1)}; LK = {'A': '.A', 'B': '.B', 'Cp': '(.C true)', 'Cm': '(.C false)', 'D2p': '(.D2 true)', 'D2m': '(.D2 false)', 'D1p': '(.D1 true)', 'D1m': '(.D1 false)'}
def kits(n):
    if len(KITS) < n:
        for g in range(n): KITS[g] = T4.mk_kit(g, 64, 192)
    return [KITS[g] for g in range(n)]
def certs(f):
    """the certificates of a root module"""
    t = open(f).read(); mod = re.search(r'^namespace (\S+)$', t, re.M).group(1); o = []
    lit = lambda s: ast.literal_eval(s)
    for m in re.finditer(r'^(?:noncomputable )?def (c\d+)_nw : List CT × List \(List CT\) := newton Ks 3 7 (\d+) (\d+) \S+ \S+ \S+ \S+ GCPC\.prog(\w+) GCPC\.out(\w+)$', t, re.M):
        c = m.group(1); g = {k: lit(re.search(r'^(?:noncomputable )?def %s_%s : [^:]*:= (.*)$' % (c, k), t, re.M).group(1)) for k in ('pc', 'h', 'x0', 'y0', 'rR', 'rI')}; ck = re.search(r'^theorem %s_ok : \(checkE K(\d+) K(\d+) K(\d+) K(\d+) ' % c, t, re.M); r = re.search(r'solution (\d+), kind (\w+), sign ([+-]1), box [^\n]*\n(?:noncomputable )?def %s_pc' % c, t)
        o.append(dict(mod=mod, c=c, kd=m.group(4), cd=int(m.group(2)), yd=int(m.group(3)), gR=int(ck.group(1)), gM=int(ck.group(2)), root=int(r.group(1)), **g))
    return o
def polysL(q):
    n = max(q['cd'], q['yd'], q['gR'], q['gM']) + 1; Ks = kits(n); PG, OU = GP.rows(*NMK[q['kd']]); X, Y = CC.newton(Ks, 3, 7, q['cd'], q['yd'], [int(v) for v in q['pc']], [int(v) for v in q['h']], [tuple(x) for x in q['x0']], [[tuple(y) for y in r] for r in q['y0']], [tuple(t) for t in PG], list(OU)); K = Ks[q['cd']]
    assert all(x[0].e == 0 and x[1].e == 0 for x in X); return [(T4.digits(K, x[0]), T4.digits(K, x[1])) for x in X]
def reK(x): return KM(x.c.real.astype(complex), x.er, 0.)
def cenK(x): return KM(x.c)
def rcubK(U, T): c = cenK(U); return c + (T - c * c * c) * (c * c + c * U + U * U).inv()
S0_, S1_ = SLO / S64, SHI / S64
class LeafM(Leaf):
    """as Leaf, with rho2, rho3, s given as models (E1FLC.vLC)"""
    def __init__(s, kind, sg, r2, r3, sm):
        s.kind, s.sg = kind, sg; s.P = PR[KIND[kind, sg]]; s.r2, s.r3, s.s = r2, r3, sm; s2 = sm * sm; is2 = s2.inv(); s.A2 = []
        for z in (W3, W3.conjugate()): x = (kone(1.) + s2) * (kone(1.) + kscale(s2, z)) * is2; q, _ = root(TM(x.c), 2, np.sqrt(x.c[0])); s.A2.append(kroot(x, q.c))
        c0 = float(sm.c[0].real); w = float(np.abs(sm.c.real[1:]).sum()) + sm.er + 1e-12; s.s0, s.s1 = (S0_, S1_) if os.environ.get('SCELL') else (max(S0_, c0 - w), min(S1_, c0 + w)); s.sl64 = max(SLO, int((c0 - w) * S64) - 2)
ROWP = {k: GP.rows(*v) for k, v in NMK.items()}
def kslopes(env, prog, k=3, nu=7):
    """values and slopes of a program, as MixTMC6.tslopes"""
    st = []; no = [None] * nu; z0 = kone(0.)
    ad = lambda s, a, b: (a if b is None else (b if s > 0 else -b) if a is None else (a + b if s > 0 else a - b))
    ml = lambda x, y, a, b: None if a is None and b is None else (a * y if b is None else x * b if a is None else a * y + x * b)
    for t in prog:
        c = t[0]
        if c == 'v': i = t[1]; r = (env[i], [kone(1.) if j == i - k else None for j in range(nu)] if i >= k else no)
        elif c == 'c': r = (kone(complex(t[1], t[2])), no)
        elif c in 'as': x, y = st[t[1]], st[t[2]]; s_ = 1 if c == 'a' else -1; r = (x[0] + y[0] if s_ > 0 else x[0] - y[0], [ad(s_, a, b) for a, b in zip(x[1], y[1])])
        elif c == 'm': x, y = st[t[1]], st[t[2]]; r = (x[0] * y[0], [ml(x[0], y[0], a, b) for a, b in zip(x[1], y[1])])
        elif c == 'k': x = st[t[1]]; w = complex(t[2], t[3]); r = (kscale(x[0], w), [None if a is None else kscale(a, w) for a in x[1]])
        elif c == 'p':
            x = st[t[1]]; m = t[2]; P = x[0]
            for _ in range(m - 2): P = P * x[0]
            mP = kscale(P, complex(m)); r = (P * x[0], [None if a is None else mP * a for a in x[1]])
        st.append(r)
    return st
def kvalues(env, prog):
    R = []
    for t in prog:
        c = t[0]
        if c == 'v': x = env[t[1]]
        elif c == 'c': x = kone(complex(t[1], t[2]))
        elif c == 'a': x = R[t[1]] + R[t[2]]
        elif c == 's': x = R[t[1]] - R[t[2]]
        elif c == 'm': x = R[t[1]] * R[t[2]]
        elif c == 'k': x = kscale(R[t[1]], complex(t[2], t[3]))
        elif c == 'p':
            y = R[t[1]]; x = y
            for _ in range(t[2] - 1): x = x * y
        R.append(x)
    return R
def newton1(kd, Z, box):
    """one Newton step: the linearised rows solved in the model arithmetic (elimination in the order r, a, u3, u4, u5, then two equations for u1, u2)"""
    pc, h = box; pa = [klin(pc[0], h[0], 0), klin(pc[1], h[1], 1), klin(pc[2], h[2], 2)]; P, O = ROWP[kd]; Cn = [cenK(z) for z in Z]
    F = kvalues(pa + Cn, P); F = [F[o] for o in O]; S = kslopes(pa + list(Z), P); S = [S[o][1] for o in O]; mul = lambda a, b: None if a is None or b is None else a * b; add = lambda a, b: b if a is None else a if b is None else a + b; neg = lambda a: None if a is None else -a
    dr = -(F[1] * S[1][1].inv()); da = -((F[0] + S[0][1] * dr) * S[0][0].inv()); G = [add(add(F[i], mul(S[i][0], da)), mul(S[i][1], dr)) for i in range(7)]
    lin_ = {}
    for i, j in ((3, 4), (4, 5), (5, 6)): iv = -(S[i][j].inv()); lin_[j] = (G[i] * iv, mul(S[i][2], iv), mul(S[i][3], iv))
    c0 = G[6]; p, q = S[6][2], S[6][3]
    for j in (4, 5, 6): c0 = add(c0, mul(S[6][j], lin_[j][0])); p = add(p, mul(S[6][j], lin_[j][1])); q = add(q, mul(S[6][j], lin_[j][2]))
    a, b, g = S[2][2], S[2][3], G[2]; dt = (a * q - b * p).inv(); d1 = (b * c0 - q * g) * dt; d2 = (p * g - a * c0) * dt
    D = [da, dr, d1, d2] + [add(add(lin_[j][0], mul(lin_[j][1], d1)), mul(lin_[j][2], d2)) for j in (4, 5, 6)]
    return [Cn[i] + D[i] for i in range(7)]
def lmodels(kd, C, r, box, nst=0):
    """the ten models and the model of q on a sub-box, step by step as E1FLC.vLC"""
    Z = kms(C, r)
    for _ in range(nst): Z = newton1(kd, Z, box)
    pc, h = box; p = klin(pc[0], h[0], 0) + klin(pc[1], h[1], 1).mI(); nu = klin(pc[2], h[2], 2); p2 = p * p; K1 = kone(1.) + p2; K2 = kone(1.) - p2; i2 = K2.inv(); W = kscale(Z[0] * K1, .5); I = W.inv(); B = -((Z[0] * K1) * i2)
    r3 = reK(Z[1]); Am = Z[0] * (r3 * (nu * K2 - K1)); t = reK(((Am + K2) * (K2 - Am).inv()).mI()); S = kone((S0_ + S1_) / 2); S.er = (S1_ - S0_) / 2
    for _ in range(3): S = reK(rcubK(S, t))
    q = p * I; k = NMK[kd][0]; w2 = W * W; w3 = w2 * W
    y2 = Z[0] * Z[2]; y2 = w3 * y2 if k == 'A' else w2 * y2 if k == 'C' else y2
    y3 = B * Z[3]; y3 = w3 * y3 if k == 'B' else w2 * y3 if k == 'D2' else w2 * (Z[0] * y3) if k == 'D1' else y3
    y4 = w3 * (Z[2] * Z[4]) if k == 'A' else Z[4] * I if k == 'C' else Z[4]; y5 = w3 * (Z[3] * Z[5]) if k == 'B' else Z[5] * I if k == 'D2' else Z[5]
    y6 = w2 * (Z[2] * Z[6]) if k == 'A' else w2 * (Z[3] * Z[6]) if k == 'B' else Z[6] * I * I if k == 'D1' else Z[6] * I
    return reK(nu * r3), r3, S, [Z[0], q * q, y2, y3, y4, y5, y6], q
def kchoose9(F, gl, s0, s1):
    """the rule E1FHL.no_neg_h (labsH), as in cspq/emit_th_v1.py"""
    if s1 >= 1: return None, 0., None
    best = dict(rp=0, rm=0, mp=0, mm=0, mg=0, ep=0, em=0, eg=0, k3=1, k5=1); ra = rb = rg = 0.; pa = pb = pg = None
    for md, k, a, e, c in kways(F, Lb(13), gl):
        x = pwide(a, e)
        if x > ra or pa is None: ra = x; pa = c; best.update(mp=md, ep=k)
    for md, k, a, e, c in kways(F, Lb(14), gl):
        x = pwide(a, e)
        if x > rb or pb is None: rb = x; pb = c; best.update(mm=md, em=k)
    k3 = int(1.0002 * 9 * (1 + s1 ** 2) ** 3 / (s0 ** 5 * (1 - s1 ** 4) ** 2)) + 2; z = F.size(Lp(14)); k5 = 0 if z > 0 else int(math.exp(min(-z - .01, 60.)))
    if k5 < 1: return None, 0., None      # Lean: sizeLe 1 k5 asks for 0 < k5
    for md, k, a, e, c in kways(F, Lp(14), gl):
        if md: continue
        rg = min(pnreal(a, e), (math.sqrt(3.) * math.cos(a) + abs(math.sin(a)) + 1.7319 * k5 / k3) / max(2 * e, 1e-12)); pg = c; best.update(mg=0, eg=k)
    best.update(k3=k3, k5=k5); r = min(ra, rb, rg); return best, r, (pa if r == ra else pb if r == rb else pg)
def full9(s, st, g):
    QS, R, regs, F1 = st; n0, n1, O = s.P['n0'], s.P['n1'], s.P['outs']; regs = list(regs); ksteps(R, s.P['steps'][n0 + n1:], regs); F = FK([regs[j] for j in O], QS)
    if not F.ok: return None, None, 0., None
    X = [(F.size(Lw1(W, a, b)), F.size(Lw2(W, a, b))) for W, a, b in ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22))]; ch = choose(s.sl64, max(p for p, q in X), max(q for p, q in X)); b, ra, c = kchoose9(F, klog(g), s.s0, s.s1); return b, ch and ch[0], (ra if ch and b else 0.), c
def outr(c, e, lo, hi):
    """twin of outT: the number (coefficients c, error e) lies outside lo .. hi (units 2^-64) on the whole box"""
    w = float(np.abs(c[1:]).sum()) + e; m = 1e-9 + 1e-3 * w; return c[0] - hi / S64 > w + m or lo / S64 - c[0] > w + m
def empty(r2, r3, sm, a):
    B = CBX; return outr(r2.c.real, r2.er, B[0], B[1]) or outr(r3.c.real, r3.er, B[2], B[3]) or outr(sm.c.real, sm.er, B[4], B[5]) or outr(a.c.real, a.er, B[6], B[7]) or outr(a.c.imag, a.ei, B[8], B[9])
def leafL(kd, C, r, box, lift):
    """without a Newton step, then with one, then with two"""
    ax = None
    for n in range(NSTMAX + 1):
        o, c = leafN(kd, C, r, box, lift, n)
        if o: return dict(o, ops=(7,) * n), None
        ax = c if c is not None else ax
    return None, ax
MUY = [13]; RATM = float(os.environ.get('RATM', '1.3')); NSTMAX = int(os.environ.get('NST', '2')); USEM = os.environ.get('MASSR', '1') == '1'
L3M = [(3, 3), (1, 2), (10, -3), (2, -5), (2, 3), (0, -3)]
def flatK(F, L, ql):
    """the number comb(L) without its power of q (Lean: flatC with a model of q): argument, imaginary error, polynomial, bound of the logarithm of its size; None if q has no logarithm on the box"""
    ar, c, er, ei, lg, ex = F.prod(L)
    if ex:
        if ql is None: return None
        lg += ex * math.log(abs(ql[0])); ar += ex * math.atan2(ql[0].imag, ql[0].real); c = c + ex * ql[1].c; er += abs(ex) * ql[1].er; ei += abs(ex) * ql[1].ei
    x = (float(np.abs(c.real).sum()) + er) * 1.015 + .005; return ar, float(np.abs(c.imag).sum()) + ei, c, (99. if x >= 7.9 else lg + 8 * math.log(8 / (8 - x)))
D20 = 1 << 20; LYI = [(i_, -k_) for i_, k_ in L3M]
def int3(lo, hi, k3, k5, rm, mp, m, tt, e):
    """the integer tests of Lean E1FLC.numY3 (numC, numA, numB)"""
    F_ = 10000 * ((m - D20) * (2 * m * m + 5 * m * D20 + 2 * D20 * D20)); Z_ = m * (D20 + m)
    if not (m > 0 and 2 * e * 25981 * Z_ <= F_ and 2 * e * 25980 * Z_ <= F_): return False
    G_ = D20 * D20 + m * D20 + m * m; P64 = 1 << 64
    if not m ** 6 * k3 ** 2 * k5 ** 6 * (D20 * P64 + hi * k5 + tt * P64) ** 2 * (P64 * mp * D20) ** 6 < ((P64 * mp + lo * D20) * tt + lo * D20 * D20) ** 6 * G_ ** 3 * D20 ** 8 * (D20 * P64) ** 2: return False
    return (tt ** 3 * (8 * D20 + tt) ** 2) ** 2 * G_ ** 3 * (rm * mp ** 3) ** 2 < (64 * D20 ** 5) ** 2 * D20 ** 14
def rule3m(F, ql, y, m, e1, e2, k1, k2):
    """the rule with a threshold: (k3, k5, rm, mp, mm, mg, ep) or None, and the margin (logarithm)"""
    yi, mi = flatK(F, LYI, ql), flatK(F, [(i_, k_) for i_, k_ in Lmu], ql)
    if yi is None or mi is None or yi[3] > 30 or mi[3] > 30: return None, -9.
    a, b = math.cos(y[0]), abs(math.sin(y[0])); e = y[1] * e1 + e2; num = a + abs(a) * e * e / 2 + b * e; dl, dh = b * (1 - e * e / 2) - abs(a) * e, b + abs(a) * e
    if e >= .98 or (num >= 0 and dl <= 0): return None, -9.
    K = num / dl if num >= 0 else num / dh; K += abs(K) * k1 + k2; c = K * (2.5981 if K >= 0 else 2.598)
    if K > 3000: return None, -9.
    f = lambda x: x + .5 - 1 / x - 1 / (x + 1); lo, hi = 1e-7, 1e7
    for _ in range(120): x = math.sqrt(lo * hi); lo, hi = (x, hi) if f(x) < c else (lo, x)
    rho = hi * 1.002; G = 1 + rho + rho * rho; B = [x_ / S64 for x_ in CBX]; Mlo, Mhi = 1 + B[0] + B[2], 1 + B[1] + B[3]; best = (-9., None)
    for w in (.3, .1, .05, .03):
        ly, lm, lyi, lmi = y[3] + w, m[3] + w / 2, yi[3] + w, mi[3] + w / 2; mu, ml = math.exp(lm), math.exp(-lmi)
        la = lambda T: 6 * math.log((1 + Mlo * ml) * T + Mlo * ml) + 3 * math.log(G) - 6 * math.log(rho) - 2 * ly - 6 * lm - 2 * math.log(1 + Mhi * mu + T)
        lb = lambda T: -(6 * math.log(T) + 4 * math.log(1 + T / 8) + 3 * math.log(G) + 2 * lyi + 6 * lmi)
        lo, hi = 1e-5, 1e5
        for _ in range(80): x = math.sqrt(lo * hi); lo, hi = (x, hi) if la(x) < lb(x) else (lo, x)
        v = min(la(hi), lb(hi)); best = max(best, (v, None), key=lambda z: z[0])
        if v > .02:
            U = lambda z: int(math.exp(z) * D20) + 2; p = (U(ly), U(lm), U(lyi), U(lmi), int(rho * D20) + 1, int(hi * D20) + 1, math.ceil(K * D20))
            L_, H_ = 2 ** 64 + CBX[0] + CBX[2], 2 ** 64 + CBX[1] + CBX[3]
            if int3(L_, H_, *p): return p, v
    return None, best[0]
def rule3(F, ql, y, m):
    """first with a wide reserve for the angle, then with a small one (v20 to v22 had only the small one: the kernel refused 1 of 70 such certificates at angK)"""
    for mg_ in ((1.2, .012, .03, .02), (1.1, .008, .015, .01), (1.05, .005, .008, .005)):
        p, v = rule3m(F, ql, y, m, *mg_)
        if p: return p, v
    return p, v
def fullm(lf, st, g, q1):
    """label 1 by the sharp size rule (E1FLC.killed1_of_massZ): y = E^3 / (m5^2 m1^3) not real and |y| (1 + M |m1/m5|) < M^3, or Re y <= 0, |Im y| <= sg |y|, 100 sg^3 |y| (1 + M |m1/m5|) < 519 M^3; the labels w by sizes or maker07's windows: (par, thr, ratio, axis, lists)"""
    QS, R, regs, F1 = st; n0, n1, O = lf.P['n0'], lf.P['n1'], lf.P['outs']; regs = list(regs); ksteps(R, lf.P['steps'][n0 + n1:], regs); F = FK([regs[j] for j in O], QS); no = (None, None, 0., None, None)
    if not F.ok: return no
    ql = klog(q1); y, m = flatK(F, L3M, ql), flatK(F, [(i, -k) for i, k in Lmu], ql)
    if y is None or m is None or y[3] > 30 or m[3] > 30: return no
    x = pnreal(y[0], y[1])
    if x < RATM: return None, None, x / RATM, y[2], None
    B = [x_ / S64 for x_ in CBX]; Mlo, Mhi = 1 + B[0] + B[2], 1 + B[1] + B[3]; U = lambda v, e: int(math.exp(v + e) * 2 ** 20) + 2; lhs = lambda yn, mn: yn / 2 ** 20 * (1 + Mhi * mn / 2 ** 20); rp = None; best = 0.
    for e in (.7, .3, .1, .05):
        yn, mn = U(y[3], e), U(m[3], e); best = Mlo ** 3 / lhs(yn, mn)
        if best > 1.0001: rp, sg = 0, 0; break
    if rp is None:
        a, b_ = math.cos(y[0]), abs(math.sin(y[0])); et = y[1] * 1.02 + .002
        if a < 0 and et < .98 and b_ * et * 1.02 <= -a * (1 - et * et / 2):
            for e in (.7, .3, .1, .05):
                yn, mn = U(y[3], e), U(m[3], e); s_ = (-a * et + b_) * (1 + e / 4) + 1e-4; best = 5.19 * Mlo ** 3 / (s_ ** 3 * lhs(yn, mn))
                if best > 1.0001: rp, sg = 1, int(s_ * 2 ** 20) + 2; break
    p3 = None
    if rp is None:
        p3, v3 = rule3(F, ql, y, m)
        if p3 is None: return None, None, min(.9, max(max(best, 0.) ** (1 / 3) * .9, .9 * math.exp(min(v3, 0.) / 6))), y[2], None
    S = {j: (F.size(Lw1(*WLAB[j])), F.size(Lw2(*WLAB[j]))) for j in range(2, 6)}; ok = [j for j in S if choose(lf.sl64, *S[j])]; ch = None; W = [[] for _ in range(6)]
    while ok:
        ch = choose(lf.sl64, max(S[j][0] for j in ok), max(S[j][1] for j in ok))
        if ch: break
        ok.remove(max(ok, key=lambda j: max(S[j])))
    for j in range(2, 6):
        if j in ok: continue
        w, o = winlab(F, lf, ql, j, RW) if ql else (None, None)
        if w is None or w[0] != 0 or getattr(o, 'gz', False): return None, None, .5, F.prod([(i, -k) for i, k in Lw2(*WLAB[j])])[1], None
        W[j] = [rnd(t) for t in w[1:]]
    b = dict(NOT); MUY[0] = 14 if p3 else 13
    if p3: b.update(k3=p3[0], k5=p3[1], rm=p3[2], mp=p3[3], mm=p3[4], mg=p3[5], ep=p3[6])
    else: b.update(k3=yn, k5=mn, rp=rp, rm=sg)
    return b, (ch[0] if ok else thr(lf.sl64, -20.)[0]), x, None, W
def leafN(kd, C, r, box, lift, nst):
    k, sg = NMK[kd]
    try: r2, r3, sm, Y, q = lmodels(kd, C, r, box, nst)
    except Bad: return None, None
    if empty(r2, r3, sm, Y[0]): return dict(QS=0, md=0, par=NOT, thr=[0, 0, 0, 1, 1], ops=(), mu=8, ratio=9., w=None), None
    if lift < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
    g = Y[1]; F = LeafM(k, sg, r2, r3, sm); st = F.first(Y, q); QS = int(st[0] * S64) + 1; mt = list(thr(F.sl64, -20.)[0])
    def dat(md, par, th, mu, x, w=None): return dict(QS=QS, md=md, par=par, thr=list(th), ops=(), mu=mu, ratio=min(x, 9.), w=w)
    m = F.mass(st, q * g, g); ax = m[2] if m else None; bx = m[1] if m else 0.
    if m and m[1] >= RAT: return dat(1, NOT, mt, 0, m[1]) if m[0] == 0 else dat(0, NOT, mt, m[0], m[1]), None
    if THIN and USE17:
        o7 = one17(F, st, q, nst)
        if o7: return o7, None
    try: b, th, x, c, W = fullw(F, st, g, q)
    except Bad: return None, ax
    if x >= RAT: return dat(0, b, th, 0, x, W), None
    if c is not None and x == .01: return None, c
    if c is not None and x >= bx: ax, bx = c, x
    if USEM:
        try: b, th, x, c, W = fullm(F, st, g, q)
        except Bad: b, x, c = None, 0., None
        if b is not None and x >= RATM: return dat(0, b, th, MUY[0], x, W), None
        if c is not None and x > bx: ax, bx = c, x
    b, th, x, c = full9(F, st, g)
    if x >= RAT: return dat(0, b, th, 9, x), None
    if c is not None and x > bx: ax = c
    return None, ax
KAX = int(os.environ.get('KAX', '12'))
def growL(kd, C, r, box, l):
    st = collections.Counter(); PTH = []
    def go(C, box, k, pth='', na=(0, 0, 0)):
        st['tried'] += 1
        if st['open'] or st['tried'] > MAXP or st['leaves'] >= MAXL: st['open'] += 1; return None
        try: o, c = leafL(kd, C, r, box, l)
        except Exception as ex:
            o, c = None, None; st[type(ex).__name__] += 1
            if os.environ.get('TRACE') and st[type(ex).__name__] == 1: import traceback; traceback.print_exc()
        if o: st['leaves'] += 1; st['least'] = min(st['least'] or 9., o['ratio']); return o
        if k >= DMX:
            st['open'] += 1
            if os.environ.get('PATHS'): print('open at', kd, 'lift', l, pth.strip(), flush=True)
            return None
        ax = axis_of(c, C); q = []
        if na[ax] >= KAX: ax = min(range(3), key=lambda j: na[j])
        if na[ax] >= KAX: st['open'] += 1; return None
        nb = tuple(v + (j == ax) for j, v in enumerate(na))
        for sg_ in (-1, 1): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg_ * h2[ax]; q.append(go(C @ HM[ax, sg_].T, (c2, h2), k + 1, pth + ' %d%s' % (ax, '+' if sg_ > 0 else '-'), nb))
        return [ax] + q
    t = go(C, box, 0); return t, st
os.environ.setdefault('STRAT', 'ec'); THIN = os.environ.get('THIN', '1') == '1'; TR_ = 'LQ'
if THIN: exec(compile(open(LC + 'thin_%s.py' % os.environ.get('THV', 'v24')).read(), 'thin2', 'exec'))
def prod2_(s, L):
    """as FK.prod, but the errors of a factor that stands twice in L are added one by one, as Lean's combC does (y holds the factor 2 with -5 and 3: 8 times its error, not 2 times)"""
    w, u = [0] * s.n, [0] * s.n
    for i, m in L: w[i] += m; u[i] += abs(m)
    c = np.zeros(N, complex); er = ei = lg = ar = 0.; ex = 0
    for i in range(s.n):
        if u[i]: a, l = s.l[i]; c += w[i] * l.c; er += u[i] * l.er; ei += u[i] * l.ei; lg += w[i] * math.log(abs(a)); ar += w[i] * math.atan2(a.imag, a.real); ex += w[i] * s.ex[i]
    return ar, c, er, ei, lg, ex
FK.prod = prod2_; FG.prod = prod2_; FKD.prod = prod2_
def swt(x): return '⟨⟨⟨%d, %s, %s, %d, %d, %d⟩, [%s], %d⟩, %s⟩' % (x['QS'], 'true' if x['md'] else 'false', par(x['par'], x['thr']), x['thr'][0], x['thr'][1], x['thr'][2], ', '.join(map(str, x.get('ops') or ())), x['mu'], '[]' if not any(x.get('w') or []) else '[' + ', '.join('[' + ', '.join(map(str, l)) + ']' for l in x['w']) + ']')
def treeT(t): return '.lf ' + swt(t) if isinstance(t, dict) else '.nd %d (%s) (%s)' % (t[0], treeT(t[1]), treeT(t[2]))
def costL(t): return (.12 if t['mu'] == 8 else .45 if t['md'] or t['mu'] in (1, 2) else 1.) + .9 * len(t.get('ops') or ()) if isinstance(t, dict) else costL(t[1]) + costL(t[2])
def piecesL(t, r, l, b, lk):
    B, k = [], [0]; T_ = 'lf%s %s_d %s %s_pd cb %s' % (TR_, r, lk, r, b)
    def go(t, s):
        if isinstance(t, dict) or costL(t) <= PC:
            n = k[0]; k[0] += 1; B.append('def %s_t%s%d : Tr SW := %s' % (r, l, n, treeT(t))); B.append('kchk %s_%s%d : genB (%s) %s_t%s%d %s' % (r, l, n, T_, r, l, n, s)); return '%s_t%s%d' % (r, l, n), '%s_%s%d' % (r, l, n)
        a, p = go(t[1], '(S3.L %s %d)' % (s, t[0])); c, q = go(t[2], '(S3.R %s %d)' % (s, t[0])); return '(.nd %d %s %s)' % (t[0], a, c), '(nd_ok %s %s)' % (p, q)
    a, p = go(t, 'S3.root'); return B + ['def %s_t%s : Tr SW := %s' % (r, l, a), 'kjoin %s_%s : tree%s %s_d %s %s_pd cb %s %s_t%s := tree%s_of (t := %s_t%s) %s_h (show genB (%s) %s_t%s S3.root = true from %s)' % (r, l, TR_, r, lk, r, b, r, l, TR_, r, l, r, T_, r, l, p)]
def rootpoly(kd, C, r, box):
    """digits (units 2^-64, degree <= 5) of an approximate root of (1 + s^2)(1 + s^2 om) / s^2 on the whole box"""
    _, _, S, _, _ = lmodels(kd, C, r, box); s2 = S * S; x = (kone(1.) + s2) * (kone(1.) + kscale(s2, W3)) * s2.inv(); q, _ = root(TM(x.c), 2, np.sqrt(x.c[0])); f = lambda im: [(m, int(round((q.c[i].imag if im else q.c[i].real) * S64))) for m, i in IX.items() if sum(m) <= 5]
    return f(0), f(1)
if __name__ == '__main__':
    LSET = set(open(ONLYL).read().split('\n')) if ONLYL else (); t0 = time.time(); LEFT, keep, H, CO, NE, NW = [], [], collections.Counter(), 0., 0, collections.Counter(); cntn = lambda t: collections.Counter([len(t.get('ops') or ())]) if isinstance(t, dict) else cntn(t[1]) + cntn(t[2]); cnt8 = lambda t: int(t['mu'] == 8) if isinstance(t, dict) else cnt8(t[1]) + cnt8(t[2])
    for f in FILES:
        for q in certs(f):
            P = polysL(q); E = [G1.entry(P[j], int(q['rR'][j]), int(q['rI'][j])) for j in range(7)]; d = dict(pc=q['pc'], h=q['h']); C, r, box = start(d, E); r = r * RSC; Tt = [None, None]
            for j, l in enumerate((1, -1)):
                if ONLYL and '%s %s %s' % (q['mod'].split('.')[-1], q['c'], 'pm'[j]) not in LSET: continue
                t, st = (growT if THIN and q['kd'] in 'AB' else growCD if THIN else growL)(q['kd'], C, r, box, l)
                if st['open']: LEFT.append((q['mod'], q['c'], q['root'], q['kd'], 'pm'[j], 'tried %d closed %d' % (st['tried'], st['leaves']), ' '.join('%s:%d' % (k, v) for k, v in st.items() if k not in ('tried', 'leaves', 'open', 'least'))))
                else: Tt[j] = (t, st['leaves'], st['least'], costL(t)); H[st['leaves']] += 1; CO += costL(t); NW += cntn(t)
            if any(Tt): keep.append((q, E, C, r, box, Tt))
            NE += sum(cnt8(t[0]) for t in Tt if t)
    nm = os.path.basename(FILES[0])[:-5]; print(nm, 'certificates', len(keep), 'lifts closed', sum(H.values()), 'left', len(LEFT), 'by leaves', dict(sorted(H.items())), 'cost %.0f' % CO, 'empty leaves', NE, 'Newton steps', dict(sorted(NW.items())), 'secs %.0f' % (time.time() - t0), flush=True)
    if os.environ.get('SHOW'): print('\n'.join(map(str, LEFT[:int(os.environ['SHOW'])])))
    os.makedirs(LOUT + '/' + LPK, exist_ok=True); open('%s/%s.left.tsv' % (LOUT, nm), 'w').write(''.join('\t'.join(map(str, x)) + '\n' for x in LEFT))
    if not ONLY:
        G, cur, k = [], [], 0.
        for x in keep:
            n = sum(t[3] for t in x[5] if t)
            if cur and k + n > LPER: G.append(cur); cur, k = [], 0.
            cur.append(x); k += n
        if cur: G.append(cur)
        for n, grp in enumerate(G):
            NM_ = '%s_%s%d' % (nm, os.environ.get('SUF', ''), n); B, info = [], []
            for q, E, C, r, box, Tt in grp:
                c = q['c']; wr, wi = rootpoly(q['kd'], C, r, box); z = lambda v: str(v) if v >= 0 else '(%d)' % v; lk = LK[q['kd']]
                B += ['/-- certificate %s.%s, solution %d, kind %s -/' % (q['mod'], c, q['root'], q['kd']), 'def %s_pd : PD := ⟨%s, unpY [%s]⟩' % (c, ', '.join(z(int(v)) for ab in zip(q['pc'], q['h']) for v in ab), ', '.join('(%s, %s, %d)' % (pack(e[0], 96), pack(e[1], 96), e[2]) for e in E)),
                      'def %s_d : QX := d%s (unp 160 mon6 %s) (unp 160 mon6 %s)' % (c, q['kd'], pack(wr, 160), pack(wi, 160)), 'kchk %s_h : headLC %s_d %s_pd' % (c, c, c)]
                for l, b, t in (('p', 'false', Tt[0]), ('m', 'true', Tt[1])):
                    if t: B += piecesL(t[0], c, l, b, lk)
                B.append(''); info.append(dict(tree=TR_, mod=q['mod'], c=c, root=q['root'], kind=q['kd'], p=bool(Tt[0]), m=bool(Tt[1]), leaves=[t[1] if t else 0 for t in Tt], ratio=[round(t[2], 2) if t else 0 for t in Tt], cost=[round(t[3], 1) if t else 0 for t in Tt], Y=[[pack(e[0], 96), pack(e[1], 96), e[2]] for e in E]))
            X = ['import E1FLC.LeafT11', 'import E1FLC.DatV1', 'import CSL1.KthV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # %s.%s (h84/lc/emit_lc_v40.py, maker11, 2026-12-24): kills of certificates of the light chart gcp (%s), both lifts, trees E1FLC.tree%s -/' % (LPK, NM_, grp[0][0]['mod'], TR_), '', 'noncomputable section', '', 'namespace %s.%s' % (LPK, NM_), 'open E1FLC CSL1 ZQK R0SC.Box MixTM5 KGT KGS', '', '/-- the cell %s: ranges of rho2, rho3, s, re a2, im a2 -/' % CNM, 'def cb : CB := ⟨%s⟩' % ', '.join(str(x) if x >= 0 else '(%d)' % x for x in CBX), '']
            open('%s/%s/%s.lean' % (LOUT, LPK, NM_), 'w').write('\n'.join(X + B + ['end %s.%s' % (LPK, NM_), '', 'end', ''])); json.dump(info, open('%s/%s/%s.json' % (LOUT, LPK, NM_), 'w'))
