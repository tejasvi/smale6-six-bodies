"""maker11 h84/lc/thin_v22.py (= thin_v21 with the leaf mu = 19 in place of mu = 18, Lean E1FLC.LeafT11, KillT12: ranges of the masses on the sub-box; rp = 2: sizes without division, the factors 1, 2, 3 by l1 norms, every s; rp = 3: label 1 by E m5 / b0^2 not real, small A; = thin_v20 with two faults cured: the error radius of a factor that stands twice in a product counts as in Lean (|-5| + |3|, not |-2|), and the case t0 = 0 with the size of y in polar form gets t0 = 2^-64, since Lean reads t0 = 0 as the test with the l1 norm; = thin_v19 with the leaf mu = 18 in place of mu = 17, Lean E1FLC.LeafT10, KillT11: the products of the three large masses in the energy law (E1FLC.MassC4, MassC5), units 2^-64; = thin_v18 with wider reserves of the sizes at mu = 17: the kernel refused one leaf of the first 15 modules by 10 percent in |y|; = thin_v13 with the leaf mu = 17, Lean E1FLC.LeafT9, KillT10: all labels by masses and energy alone (E1FLC.MassC3), or label 1 by rule3 and the labels w by sizes; only the factors 0, 1, 2, 3, 10 are read, the factor 1 may vanish; two-scale program for A, B, one-scale program for every kind; s >= 7/8; = thin_v12 with the leaf mu = 16, Lean E1FLC.LeafT8: the scale S may vanish in the box: label 1 by rule3 (no power of S), the labels w by sizes with |S| <= its l1 norm and powers >= 0; = thin_v11 with the leaf mu = 15, Lean E1FLC.LeafT7: two-scale factors (thin leaf), label 1 by the rule with a threshold (rule3), the labels w by free sizes or windows; = thin_v10 with strategy e for the kinds A, B: look-ahead with the best ratio of ALL rules (leafR, with the new label 1 rules) in place of the thin leaf alone, and widths where a number fails; = thin_v9 for emit_lc_v20: leaf mu = 13 or 14; = thin_v8 for emit_lc_v19: the leaf mu = 13 in place of mu = 10 in the look-ahead; 2026-12-24; = thin_v7 with growR: the old leaf for the kinds C, D2, D1 with a look at both halves before the cut (measure: the best ratio of all its rules); = thin_v6 with the Newton steps written down for the leaves mu = 8 too: v3 to v6 lost them, the kernel refused such leaves; = thin_v5 with the leaf mu = 12, Lean E1FLC.boxT4: at the labels w sizes with free constants or maker07's windows on the two-scale factors; = thin_v4 with several strategies for the choice of the axis, tried one after the other until one closes the lift (env STRAT, default acbd); = thin_v3 with a slope in the badness where a factor is not yet clear of zero; = thin_v2 with a quick look (one test) for the choice of the axis and the leaves tried in the order of their kernel cost; = thin_v1 with the constant C as Lean E1FLC.okTC counts it, exact zero of the power of q in the ways 0 .. 4, leaf data for E1FLC.boxT2, growing of trees growT): maker12's thin leaf (FE1THIN.run4: two exact scales q and S = E / F, seven ways at label 1) in the LIGHT CHART, float twin with the error rules of the Lean kit (kitm_v5, kitrun_v1).
exec'd after the functions of emit_lc_v6.py.  Ratios to the scale straight from the light unknowns: A  X12 / E = z4 / z0, X23 / E = z6 / (z0 w);  B  X13 / F = z5 / b, X23 / F = z6 / (b w);  S from the last row divided by S^2 (FE1THIN.pE, pF)."""
CLS = [(1, 200), (2, 140), (4, 90), (9, 47), (19, 24)]
FTH = open(os.environ.get('TWODEF', LC + 'TwoDefV1.lean')).read()
def ops_(nm):
    t = FTH.split('def %s : List Op :=' % nm)[1].split('\n\n')[0]; o = []
    for m in re.finditer(r'\.(mul|add|sub|smul|cadd|neg|inv)((?: \(?-?\d+\)?)+)', t): o.append((m.group(1),) + tuple(int(x.strip('()')) for x in m.group(2).split()))
    return o
PH, PE, PF = ops_('pH'), ops_('pE'), ops_('pF')
def runops(ops, regs):
    for op in ops:
        k = op[0]
        if k == 'mul': z = regs[op[1]] * regs[op[2]]
        elif k == 'add': z = regs[op[1]] + regs[op[2]]
        elif k == 'sub': z = regs[op[1]] - regs[op[2]]
        elif k == 'smul': z = kscale(regs[op[4]], complex(op[1], op[2]) / op[3])
        elif k == 'cadd': z = kone(complex(op[1], op[2]) / op[3]) + regs[op[4]]
        elif k == 'neg': z = -regs[op[1]]
        elif k == 'inv': z = regs[op[1]].inv()
        regs.append(z)
    return regs
def tmodels(kd, C, r, box, nst):
    """as lmodels, with the ratios to the loose scale; Y = a, g, then the numbers 2 .. 6 of FE1THIN.TwoDefV1 (letters A2 / B2)"""
    r2, r3, S, Y, q = lmodels(kd, C, r, box, nst); Z = kms(C, r)
    for _ in range(nst): Z = newton1(kd, Z, box)
    pc, h = box; p = klin(pc[0], h[0], 0) + klin(pc[1], h[1], 1).mI(); p2 = p * p; K1 = kone(1.) + p2; K2 = kone(1.) - p2; W = kscale(Z[0] * K1, .5); I = W.inv()
    if kd == 'A': iz = kscale(K1 * I, .5); y4, y6 = Z[4] * iz, (Z[6] * iz) * I; return r2, r3, S, [Y[0], Y[1], Y[2], Y[3], y4, Y[5], y6], q
    ib = -kscale(K2 * I, .5); y5, y6 = Z[5] * ib, (Z[6] * ib) * I; return r2, r3, S, [Y[0], Y[1], Y[2], Y[3], Y[4], y5, y6], q
class R2K:
    def __init__(s, Q, g, S): s.q = {0: kone(1.), 1: Q, 2: g}; s.S = {0: kone(1.), 1: S}
    def fill(s, D, n, st):
        if n - st not in D: s.fill(D, n - st, st)
        D[n] = D[n - st] * D[st]
    def pw(s, a, b):
        if a not in s.q: s.fill(s.q, a, 2)
        if b not in s.S: s.fill(s.S, b, 1)
        return s.q[a] * s.S[b] if a and b else s.q[a] if a else s.S[b]
    def conv(s, x, d): return x[1] if d == (0, 0) else x[1] * s.pw(*d)
def steps2K(R, ST, regs):
    for op in ST:
        k = op[0]
        if k in ('add', 'sub', 'cadd'):
            if k == 'cadd': x = regs[op[4]]; y = ((0, 0), kone(complex(op[1], op[2]) / op[3]))
            else: x, y = regs[op[1]], regs[op[2]]
            e = (min(x[0][0], y[0][0]), min(x[0][1], y[0][1])); u = R.conv(x, (x[0][0] - e[0], x[0][1] - e[1])); v = R.conv(y, (y[0][0] - e[0], y[0][1] - e[1])); z = (e, u + v if k != 'sub' else u - v)
        elif k == 'mul': x, y = regs[op[1]], regs[op[2]]; z = ((x[0][0] + y[0][0], x[0][1] + y[0][1]), x[1] * y[1])
        elif k == 'neg': x = regs[op[1]]; z = (x[0], -x[1])
        elif k == 'smul': x = regs[op[4]]; z = (x[0], kscale(x[1], complex(op[1], op[2]) / op[3]))
        elif k == 'inv': x = regs[op[1]]; z = ((-x[0][0], -x[0][1]), x[1].inv())
        regs.append(z)
def newS(sig, r2, r3, s, Y, Q):
    """the model of the loose scale from the last row (FE1THIN.scS)"""
    regs = runops(PH + [o for o in (PF if sig else PE) if o not in ()][0:], [r2, r3, s] + list(Y) + [Y[1] * Q]); return regs[-1]
class Box2K:
    def __init__(b, sig, r2, r3, s, Y, Q, smax):
        b.QS = math.sqrt(Y[1].mag()) * 1.0001; b.g = Y[1]; b.smax = smax; b.S = newS(sig, r2, r3, s, Y, Q); R = R2K(Q, Y[1], b.S); s2 = s * s; is2 = s2.inv(); A2 = []
        for z in (W3, W3.conjugate()): x = (kone(1.) + s2) * (kone(1.) + kscale(s2, z)) * is2; q, _ = root(TM(x.c), 2, np.sqrt(x.c[0])); A2.append(kroot(x, q.c))
        z0 = (0, 0); o = kone(1.); D = [((3, 1), o), (z0, Y[3]), ((3, 1), Y[4]), (z0, Y[5]), ((2, 1), Y[6])] if not sig else [(z0, Y[2]), ((3, 1), o), (z0, Y[4]), ((3, 1), Y[5]), ((2, 1), Y[6])]
        regs = [(z0, r2), (z0, r3), (z0, s), (z0, Y[0]), ((1, 0), o)] + D + [(z0, A2[0]), (z0, A2[1]), (z0, kone(W3)), (z0, kone(W3.conjugate())), (z0, kone(1.))]; P_ = PR['AB']
        steps2K(R, P_['steps'][P_['n0']:], regs); F = [regs[j] for j in P_['outs']]; b.ex = [x[0] for x in F]; b.l = [klog(x[1]) for x in F] + [klog(b.S), klog(b.g)]; b.F = F; b.ok = all(b.l[:24])
    def prod(b, L, qe=0, useg=False):
        """exponent of q left, argument, imaginary error, log size of the constant, l1 of the real part"""
        w = [0] * 25
        for i, m in L: w[i] += m
        ea = sum(m * x[0] for m, x in zip(w, b.ex)) + qe; w[23] = sum(m * x[1] for m, x in zip(w, b.ex))
        if useg:
            if ea % 2: return None
            w[24] = ea // 2; ea = 0
        c = np.zeros(N, complex); er = ei = ar = lg = 0.
        for m, l in zip(w, b.l):
            if m:
                if l is None: return None
                a, k = l; c = c + m * k.c; er += abs(m) * k.er; ei += abs(m) * k.ei; ar += m * math.atan2(a.imag, a.real); lg += m * math.log(abs(a))
        return ea, ar, (float(np.abs(c.imag).sum()) + ei) * 1.01, lg, (float(np.abs(c.real).sum()) + er) * 1.015 + .005, c, w[23]
    def size(b, L, qe=0):
        p = b.prod(L, qe)
        return 99. if p is None or p[0] < 0 or p[4] >= 7.9 else p[3] + 8 * math.log(8 / (8 - p[4])) + p[0] * math.log(b.QS)
def phaseK(p, kap):
    """use of the phase room as FE1THIN.phK counts it: <= 0 passes"""
    if p is None: return 9.
    a, r = p[1], p[2]; S, C = abs(math.sin(a)), abs(math.cos(a)); co = 1 - r * r / 2 + r ** 4 / 32 if r * r < 8 else -1.
    return (S + C) / kap - (S * co - C * min(r, 1.)) if r < 2.8 else 9. + r
negL_ = lambda L: [(i, -m) for i, m in L]; LW_ = ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22)); N2_ = lambda W: negL_(Lb(W)) + LQ4 + LQ4
SLOPE = ['max']; USE15 = os.environ.get('MU15', '1') == '1'
PHX, VMX = float(os.environ.get('PHX', '.01')), float(os.environ.get('VMX', '.1')); TDX = 1 << 30
def constT(r2, r3, s, a):
    """12 (a1 + b0) / b0 bI^3 aI dI : the constant C of Lean E1FLC.okTC (sizes = l1 norms of the models, inverses as models)"""
    b = kscale(a, -1j); c = KM(b.c.conj(), b.er, b.ei); sg = s * s * s; s2 = sg * sg + kone(1.); r22 = r2 * r2; r33 = r3 * r3 * r3; o = kone(1.); bb, cc = b * b, c * c
    D = kscale((r22 * s2 + (sg * ((r22 * r2 + r33) - o)) * (b + c)) - (r2 * s2) * ((bb + b * c) + cc) - (r22 * sg) * (((bb * b + bb * c) + b * cc) + cc * c), 2.); A = (r2 - bb) * (o - r22 * bb) - r33 * bb
    if CBX[2] <= 0 or CBX[1] < 0: return None
    try: return 12. * (CBX[1] + CBX[2]) / CBX[2] * a.inv().mag() ** 3 * (A.mag() + 2 ** -60) * D.inv().mag()
    except Bad: return None
def test4T(b, C, s0, s1):
    """(way, theta or delta) or None, badness"""
    if not b.ok:
        q_ = [min(rl_(x[1]), 1e4) for x in list(b.F) + [(0, b.S)]]; b.fail = max(range(24), key=lambda i: q_[i]); return None, 1e3 + (50 * max(q_) if SLOPE[0] == 'max' else 10 * sum(min(v, 20.) for v in q_) if SLOPE[0] == 'sum' else 0.)
    base = max(max(b.size(Lw1(*t)) for t in LW_) + math.log(384), max(b.size(Lw2(*t)) for t in LW_) + math.log(216), b.size(Lmu)) + .05
    if base > 0: return None, 10. + base
    bad = 9e9; de = 1 - (s1 + 1e-9) ** 4
    if de > 1e-7 and s0 ** 2 * 4 > 3.0001:
        S1 = max(b.size(negL_(Lb(W))) for W in (13, 14)); S2 = max(b.size(N2_(W)) for W in (13, 14))
        for j, a1, a2 in ((6, 4320, 13824), (7, 27 * 2 ** 34, 288)):
            v = max(S1 + math.log(a1), S2 + math.log(a2)) - 3 * math.log(de) + VMX
            if v <= 0 and (j == 6 or s0 ** 2 > .9301): return (j, de), 0.
            bad = min(bad, .1 * max(v, 0.) + (0. if j == 6 or s0 ** 2 > .9301 else 1.))
    G_ = [b.prod(Lb(W), 0, True) for W in (13, 14)]; u = max(phaseK(p, 1000) for p in G_)
    if u <= -PHX: return (5, 1.), 0.
    bad = min(bad, max(u, 0.))
    if C:
        P1 = [b.prod(Lb(W), 40) for W in (13, 14)]
        if all(p and p[0] == 0 for p in P1):
            V = max(max(b.size(negL_(Lb(W)), -6) for W in (13, 14)) + math.log(4320), max(b.size(N2_(W), -6) for W in (13, 14)) + math.log(13824))
            for j, (kap, be) in enumerate(CLS):
                u = max(phaseK(p, kap) for p in P1); th = be / 1e4 / C; v = V - 3 * math.log(th) + VMX
                if u <= -PHX and v <= 0: return (j, th * (1 - 1e-6)), 0.
                bad = min(bad, max(u, 0.) + .1 * max(v, 0.))
    return None, bad
class FKS(FK):
    """the 23 factors with the scale put back (Lean: F.map (cE K5 XS)): logarithms with powers of q alone"""
    def __init__(s, b):
        aS, kS = b.l[23]; s.QS = b.QS; s.n = 23; s.ok = all(b.l[:24]); s.ex = [x[0] for x in b.ex]; s.l = []
        if s.ok:
            for (a, k), (_, c) in zip(b.l[:23], b.ex): s.l.append((a * aS ** c, KM(k.c + c * kS.c, k.er + abs(c) * kS.er, k.ei + abs(c) * kS.ei) if c else k))
def way1T(b, C, s0, s1):
    """label 1 alone: (way, theta or delta) or None, badness"""
    m = b.size(Lmu) + .02
    if m > 0: return None, 5. + min(m, 50.)
    bad = 9e9; de = 1 - (s1 + 1e-9) ** 4
    if de > 1e-7 and s0 ** 2 * 4 > 3.0001:
        S1 = max(b.size(negL_(Lb(W))) for W in (13, 14)); S2 = max(b.size(N2_(W)) for W in (13, 14))
        for j, a1, a2 in ((6, 4320, 13824), (7, 27 * 2 ** 34, 288)):
            v = max(S1 + math.log(a1), S2 + math.log(a2)) - 3 * math.log(de) + VMX
            if v <= 0 and (j == 6 or s0 ** 2 > .9301): return (j, de), 0.
            bad = min(bad, .1 * max(v, 0.) + (0. if j == 6 or s0 ** 2 > .9301 else 1.))
    G_ = [b.prod(Lb(W), 0, True) for W in (13, 14)]; u = max(phaseK(p, 1000) for p in G_)
    if u <= -PHX: return (5, 1.), 0.
    bad = min(bad, max(u, 0.))
    if C:
        P1 = [b.prod(Lb(W), 40) for W in (13, 14)]
        if all(p and p[0] == 0 for p in P1):
            V = max(max(b.size(negL_(Lb(W)), -6) for W in (13, 14)) + math.log(4320), max(b.size(N2_(W), -6) for W in (13, 14)) + math.log(13824))
            for j, (kap, be) in enumerate(CLS):
                u = max(phaseK(p, kap) for p in P1); th = be / 1e4 / C; v = V - 3 * math.log(th) + VMX
                if u <= -PHX and v <= 0: return (j, th * (1 - 1e-6)), 0.
                bad = min(bad, max(u, 0.) + .1 * max(v, 0.))
    return None, bad
def labW(b, F, qm):
    """labels w: (thresholds, six lists of break points) or None, badness"""
    fs = FKS(b); S = {j: (fs.size(Lw1(*WLAB[j])), fs.size(Lw2(*WLAB[j]))) for j in range(2, 6)}; ok = [j for j in S if choose(F.sl64, *S[j])]; ch = None; W = [[] for _ in range(6)]; bad = 0.
    while ok:
        ch = choose(F.sl64, max(S[j][0] for j in ok), max(S[j][1] for j in ok))
        if ch: break
        ok.remove(max(ok, key=lambda j: max(S[j])))
    ql = klog(qm)
    for j in range(2, 6):
        if j in ok: continue
        w, o = winlab(fs, F, ql, j, RW) if ql else (None, None)
        if w is None or w[0] != 0 or getattr(o, 'gz', False):
            _, c, er, ei, _, _ = fs.prod([(i, -m) for i, m in Lw2(*WLAB[j])]); _, c2, er2, ei2, _, _ = fs.prod(LG_(*WLAB[j])); bad += .2 + min(.2 * (float(np.abs(c).sum()) + er + ei) + .1 * (float(np.abs(c2).sum()) + er2 + ei2), 5.); continue
        W[j] = [rnd(t) for t in w[1:]]
    return (None if bad else ((ch[0] if ok else thr(F.sl64, -20.)[0]), W)), bad
def lab1Y(b, qm):
    """label 1 by the rule with a threshold on the factors with the scale put back: the seven numbers or None"""
    try: fs = FKS(b); ql = klog(qm)
    except Exception: return None
    if not fs.ok or not ql: return None
    y, m = flatK(fs, L3M, ql), flatK(fs, [(i_, -k_) for i_, k_ in Lmu], ql)
    if y is None or m is None or y[3] > 30 or m[3] > 30 or pnreal(y[0], y[1]) < RATM: return None
    return rule3(fs, ql, y, m)[0]
class FKD:
    """the 23 factors of the two-scale run without the scale (for products whose power of S is 0)"""
    def __init__(s, b): s.QS = b.QS; s.n = 23; s.ok = all(b.l[:23]); s.ex = [x[0] for x in b.ex]; s.cS = [x[1] for x in b.ex]; s.l = list(b.l[:23])
    prod = FK.prod
def sizeD(b, Sm, L):
    """log of the size of a product with powers >= 0 of the scale, |S| <= Sm; None if a power is negative"""
    w = [0] * 23
    for i, m in L: w[i] += m
    c = sum(m * x[1] for m, x in zip(w, b.ex)); a = sum(m * x[0] for m, x in zip(w, b.ex)); lg = 0.; e = 0.
    if c < 0 or a < 0: return None
    for m, l in zip(w, b.l[:23]):
        if m: aa, k = l; e += abs(m) * (float(np.abs(k.c.real).sum()) + k.er); lg += m * math.log(abs(aa))
    e = e * 1.015 + .005
    return None if e >= 7.9 else lg + 8 * math.log(8 / (8 - e)) + a * math.log(b.QS) + c * math.log(max(Sm, 1e-300))
def leafS(kd, b, F, qm, nst):
    """mu = 16"""
    if not all(b.l[:23]): return None
    Sm = b.S.mag() * 1.0001 + 1e-30; fs = FKD(b); ql = klog(qm)
    if not ql: return None
    for L in (L3M, Lmu):
        if sum(m * fs.cS[i] for i, m in L): return None
    y, m = flatK(fs, L3M, ql), flatK(fs, [(i_, -k_) for i_, k_ in Lmu], ql)
    if y is None or m is None or y[3] > 30 or m[3] > 30 or pnreal(y[0], y[1]) < RATM: return None
    p3 = rule3(fs, ql, y, m)[0]
    if not p3: return None
    S1 = [sizeD(b, Sm, Lw1(*WLAB[j])) for j in range(2, 6)]; S2 = [sizeD(b, Sm, Lw2(*WLAB[j])) for j in range(2, 6)]
    if None in S1 or None in S2: return None
    ch = choose(F.sl64, max(S1), max(S2))
    if not ch: return None
    p = dict(NOT); p.update(k3=p3[0], k5=p3[1], rm=p3[2], mp=p3[3], mm=p3[4], mg=p3[5], ep=p3[6]); return dict(QS=int(b.QS * S64) + 1, md=0, par=p, thr=list(ch[0]), ops=(7,) * nst, mu=16, ratio=1.06, w=None)
USE17 = os.environ.get('MU17', '1') == '1'; P64_ = 1 << 64; DW18 = -(-4265 * P64_ // 10000); DW17 = 447218; L3M0 = [t_ for t_ in L3M if t_[0] != 1]
class FG:
    """the factors as models (regs: exponents and model), logarithms on demand: exponents of q (ex) and of the scale (cS)"""
    def __init__(s, QS, regs, two):
        s.QS = QS; s.n = 23; s.ex = [x[0][0] if two else x[0] for x in regs]; s.cS = [x[0][1] if two else 0 for x in regs]; s.regs = regs; s.l = [None] * 23; s.done = set(); s.m1 = regs[1][1]
    def need(s, I):
        for i in I:
            if i not in s.done: s.l[i] = klog(s.regs[i][1]); s.done.add(i)
            if not s.l[i]: return False
        return True
    prod = FK.prod
def num17(lo, hi, k3, k5, rm, mp, al, ah, yl, yh, t0):
    """twin of Lean E1FLC.numL"""
    return lo > 0 and al * P64_ * mp <= lo * D20 ** 2 and hi * k5 <= ah * P64_ and k3 * k5 ** 3 <= yh * D20 ** 2 and (t0 == 0 or yl * rm * mp ** 3 <= D20 ** 6)
def numU17(dn, al, ah, yl, yh, tau, t0, k0, K):
    """twin of Lean E1FLC.numUN at N = 2^20"""
    N_ = D20
    if not ((N_ + ah + 16 * dn) * 10 ** 8 <= 192 * 2455 ** 2 * k0 and (dn * (N_ + ah) + 4 * dn ** 2) * 10 ** 4 <= 12 * 2455 * k0 ** 2 and dn ** 2 * (N_ + ah) <= k0 ** 3 and N_ + 3 * k0 <= 3 * (N_ + al) and yh * (N_ + ah + t0) * N_ ** 3 < (al * N_ + t0 * (N_ + al - k0)) ** 3): return False
    return t0 == 0 or (tau > 0 and 3 * tau ** 2 < N_ ** 2 and K * (3 * tau * N_ ** 2 - tau ** 3) < N_ ** 4 - 3 * tau ** 2 * N_ ** 2 and (t0 ** 3 * (t0 + 8 * dn) ** 2) ** 2 * (N_ ** 2 + tau ** 2) ** 3 < 4096 * N_ ** 6 * tau ** 6 * yl ** 2)
def rule17(dn, al, ah, yl, yh, K):
    """(tau, t0, k0) of the rule by sizes, first without an angle (t0 = 0), then with Re y <= K |Im y| (K in units 2^-20; None: no angle known); or None"""
    N_ = D20; k0 = max(((N_ + ah + 16 * dn) * 10 ** 8) // (192 * 2455 ** 2), int(math.sqrt((dn * (N_ + ah) + 4 * dn ** 2) * 1e4 / (12 * 2455))), int((float(dn) ** 2 * (N_ + ah)) ** (1 / 3))) + 3
    if N_ + 3 * k0 > 3 * (N_ + al): return None
    if numU17(dn, al, ah, 0, yh, 0, 0, k0, 0): return (0, 0, k0)
    if K is None or yl < 1: return None
    k = K / N_; g = lambda x: (1 - 3 * x * x) - k * (3 * x - x ** 3); lo, hi = 0., .577
    if g(hi) > 1e-6: tau = hi
    else:
        for _ in range(60): x = (lo + hi) / 2; lo, hi = (x, hi) if g(x) > 0 else (lo, x)
        tau = lo * .9995
    if tau < 1e-4: return None
    c = 6 * math.log(tau) - 3 * math.log(1 + tau * tau) + 2 * math.log(yl / N_ ** 2) - .002; lb = lambda T: c - 6 * math.log(T) - 4 * math.log(dn / N_ + T / 8); lo, hi = 1e-6, 1e5
    for _ in range(70): x = math.sqrt(lo * hi); lo, hi = (x, hi) if lb(x) > 0 else (lo, x)
    o = (int(tau * N_), int(lo * N_), k0); return o if o[1] > 0 and numU17(dn, al, ah, yl, yh, *o, K) else None
def numUP(dn, al, ah, pl, yl, yh, tau, t0, k0, K):
    """twin of Lean E1FLC.numUP at N = 2^64"""
    N_ = P64_
    if not ((N_ + ah + 16 * dn) * 10 ** 8 <= 192 * 2455 ** 2 * k0 and (dn * (N_ + ah) + 4 * dn ** 2) * 10 ** 4 <= 12 * 2455 * k0 ** 2 and dn ** 2 * (N_ + ah) <= k0 ** 3 and 0 < N_ + al - k0 and (ah + pl) * N_ <= 3 * (N_ + al - k0) * (N_ + al) and yh * (N_ + ah + t0) * N_ ** 3 < ((al + pl) * N_ + t0 * (N_ + al - k0)) ** 3): return False
    return t0 == 0 or (tau > 0 and 3 * tau ** 2 < N_ ** 2 and K * (3 * tau * N_ ** 2 - tau ** 3) < N_ ** 4 - 3 * tau ** 2 * N_ ** 2 and (t0 ** 3 * (t0 + 8 * dn) ** 2) ** 2 * (N_ ** 2 + tau ** 2) ** 3 < 4096 * N_ ** 6 * tau ** 6 * yl ** 2)
def num1P(al, ah, pl, yl, yh, m, t, e):
    """twin of Lean E1FLC.num1P at N = 2^64"""
    N_ = P64_; F_ = 10000 * ((m - N_) * (2 * m * m + 5 * m * N_ + 2 * N_ * N_)); Z_ = m * (N_ + m); G_ = N_ * N_ + m * N_ + m * m
    return m > 0 and 2 * e * 25981 * Z_ <= F_ and 2 * e * 25980 * Z_ <= F_ and m ** 6 * yh ** 2 * (N_ + ah + t) ** 2 * N_ ** 6 < ((N_ + al) * t + (al + pl) * N_) ** 6 * G_ ** 3 and (t ** 3 * (8 * N_ + t) ** 2) ** 2 * G_ ** 3 < 4096 * N_ ** 12 * yl ** 2
def icbrt(n):
    x = int(round(float(n) ** (1 / 3))) if n < 1 << 900 else 1 << ((n.bit_length() + 2) // 3)
    while x ** 3 < n: x += max(1, x >> 40)
    return x
def flatD(F, L, ql):
    """as flatK, the error radii with |m| summed over the entries of the list (Lean: combC adds entry by entry)"""
    ar, c, er, ei, lg, ex = F.prod(L); a_, s_ = collections.Counter(), collections.Counter()
    for i, m in L: a_[i] += abs(m); s_[i] += m
    for i in a_:
        x_ = a_[i] - abs(s_[i])
        if x_: er += x_ * F.l[i][1].er; ei += x_ * F.l[i][1].ei
    if ex: lg += ex * math.log(abs(ql[0])); ar += ex * math.atan2(ql[0].imag, ql[0].real); c = c + ex * ql[1].c; er += abs(ex) * ql[1].er; ei += abs(ex) * ql[1].ei
    x = (float(np.abs(c.real).sum()) + er) * 1.015 + .005; return ar, float(np.abs(c.imag).sum()) + ei, c, (99. if x >= 7.9 else lg + 8 * math.log(8 / (8 - x)))
def rule18(dn, al, ah, pl, yl, yh, K, zero=False):
    """(tau, t0, k0) of the rule by sizes, first with t0 = 0, then with Re y <= K |Im y| (K in units 2^-20; None: no angle known); or None"""
    N_ = P64_; k0 = max(((N_ + ah + 16 * dn) * 10 ** 8) // (192 * 2455 ** 2) + 1, math.isqrt((dn * (N_ + ah) + 4 * dn ** 2) * 10 ** 4 // (12 * 2455)) + 1, icbrt(dn ** 2 * (N_ + ah)) + 1)
    if N_ + al - k0 <= 0: return None
    n0_ = numUP(dn, al, ah, pl, 0, yh, 0, 0, k0, 0)
    if n0_ and (K is None or zero): return (0, 0, k0)
    if K is None or yl < 1 or (ah + pl) * N_ > 3 * (N_ + al - k0) * (N_ + al): return None
    k = K / D20; g = lambda x: (1 - 3 * x * x) - k * (3 * x - x ** 3); lo, hi = 0., .577
    if g(hi) > 1e-6: tau = hi
    else:
        for _ in range(60): x = (lo + hi) / 2; lo, hi = (x, hi) if g(x) > 0 else (lo, x)
        tau = lo * .9995
    if tau < 1e-5: return None
    if n0_ and numUP(dn, al, ah, pl, yl, yh, int(tau * N_), 1, k0, K << 44): return (int(tau * N_), 1, k0)
    c = 6 * math.log(tau) - 3 * math.log(1 + tau * tau) + 2 * (math.log(yl) - 2 * math.log(N_)) - .002; lb = lambda T: c - 6 * math.log(T) - 4 * math.log(dn / N_ + T / 8); lo, hi = 1e-12, 1e6
    for _ in range(80): x = math.sqrt(lo * hi); lo, hi = (x, hi) if lb(x) > 0 else (lo, x)
    o = (int(tau * N_), int(lo * N_), k0); return o if o[1] > 0 and numUP(dn, al, ah, pl, yl, yh, *o, K << 44) else None
def rule18a(al, ah, pl, yl, yh, K):
    """label 1: (rho0, t0) of E1FLC.Mass5 or None, and the margin (logarithm)"""
    N_ = P64_; k = K / D20
    if k > 3e4 or yl < 1: return None, -9.
    c = k * (2.5981 if k >= 0 else 2.598); f = lambda x: x + .5 - 1 / x - 1 / (x + 1); lo, hi = 1e-7, 1e7
    for _ in range(100): x = math.sqrt(lo * hi); lo, hi = (x, hi) if f(x) < c else (lo, x)
    rho = hi * 1.0005; G = 1 + rho + rho * rho; A0, A1, P0 = al / N_, ah / N_, pl / N_; lyh, lyl = math.log(yh) - 2 * math.log(N_), math.log(yl) - 2 * math.log(N_)
    la = lambda T: 6 * math.log((1 + A0) * T + A0 + P0 + 1e-300) + 3 * math.log(G) - 6 * math.log(rho) - 2 * lyh - 2 * math.log(1 + A1 + T); lb = lambda T: 2 * lyl - (6 * math.log(T) + 4 * math.log(1 + T / 8) + 3 * math.log(G)); lo, hi = 1e-14, 1e6
    for _ in range(90): x = math.sqrt(lo * hi); lo, hi = (x, hi) if la(x) < lb(x) else (lo, x)
    v = min(la(hi), lb(hi)); o = (int(rho * N_) + 1, int(hi * N_) + 1); return (o if v > .002 and num1P(al, ah, pl, yl, yh, *o, K << 44) else None), v
def rngA(r2, r3, sm):
    """twin of Lean E1FLC.cutA: the ranges of rho2, rho3, s on the sub-box (units 2^-64), a little wider"""
    def lh(x, a, b): c0 = float(x.c[0].real); w = (float(np.abs(x.c.real[1:]).sum()) + x.er) * (1 + 1e-7) + 1e-13; return max(a, int((c0 - w) * S64) - 4), min(b, int((c0 + w) * S64) + 4)
    return lh(r2, CBX[0], CBX[1]) + lh(r3, CBX[2], CBX[3]) + lh(sm, SLO, SHI)
def Lhi(W): return [(3, 1), (2, 1), (10, 3), (1, 2), (4, -2), (5, -2), (6, 2), (7, 2), (8, 2), (9, 2), (W, -2), (12, 4), (11, 4)]
def sizeM(F, L, X, ql):
    """logarithm of a bound of (product L in polar form) times the powers X = [(i, m)], m > 0, by l1 norms (Lean: addE and cmag); None if the scale does not cancel"""
    if sum(m * F.cS[i] for i, m in L + X): return None
    ar, c, er, ei, lg, ex = F.prod(L); ex += sum(m * F.ex[i] for i, m in X)
    if ex: lg += ex * math.log(abs(ql[0])); c = c + ex * ql[1].c; er += abs(ex) * ql[1].er
    x = (float(np.abs(c.real).sum()) + er) * 1.015 + .005; return 999. if x >= 7.9 else lg + 8 * math.log(8 / (8 - x)) + sum(m * math.log(F.regs[i][1].mag() * 1.0001 + 1e-300) for i, m in X)
W19 = (.4, .25, .15, .1, .07, .05, .035, .025, .015, .01); WRAD = float(os.environ.get('WRAD', '.025'))
def radF(F, L):
    """sum of |m| times the error radius of the factors of L (every entry counted)"""
    return float(sum(abs(m) * (F.l[i][1].er + F.l[i][1].ei) / 2 for i, m in L))
def wset(x):
    """the reserves (logarithms) allowed at total radius x: Lean's radii lie about 1.5 percent of the radius above the twin's"""
    return [w for w in W19 if w >= .01 + WRAD * x] or [W19[0]]
def leaf19(F, ql, rng, nst, one):
    """mu = 19: rp = 2, then rp = 0, 1 (the leaf mu = 18 with the ranges of the sub-box), then rp = 3"""
    a0, a1, b0, b1, sl, sh = rng; N_ = P64_
    if not USE17 or not ql or a0 < 0 or b0 < 0 or sl <= 0 or not F.need((0, 10)): return None
    lo_, hi_, k2_ = N_ + a0 + b0, N_ + a1 + b1, a0 * N_ + b0 * N_ + a0 * b0; U = lambda z: int(math.exp(z) * S64) + 2
    def dat(p, thr, w): q = dict(NOT); q.update(p); return dict(QS=int(F.QS * S64) + 1, md=int(one), par=q, thr=thr, ops=(7,) * nst, mu=19, ratio=1.06, w=w)
    S_ = [sizeM(F, [(0, -6), (10, -3)], [(3, 3), (1, 2), (2, 1)], ql), sizeM(F, [(0, -5), (10, -3)], [(3, 3), (1, 2)], ql), sizeM(F, [(0, -1)], [(2, 1)], ql)]
    if None not in S_ and max(S_) < 200:
        cn = max(2 * N_, -(-(N_ * N_ + sl * sl) // sl))
        for w in wset(radF(F, [(0, -6), (10, -3)])):
            w1, w2, w3 = U(S_[0] + w), U(S_[1] + w), U(S_[2] + w); x0 = N_ + lo_ * N_ // w3
            if 16 * cn <= 19 * x0 and 64 * (x0 * N_ + cn * cn) <= 147 * x0 * x0 and 512 * N_ * N_ <= 343 * x0 * x0 and (w1 * N_ + w2 * hi_) * N_ ** 4 < k2_ ** 3: return dat(dict(k3=w1, k5=w2, rp=2, rm=x0, mp=w3, mm=cn), [0, 0, 0, 0, 0], None)
    if sl < 7 << 61 or not F.need((2,)): return None
    if any(sum(m * F.cS[i] for i, m in L) for L in (L3M, Lmu)): return None
    m, mi = flatK(F, negL_(Lmu), ql), flatK(F, list(Lmu), ql)
    if m[3] > 60 or mi[3] > 60: return None
    def nums(k3, k5, rm, mp): return lo_ * N_ // mp, -(-hi_ * k5 // N_), N_ * k2_ // mp ** 2, (N_ ** 6 // (rm * mp ** 3) if rm else 0), -(-k3 * k5 ** 3 // N_ ** 2)
    def out(rp, k3, k5, rm, mp, ep, n, w, mm=0, mg=0): al, ah, pl, yl, yh = n; return dat(dict(k3=k3, k5=k5, rp=rp, rm=rm, mp=mp, mm=mm, mg=mg, ep=ep, em=yl, eg=yh), [al, ah, w[2], w[0], w[1]], [[pl]])
    if not F.need((3,)): return None
    y1 = sizeM(F, L3M0, [(1, 2)], ql) + 6 * F.l[2][1].er * 1.03
    if y1 < 90:
        for w in wset(radF(F, L3M0)):
            a_ = (U(y1 + w), U(m[3] + w / 2), 0, U(mi[3] + w / 2)); n = nums(*a_); o = rule18(N_, n[0], n[1], n[2], n[3], n[4], None)
            if o: return out(0, *a_, 0, n, o)
    if not F.need((1,)): return None
    y, yi = flatD(F, L3M, ql), flatD(F, LYI, ql)
    if y[3] > 90 or yi[3] > 90: return None
    a, b = math.cos(y[0]), abs(math.sin(y[0])); nr = pnreal(y[0], y[1]) >= RATM
    for e1, e2, k1, k2 in ((1.2, .012, .03, .02), (1.1, .008, .015, .01), (1.05, .005, .008, .005), (1.03, .001, .004, .002)):
        e = y[1] * e1 + e2; num = a + abs(a) * e * e / 2 + b * e; dl, dh = b * (1 - e * e / 2) - abs(a) * e, b + abs(a) * e
        if e >= .98 or (num >= 0 and dl <= 0): continue
        K = num / dl if num >= 0 else num / dh; K += abs(K) * k1 + k2
        if K > 3e4: continue
        K = math.ceil(K * D20)
        for w in wset(radF(F, L3M)):
            a_ = (U(y[3] + w), U(m[3] + w / 2), U(yi[3] + w), U(mi[3] + w / 2)); n = nums(*a_); o = rule18(N_, n[0], n[1], n[2], n[3], n[4], K)
            if o: return out(0, *a_, K, n, o)
            if not nr: continue
            o = rule18(DW18, n[0], n[1], n[2], n[3], n[4], K, True)
            if not o: continue
            q1, v = rule18a(n[0], n[1], n[2], n[3], n[4], K)
            if q1: return out(1, *a_, K, n, o, *q1)
    if m[3] > 1.5 or any(sum(m_ * F.cS[i] for i, m_ in Lhi(W)) for W in (13, 14)) or not F.need(range(15)): return None
    if min(pnreal(*flatK(F, Lhi(W), ql)[:2]) for W in (13, 14)) < RATM: return None
    for w in wset(radF(F, L3M)):
        a_ = (U(y[3] + w), U(m[3] + w / 2), 0, U(mi[3] + w / 2)); n = nums(*a_); o = rule18(DW18, n[0], n[1], n[2], n[3], n[4], None)
        if o: return out(3, *a_, 0, n, o)
    return None
def leafT2(kd, C, r, box, lift, nst):
    """(leaf data, badness) of the thin tests on a sub-box: mu = 11 (fixed sizes at the labels w), else mu = 12 (free sizes or windows)"""
    sig = kd == 'B'; r2, r3, sm, Y, q = tmodels(kd, C, r, box, nst)
    if empty(r2, r3, sm, Y[0]): return dict(QS=0, md=0, par=NOT, thr=[0, 0, 0, 1, 1], ops=(7,) * nst, mu=8, ratio=9., w=None), 0.
    if lift < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
    F = LeafM('B' if sig else 'A', 1, r2, r3, sm); b = Box2K(sig, r2, r3, sm, Y, q, min(F.s1, 1.)); l17 = leaf19(FG(b.QS, b.F, True), klog(q), rngA(r2, r3, sm), nst, 0) if USE17 else None
    if l17: return l17, 0.
    if not b.ok:
        lS = leafS(kd, b, F, q, nst) if USE15 else None
        if lS: return lS, 0.
        q_ = [min(rl_(x[1]), 1e4) for x in list(b.F) + [(0, b.S)]]; return None, 1e3 + (50 * max(q_) if SLOPE[0] == 'max' else 10 * sum(min(v, 20.) for v in q_) if SLOPE[0] == 'sum' else 0.)
    w, bad = way1T(b, constT(r2, r3, sm, Y[0]), F.s0, min(F.s1, 1.))
    if not w and USE15:
        p3 = lab1Y(b, q)
        if p3:
            lw, bw = labW(b, F, q)
            if lw: p = dict(NOT); p.update(k3=p3[0], k5=p3[1], rm=p3[2], mp=p3[3], mm=p3[4], mg=p3[5], ep=p3[6]); return dict(QS=int(b.QS * S64) + 1, md=0, par=p, thr=list(lw[0]), ops=(7,) * nst, mu=15, ratio=1.06, w=lw[1]), 0.
            return None, min(bad, .3) + min(bw, 3.) * .3
    base = max(max(b.size(Lw1(*t)) for t in LW_) + math.log(384), max(b.size(Lw2(*t)) for t in LW_) + math.log(216)) + .05
    if base > 0 and (w or bad < 1.): lw, bw = labW(b, F, q); bad += bw
    elif base > 0: lw, bw = None, 1.; bad += 1. + min(base, 20.) * .1
    if not w or base > 0 and not lw: return None, bad
    j, th = w; tn = int(th * TDX * (1 - 1e-9)) if j != 5 else 1
    if tn < 1: return None, 1.
    p = dict(NOT)
    if base <= 0: p.update(k3=TDX); return dict(QS=int(b.QS * S64) + 1, md=0, par=p, thr=[0, 0, 0, j, tn], ops=(7,) * nst, mu=11, ratio=1.06, w=None), 0.
    p.update(k3=tn, k5=TDX, rp=j); return dict(QS=int(b.QS * S64) + 1, md=0, par=p, thr=list(lw[0]), ops=(7,) * nst, mu=12, ratio=1.06, w=lw[1]), 0.
rl_ = lambda x: (float(np.abs(x.c[1:]).sum()) + x.er + x.ei) / max(abs(x.c[0]), 1e-300)
def triesT(kd, C, r, box, l):
    """old leaf and thin leaf with 0, then 1, then 2 Newton steps, the cheapest first: (leaf, badness)"""
    best = 1e9
    for nst in range(NSTMAX + 1):
        try: o, _ = leafN(kd, C, r, box, l, nst)
        except Exception: o = None
        if o: return dict(o, ops=(7,) * nst), 0.
        try: lf, bad = leafT2(kd, C, r, box, l, nst)
        except Bad: lf, bad = None, 1e6
        if lf: return lf, 0.
        best = min(best, bad)
    return None, best
def lookT(kd, C, r, box, l, how='a'):
    """one quick test of a half for the choice of the axis: (closed, badness).  a: one Newton step; c: without and with one step, the better; b: the full test (as thin_v2)"""
    if how == 'b': o, bad = triesT(kd, C, r, box, l); return bool(o), bad
    best = None
    for nst in ((1, 0) if how == 'a' else (0, 1)):
        try: lf, bad = leafT2(kd, C, r, box, l, nst)
        except Bad: continue
        if lf: return True, 0.
        best = bad if best is None else min(best, bad)
        if how == 'a': break
    if best is not None: return False, best
    try: r2, r3, sm, Y, qm = tmodels(kd, C, r, box, 0); return False, 2000. + 100 * min(rl_(sm) + rl_(Y[0]) + rl_(Y[2]) + rl_(Y[3]) + rl_(Y[1]), 1e3)
    except Bad: return False, 1e6 + 1e3 * max(box[1])
def axisV(kd, C, r, box, l):
    """axis along which the number that decides varies most: the factor nearest to zero, else the worst size or phase"""
    for nst in (1, 0):
        try:
            sig = kd == 'B'; r2, r3, sm, Y, q = tmodels(kd, C, r, box, nst)
            if l < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
            F = LeafM('B' if sig else 'A', 1, r2, r3, sm); b = Box2K(sig, r2, r3, sm, Y, q, min(F.s1, 1.))
        except Bad: continue
        if not b.ok: q_ = [rl_(x[1]) for x in list(b.F) + [(0, b.S)]]; i = max(range(24), key=lambda i: q_[i]); return axis_of((list(b.F) + [(0, b.S)])[i][1].c / max(abs((list(b.F) + [(0, b.S)])[i][1].c[0]), 1e-300) * 1j, C)
        W = [(b.size(Lw1(*t)) + math.log(384), Lw1(*t)) for t in LW_] + [(b.size(Lw2(*t)) + math.log(216), Lw2(*t)) for t in LW_]; m = max(W, key=lambda a: a[0])
        if m[0] > -.05: p = b.prod(m[1]); return axis_of(1j * p[5].real if p else None, C)
        p = b.prod(Lb(13), 40); return axis_of(p[5] if p else None, C)
    return None
def growS(kd, C, r, box, l, how, mxl):
    """tree of halvings with one strategy: at every open box the axis whose two halves are the least bad (d: the axis along which the deciding number varies most)"""
    st = collections.Counter(); SLOPE[0] = {'a': 'max', 'b': 'none', 'c': 'sum', 'd': 'max'}[how]
    def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ HM[ax, sg].T, (c2, h2)
    def go(C, box, t, na):
        lf, bad = t
        if lf: st['leaves'] += 1; st['least'] = min(st['least'] or 9., lf['ratio']); return lf
        if st['open'] or sum(na) >= DMX or st['leaves'] >= mxl: st['open'] += 1; return None
        ax = None
        if how == 'd':
            ax = axisV(kd, C, r, box, l)
            if ax is not None and na[ax] >= KAX: ax = None
        if ax is None:
            best = None
            for a in range(3):
                if na[a] >= KAX: continue
                T = [lookT(kd, *half(C, box, a, sg)[:1], r, half(C, box, a, sg)[1], l, 'a' if how == 'd' else how) for sg in (-1, 1)]; v = (sum(not x[0] for x in T), max(x[1] for x in T), sum(x[1] for x in T)); st['tried'] += 2
                if best is None or v < best[0]: best = (v, a)
            if best is None: st['open'] += 1; return None
            ax = best[1]
        nb = tuple(v + (j == ax) for j, v in enumerate(na)); K = [half(C, box, ax, sg) for sg in (-1, 1)]; return [ax] + [go(k[0], k[1], triesT(kd, k[0], r, k[1], l), nb) for k in K]
    t = go(C, box, triesT(kd, C, r, box, l), (0, 0, 0)); return t, st
def scoreE(kd, C, r, box, l):
    """9 = closed; else the best ratio of all rules, below 0 the widths of the numbers"""
    best = -99.
    for nst in (0, 1):
        try: lf, s = leafR(kd, C, r, box, l, nst)
        except Exception: lf, s = None, -3.
        if lf: return 9.
        if s <= -.5:
            try: r2, r3, sm, Y, q = lmodels(kd, C, r, box, nst); s = -.5 - min(rl_(q) + rl_(sm) + sum(rl_(y) for y in Y), 80.) / 10
            except Exception: s = -9. - float(sum(box[1]))
        best = max(best, s)
        try: lt, _ = leafT2(kd, C, r, box, l, nst)
        except Exception: lt = None
        if lt: return 9.
    return best
def growE(kd, C, r, box, l, mxl):
    st = collections.Counter(); SLOPE[0] = 'sum'
    def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ HM[ax, sg].T, (c2, h2)
    def go(C, box, lf, na):
        if lf: st['leaves'] += 1; st['least'] = min(st['least'] or 9., lf['ratio']); return lf
        if st['open'] or sum(na) >= DMX or st['leaves'] >= mxl: st['open'] += 1; return None
        best = None
        for a in range(3):
            if na[a] >= KAX: continue
            T = [scoreE(kd, *half(C, box, a, sg)[:1], r, half(C, box, a, sg)[1], l) for sg in (-1, 1)]; st['tried'] += 2; v = (sum(x < 9. for x in T), -sum(min(x, 2.) for x in T), -min(T))
            if best is None or v < best[0]: best = (v, a)
        if best is None: st['open'] += 1; return None
        ax = best[1]; nb = tuple(v + (j == ax) for j, v in enumerate(na)); K = [half(C, box, ax, sg) for sg in (-1, 1)]; return [ax] + [go(k[0], k[1], triesT(kd, k[0], r, k[1], l)[0], nb) for k in K]
    t = go(C, box, triesT(kd, C, r, box, l)[0], (0, 0, 0)); return t, st
FREEH = float(os.environ.get('FREEH', '.34'))
def growO(kd, C, r, box, l, mxl):
    """tree of halvings without a measure of badness (maker11, 2026-12-24): the axis along which most halves close at once, a half outside of the cell counts as free, an axis halved more often than the others pays FREEH a step; if nothing closes, the axis halved least"""
    st = collections.Counter()
    def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ HM[ax, sg].T, (c2, h2)
    def full(C, box):
        if kd in 'AB': return triesT(kd, C, r, box, l)[0]
        for nst in range(NSTMAX + 1):
            try: lf, s = leafR(kd, C, r, box, l, nst)
            except Exception: lf = None
            if lf: return lf
        return None
    def go(C, box, lf, na):
        if lf: st['leaves'] += 1; st['least'] = min(st['least'] or 9., lf['ratio']); return lf
        if st['open'] or sum(na) >= DMX or st['leaves'] >= mxl: st['open'] += 1; return None
        best = None; mn = min(na)
        for a in sorted(range(3), key=lambda a: (na[a], a)):
            if na[a] >= KAX: continue
            K = [half(C, box, a, sg) for sg in (-1, 1)]; T = [full(*k) for k in K]; st['tried'] += 2; n = sum(x is None for x in T); e = sum(x is not None and x['mu'] == 8 for x in T)
            v = 0. if n == 0 else n - .5 * e + (0. if e else FREEH * (na[a] - mn))
            if best is None or v < best[0]: best = (v, a, K, T)
            if n == 0: break
        if best is None: st['open'] += 1; return None
        _, ax, K, T = best; nb = tuple(v + (j == ax) for j, v in enumerate(na)); return [ax] + [go(k[0], k[1], t, nb) for k, t in zip(K, T)]
    t = go(C, box, full(C, box), (0, 0, 0)); return t, st
def growT(kd, C, r, box, l):
    """the strategies one after the other, first with few leaves, the first complete tree counts"""
    last = None; tot = 0
    for mxl in (min(60, MAXL), MAXL):
        for how in os.environ.get('STRAT', 'acbd'):
            t, st = growO(kd, C, r, box, l, mxl) if how == 'o' else growE(kd, C, r, box, l, mxl) if how == 'e' else growS(kd, C, r, box, l, how, mxl); tot += st['tried']
            if not st['open']: st['how_' + how] = 1; st['tried'] = tot; return t, st
            last = (t, st)
        if mxl >= MAXL: break
    last[1]['tried'] = tot; return last

def one17(F, st, q, nst):
    """the leaf mu = 17 on the one-scale program"""
    try: QS, R, regs, F1 = st; n0, n1, O = F.P['n0'], F.P['n1'], F.P['outs']; regs = list(regs); ksteps(R, F.P['steps'][n0 + n1:], regs); return leaf19(FG(QS, [regs[j] for j in O], False), klog(q), rngA(F.r2, F.r3, F.s), nst, 1)
    except Bad: return None
def leafR(kd, C, r, box, lift, nst):
    """emit_lc's leafN with the best ratio of all rules as a measure: (leaf, score); a leaf closes at score >= RAT"""
    k, sg = NMK[kd]
    try: r2, r3, sm, Y, q = lmodels(kd, C, r, box, nst)
    except Bad: return None, -1.
    if empty(r2, r3, sm, Y[0]): return dict(QS=0, md=0, par=NOT, thr=[0, 0, 0, 1, 1], ops=(7,) * nst, mu=8, ratio=9., w=None), 9.
    if lift < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
    g = Y[1]; F = LeafM(k, sg, r2, r3, sm); sc = 0.
    try: st = F.first(Y, q)
    except Bad: return None, -.5
    QS = int(st[0] * S64) + 1; mt = list(thr(F.sl64, -20.)[0])
    def dat(md, par, th, mu, x, w=None): return dict(QS=QS, md=md, par=par, thr=list(th), ops=(7,) * nst, mu=mu, ratio=min(x, 9.), w=w)
    m = F.mass(st, q * g, g)
    if m and m[1] >= RAT: return (dat(1, NOT, mt, 0, m[1]) if m[0] == 0 else dat(0, NOT, mt, m[0], m[1])), m[1]
    if m: sc = m[1]
    if USE17:
        o7 = one17(F, st, q, nst)
        if o7: return o7, 9.
    try: b, th, x, c, W = fullw(F, st, g, q)
    except Bad: return None, sc * .5
    if x >= RAT: return dat(0, b, th, 0, x, W), x
    if c is not None and x == .01: a = np.abs(c); return None, max(sc * .5, .01) / (1. + float(a[1:].sum()) / max(float(a[0]), 1e-300))
    sc = max(sc, x)
    if USEM:
        try: b, th, x, c, W = fullm(F, st, g, q)
        except Bad: x = 0.
        if x >= RAT: return dat(0, b, th, MUY[0], x, W), x
        sc = max(sc, x)
    b, th, x, c = full9(F, st, g)
    if x >= RAT: return dat(0, b, th, 9, x), x
    return None, max(sc, x)
def growR(kd, C, r, box, l, mxl):
    st = collections.Counter()
    def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ HM[ax, sg].T, (c2, h2)
    def full(C, box):
        for nst in range(NSTMAX + 1):
            try: lf, s = leafR(kd, C, r, box, l, nst)
            except Exception: lf = None
            if lf: return lf
        return None
    def look(C, box):
        o = -9.
        for nst in (0, 1):
            try: lf, s = leafR(kd, C, r, box, l, nst)
            except Exception: lf, s = None, -2.
            if lf: return 9.
            o = max(o, s)
        return o
    def go(C, box, lf, na):
        if lf: st['leaves'] += 1; st['least'] = min(st['least'] or 9., lf['ratio']); return lf
        if st['open'] or sum(na) >= DMX or st['leaves'] >= mxl: st['open'] += 1; return None
        best = None
        for a in range(3):
            if na[a] >= KAX: continue
            T = [look(*half(C, box, a, sg)) for sg in (-1, 1)]; st['tried'] += 2; v = (sum(x < 9. for x in T), -min(T), -sum(min(x, 2.) for x in T))
            if best is None or v < best[0]: best = (v, a)
        if best is None: st['open'] += 1; return None
        ax = best[1]; nb = tuple(v + (j == ax) for j, v in enumerate(na)); K = [half(C, box, ax, sg) for sg in (-1, 1)]; return [ax] + [go(k[0], k[1], full(*k), nb) for k in K]
    t = go(C, box, full(C, box), (0, 0, 0)); return t, st
def growCD(kd, C, r, box, l):
    """old way, then the look-ahead with few and with many leaves"""
    if os.environ.get('SKIPL') != '1':
        t, st = growL(kd, C, r, box, l)
        if not st['open']: return t, st
    for mxl in (min(60, MAXL), MAXL):
        if 'o' in os.environ.get('STRAT', 'o'):
            t, st = growO(kd, C, r, box, l, mxl)
            if not st['open']: st['how_o'] = 1; return t, st
            if os.environ.get('ONLYO') == '1': continue
        t, st = growR(kd, C, r, box, l, mxl)
        if not st['open'] or mxl >= MAXL: return t, st
    return t, st
