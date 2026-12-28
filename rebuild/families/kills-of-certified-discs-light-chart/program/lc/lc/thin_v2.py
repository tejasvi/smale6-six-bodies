"""maker11 h84/lc/thin_v2.py (2026-12-24; = thin_v1 with the constant C as Lean E1FLC.okTC counts it, exact zero of the power of q in the ways 0 .. 4, leaf data for E1FLC.boxT2, growing of trees growT): maker12's thin leaf (FE1THIN.run4: two exact scales q and S = E / F, seven ways at label 1) in the LIGHT CHART, float twin with the error rules of the Lean kit (kitm_v5, kitrun_v1).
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
    if not b.ok: return None, 1e3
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
def leafT2(kd, C, r, box, lift, nst):
    """(leaf data, badness) of the thin test on a sub-box"""
    sig = kd == 'B'; r2, r3, sm, Y, q = tmodels(kd, C, r, box, nst)
    if empty(r2, r3, sm, Y[0]): return dict(QS=0, md=0, par=NOT, thr=[0, 0, 0, 1, 1], ops=(), mu=8, ratio=9., w=None), 0.
    if lift < 0: Y[4], Y[5], Y[6] = -Y[4], -Y[5], -Y[6]
    F = LeafM('B' if sig else 'A', 1, r2, r3, sm); b = Box2K(sig, r2, r3, sm, Y, q, min(F.s1, 1.)); w, bad = test4T(b, constT(r2, r3, sm, Y[0]), F.s0, min(F.s1, 1.))
    if not w: return None, bad
    j, th = w; tn = int(th * TDX * (1 - 1e-9)) if j != 5 else 1
    if tn < 1: return None, 1.
    p = dict(NOT); p.update(k3=TDX); return dict(QS=int(b.QS * S64) + 1, md=0, par=p, thr=[0, 0, 0, j, tn], ops=(7,) * nst, mu=11, ratio=1.06, w=None), 0.
rl_ = lambda x: (float(np.abs(x.c[1:]).sum()) + x.er + x.ei) / max(abs(x.c[0]), 1e-300)
def triesT(kd, C, r, box, l):
    """old leaf, then the thin one with 0 .. NSTMAX steps: (leaf, badness)"""
    best = 1e9
    try: o, _ = leafL(kd, C, r, box, l)
    except Exception: o = None
    if o: return o, 0.
    for nst in range(NSTMAX + 1):
        try: lf, bad = leafT2(kd, C, r, box, l, nst)
        except Bad:
            lf, bad = None, 1e6
            if nst == 0:
                try: r2, r3, sm, Y, qm = tmodels(kd, C, r, box, 0); bad = 2000. + 100 * min(rl_(sm) + rl_(Y[0]) + rl_(Y[2]) + rl_(Y[3]) + rl_(Y[1]), 1e3)
                except Bad: bad = 1e6 + 1e3 * max(box[1])
        if lf: return lf, 0.
        best = min(best, bad)
    return None, best
def growT(kd, C, r, box, l):
    """tree of halvings: at every open box the axis whose two halves are the least bad"""
    st = collections.Counter()
    def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ HM[ax, sg].T, (c2, h2)
    def go(C, box, t, na):
        lf, bad = t
        if lf: st['leaves'] += 1; st['least'] = min(st['least'] or 9., lf['ratio']); return lf
        if st['open'] or sum(na) >= DMX or st['leaves'] >= MAXL: st['open'] += 1; return None
        best = None
        for ax in range(3):
            if na[ax] >= KAX: continue
            K = [half(C, box, ax, sg) for sg in (-1, 1)]; T = [triesT(kd, *k[:1], r, k[1], l) for k in K]; v = (sum(not x[0] for x in T), max(x[1] for x in T), sum(x[1] for x in T)); st['tried'] += 2
            if best is None or v < best[0]: best = (v, ax, K, T)
        if best is None: st['open'] += 1; return None
        _, ax, K, T = best; nb = tuple(v + (j == ax) for j, v in enumerate(na)); return [ax] + [go(k[0], k[1], x, nb) for k, x in zip(K, T)]
    t = go(C, box, triesT(kd, C, r, box, l), (0, 0, 0)); return t, st
