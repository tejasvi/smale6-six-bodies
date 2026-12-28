#!/usr/bin/env python3
"""emit_lp_v15c.py (= v14c over maker11's emit_lc_v40.py (lightkit v12, then), which cures three more faults of the search: sizes beyond e^60, the leaf mu = 9 with k5 = 0, the leaf mu = 16; v14c = v13c with maker03's cure of then: klog rounds the centre of a factor to 24 bits as Lean's khint does; before, phases near 1e-6 passed here and came back FALSE; v13c = v12c with one more leaf, e: as d, but every number z of the sub-box is written as alpha + beta SIG + gamma x2 (hints), the rest in the errors: SIG = D^2 is known in the variables of the leaf, so the place counts to second order only; CBLP.LeafP9, treeP9, theorem CBLP.killP_of9; maker05, 2026-12-25; v12c = v10c with one more leaf, d: THE ROOT D OF SIG ITSELF AS THE VARIABLE OF THE MODELS, the place in the sub-box in the errors: one test for all values of D, where the grids needed up to 1,000; CBLP.LeafP8, treeP8, theorem CBLP.killP_of8; no grids any more; the constant part of a sub-box once; maker05, 2026-12-25; v10c = v9c, which went through all four kinds with up to 3,260 tests each even when one had closed: the first kind that closes both lifts counts, the second lift is not searched when the first is open, from cap 100 on only the two best kinds, env TCERT = seconds a certificate; v9c = v8c over maker11's version 36 and with its way to choose the side of a halving, growPO: CAPS entries with an o, e.g. 1,8,64,o60,o1500; v8c = v7c over emit_lc_c35.py: errors of a repeated factor added as Lean adds them in ALL leaves (prod2_); v7c = v6c over maker11's version 34, one more leaf mu = 19; CBLP.LeafP6, treeP6, theorem CBLP.killP_of6; v6c = v5c over maker11's version 33, one more leaf mu = 18; CBLP.LeafP5, treeP5, theorem CBLP.killP_of5; v5c = v4c over emit_lc_v36.py: the errors of a factor that stands twice are added as Lean adds them; v4c over emit_lc_v30.py, one more leaf mu = 17; = v3c = v2c over maker11's version 21: a leaf may also be mu = 13 or mu = 14, label 1 by the sharp sizes of the mass ratios or by masses and energy with a threshold; CBLP.LeafP4, treeP4, theorem CBLP.killP_of4; = v1 with one more leaf: a grid of squares over the place where the two solutions meet, CBLP.LeafP2, treeP2, theorem CBLP.killP_of2; env GRD, GMX) OUTDIR PKG CELLFILE PER PAIRTEXT.lean.. (maker05, 2026-12-24; input 3, light cells): KILLS OF THE PAIR CERTIFICATES OF THE LIGHT CHART (maker01's modules GCPL.* with `pair i, j`), Lean leaf CBLP.LeafP1 (treeP), theorem CBLP.killP_of.
A pair certificate holds twelve numbers a2, rho3, M (5), V (4, V_vi = 1), SIG; its two solutions are M + d V, d^2 = SIG.  On a sub-box: a root model of SIG (or of -SIG, turned by i) near a polynomial of degree <= 3 of the sub-box, one test for each root; where SIG has no root model, a ball that holds both roots and one test.
The five plain numbers of a solution go through a kind (C, D2, D1, both signs; the one that closes with the smallest tree) into maker11's ten models and tests (functions of emit_lc_v7.py, taken over by exec; no Newton steps).  LIFTS = file of wanted `text prefix p|m` lines; env as there."""
import os, sys, json
_D = os.path.dirname(os.path.abspath(__file__)) + '/'; _t = open(_D + 'emit_lc_v40.py').read(); exec(compile(_t[:_t.index("if __name__ == '__main__':")], _D + 'emit_lc_v40.py', 'exec'))
KLQ_ = float(os.environ.get('QLIM', '.72'))
# klogh_v1.py (maker03, then): klog with the rounding of the centre as Lean's R0SC.Box.khint does it (the inverse of the centre with 24 bits): the constant (1 / hint) and the remainder of the logarithm, whose constant term is the rounding error.
# Until now the twin took the exact centre: phases of size 1e-6 (kind D2m of the far cells near s = 1, label 1 by the mass ratio) passed here and failed in the kernel (72 of 100 modules of lot 106).
def khint_(z):
    a, b = int(z.real * 2 ** 128) if abs(z.real) < 1e300 else 0, int(z.imag * 2 ** 128); n = a * a + b * b; k = max(max(abs(a), abs(b)).bit_length() - 1 + 24 - 128, 0)
    return a * 2 ** (128 + k) // n, -b * 2 ** (128 + k) // n, k
def klog(x):
    """(1 / hint, model of log(x * hint)) or None"""
    a = complex(x.c[0])
    if a == 0: return None
    kr, ki, k = khint_(a)
    if kr == 0 and ki == 0: return None
    kap = complex(kr, ki) / 2 ** k; g = kscale(x, kap) - kone(1.); q = g.mag()
    if not q < KLQ_: return None
    e = q ** 6 / (6 * (1 - q)); h = kone(.2)
    for z in (-.25, 1 / 3., -.5, 1.): h = h * g + kone(z)
    h = h * g; return 1 / kap, KM(h.c, h.er + e, h.ei + e)
PIV = {int(k): ([tuple(x) for x in v[0]], v[1]) for k, v in json.load(open(LC + 'progsiv.json')).items()}; KDS = ['Cp', 'Cm', 'D2p', 'D2m', 'D1p', 'D1m']; CURZ = [None]; lmodels0 = lmodels
GRD = [int(x) for x in os.environ.get("GRD", "2,3,4").split(",") if x]; GMX = float(os.environ.get("GMX", ".2"))      # not used any more
LFD = int(os.environ.get("LFD", "1")); LFE = int(os.environ.get("LFE", "1"))      # the leaves d, e
i0_, i1_, i2_ = IX[(1, 0, 0)], IX[(0, 1, 0)], IX[(0, 0, 1)]; rI = lambda z: (int(round(z.real * S64)), int(round(z.imag * S64)))
def trK(X, S, T):
    """Lean's trC: the model X of the sub-box in the variables of the leaf; T = D^2 there, S = SIG in the sub-box; the hints alpha, beta, gamma in units 2^-64"""
    a0, a1, a2 = S.c[i0_], S.c[i1_], S.c[i2_]; den = abs(a0) ** 2 + abs(a1) ** 2; b = (X.c[i0_] * a0.conjugate() + X.c[i1_] * a1.conjugate()) / den if den > 1e-300 else 0j
    if abs(b) > 2. ** 40: b = 0j
    al, be, ga = rI(X.c[0] - b * S.c[0]), rI(b), rI(X.c[i2_] - b * a2); al_, be_, ga_ = (complex(*v) / S64 for v in (al, be, ga)); g = np.zeros(N, complex); g[0] = al_; g[i2_] = ga_; G_ = KM(g); E = X - (G_ + kone(be_) * S); Y = G_ + kone(be_) * T
    return KM(Y.c, Y.er + float(np.abs(E.c.real).sum()) + E.er + 1e-18, Y.ei + float(np.abs(E.c.imag).sum()) + E.ei + 1e-18), al + be + ga
def certsP(f):
    t = open(f).read(); mod = re.search(r'^namespace (\S+)$', t, re.M).group(1); o = []; lit = lambda s: ast.literal_eval(s)
    for m in re.finditer(r'^/-! pair (\d+), (\d+) \(sign ([+-]\d)\), V_(\d) = 1, box [^\n]*\n(?:noncomputable )?def (c\d+)_pc', t, re.M):
        c = m.group(5); g = {k: lit(re.search(r'^(?:noncomputable )?def %s_%s : [^:]*:= (.*)$' % (c, k), t, re.M).group(1)) for k in ('pc', 'h', 'x0', 'y0', 'rR', 'rI')}; ck = re.search(r'^theorem %s_ok : \(checkE K(\d+) K(\d+) K(\d+) K(\d+) K\d+_lok K\d+_lok 3 12 GCPP.progIV(\d)' % c, t, re.M); assert int(ck.group(5)) == int(m.group(4))
        o.append(dict(mod=mod, c=c, vi=int(m.group(4)), root=int(m.group(1)), part=int(m.group(2)), sg=int(m.group(3)), gR=int(ck.group(1)), gM=int(ck.group(2)), cd=int(ck.group(3)), yd=int(ck.group(4)), **g))
    return o
def polysP(q):
    n = max(q['cd'], q['yd'], q['gR'], q['gM']) + 1; Ks = kits(n); PG, OU = PIV[q['vi']]; X, Y = CC.newton(Ks, 3, 12, q['cd'], q['yd'], [int(v) for v in q['pc']], [int(v) for v in q['h']], [tuple(x) for x in q['x0']], [[tuple(y) for y in r] for r in q['y0']], [tuple(t) for t in PG], list(OU)); K = Ks[q['cd']]
    assert all(x[0].e == 0 and x[1].e == 0 for x in X); return [(T4.digits(K, x[0]), T4.digits(K, x[1])) for x in X]
def startP(d, Y):
    n = len(Y); C = np.zeros((n, len(M6)), complex); r = np.zeros(n)
    for i, (a, b, rr) in enumerate(Y):
        for m, v in dict(a).items(): C[i, I6[tuple(m)]] += int(v) / S64
        for m, v in dict(b).items(): C[i, I6[tuple(m)]] += 1j * int(v) / S64
        r[i] = int(rr) / S64
    rr = np.stack([r + np.abs(C[:, HI].real).sum(1), r + np.abs(C[:, HI].imag).sum(1)], 1); C[:, HI] = 0.; return C, rr, ([int(x) / S64 for x in d['pc']], [int(x) / S64 for x in d['h']])
def kmsP(C, r):
    o = []
    for i in range(len(C)): c = np.zeros(N, complex); c[MB] = C[i, MA]; o.append(KM(c, r[i][0], r[i][1]))
    return o
def flat(x):
    """Lean's flC: a constant as polynomial, the rest in the errors"""
    c = np.zeros(N, complex); c[0] = x.c[0]; d = x.c[1:]; return KM(c, x.er + float(np.abs(d.real).sum()) + 1e-18, x.ei + float(np.abs(d.imag).sum()) + 1e-18)
FLT = [None]; TCH = [None]; LCH = [None]; LeafM_ = LeafM
def LeafM(k, sg, r2, r3, sm):
    """the constant part of a sub-box once for all squares"""
    c = LCH[0]
    if c is None or c[0] != (k, sg) or c[1] is not r2 or c[2] is not r3 or c[3] is not sm: c = LCH[0] = ((k, sg), r2, r3, sm, LeafM_(k, sg, r2, r3, sm))
    return c[4]
def tenm(kd, C, r, box, nst=0):
    """the ten models from the seven in CURZ (text of lmodels); what does not depend on the five plain numbers once a sub-box"""
    Z = CURZ[0]; h = TCH[0]
    if h is None or h[0] is not Z[0] or h[1] is not Z[1] or h[2] is not box:
        pc, hh = box; p = klin(pc[0], hh[0], 0) + klin(pc[1], hh[1], 1).mI(); nu = klin(pc[2], hh[2], 2)
        if FLT[0]: p, nu = FLT[0]
        p2 = p * p; K1 = kone(1.) + p2; K2 = kone(1.) - p2; i2 = K2.inv(); W = kscale(Z[0] * K1, .5); I = W.inv(); B = -((Z[0] * K1) * i2)
        r3 = reK(Z[1]); Am = Z[0] * (r3 * (nu * K2 - K1)); t = reK(((Am + K2) * (K2 - Am).inv()).mI()); S = kone((S0_ + S1_) / 2); S.er = (S1_ - S0_) / 2
        for _ in range(3): S = reK(rcubK(S, t))
        q = p * I; h = TCH[0] = (Z[0], Z[1], box, reK(nu * r3), r3, S, q, q * q, W * W, B, I)
    _, _, _, r2, r3, S, q, q2, w2, B, I = h; k = NMK[kd][0]; y2 = Z[0] * Z[2]; y2 = w2 * y2 if k == 'C' else y2; y3 = B * Z[3]; y3 = w2 * y3 if k == 'D2' else w2 * (Z[0] * y3) if k == 'D1' else y3
    y4 = Z[4] * I if k == 'C' else Z[4]; y5 = Z[5] * I if k == 'D2' else Z[5]; y6 = Z[6] * I * I if k == 'D1' else Z[6] * I
    return r2, r3, S, [Z[0], q2, y2, y3, y4, y5, y6], q
lmodels = tenm
def leafQ(kd, box, lift):
    try: return leafN(kd, None, None, box, lift, 0)
    except Bad: return None, None
def rootP(S):
    """(turned, digits re, digits im, model of a root of S) or None: Lean rtT"""
    b = None
    for e, x in ((False, S), (True, -S)):
        z0 = np.sqrt(x.c[0] + 0j); z0 = z0 if z0.real >= 0 else -z0
        if abs(z0) < 1e-12 or float(np.abs(x.c[1:]).sum()) > .8 * abs(x.c[0]): continue
        try:
            q, _ = root(TM(x.c), 2, z0); D = [(m, int(round(q.c[i].real * S64)), int(round(q.c[i].imag * S64))) for m, i in sorted(IX.items(), key=lambda t: t[1]) if sum(m) <= 3]; c = np.zeros(N, complex)
            for m, a, b_ in D: c[IX[m]] = (a + 1j * b_) / S64
            R = kroot(x, c)
        except (Bad, ZeroDivisionError, FloatingPointError): continue
        lo = 2 * c[0].real - float(np.abs(c.real).sum())
        if b is None or lo > b[0]: b = (lo, e, [(m, a) for m, a, _ in D if a], [(m, a) for m, _, a in D if a], R.mI() if e else R)
    return b and b[1:]
def zP(kd, p, ip2, m0, m1, U):
    k, sg = NMK[kd]; sT = kone(float(sg)); return [m0, m1, (U[0] - sT) * ip2 if k == 'C' else U[0], (U[1] - sT) * ip2 if k == 'D2' else (U[1] - sT * U[0]) * ip2 if k == 'D1' else U[1], p * U[2] if k == 'C' else U[2], p * U[3] if k == 'D2' else U[3], (p * p) * U[4] if k == 'D1' else p * U[4]]
def leafP(kd, vi, C, r, box, lift):
    M = kmsP(C, r); pc, h = box; p = klin(pc[0], h[0], 0) + klin(pc[1], h[1], 1).mI(); ip2 = (p * p).inv(); V = lambda i: kone(1.) if i == vi else M[7 + i] if i < vi else M[6 + i]
    def tst(D): U = [M[2 + i] + V(i) * D for i in range(5)]; CURZ[0] = zP(kd, p, ip2, M[0], M[1], U); return leafQ(kd, box, lift)
    S = M[11]; rt = rootP(S); ax = None; mg = S.mag(); rb = int(math.sqrt(mg * 1.0002) * S64) + 2
    if rt:
        o = []
        for D in (rt[3], -rt[3]):
            x, c = tst(D)
            if x is None: ax = c; break
            o.append(x)
        if len(o) == 2: return dict(m='r', e=rt[0], q1=rt[1], q2=rt[2], s=o, ratio=min(x['ratio'] for x in o)), None
    if not rt or rb / S64 < .02:
        z = np.zeros(N, complex); x, c = tst(KM(z, rb / S64, rb / S64))
        if x is not None: return dict(m="b", r=rb, s=[x], ratio=x["ratio"]), None
    c = np.zeros(N, complex); c[i0_] = rb / S64; c[i1_] = 1j * rb / S64; D = KM(c); nu = klin(pc[2], h[2], 2)
    for lf in ("d" * LFD + "e" * LFE):
        try:
            if lf == "d": hs = None; pf = flat(p); FLT[0] = (pf, flat(nu)); F_ = [flat(x) for x in M[:11]]
            else: T = D * D; W = [trK(x, S, T) for x in M[:11] + [p]]; F_ = [w[0] for w in W[:11]]; pf = W[11][0]; hs = [w[1] for w in W]; FLT[0] = (pf, nu)
            i2 = (pf * pf).inv(); G = lambda i: kone(1.) if i == vi else F_[7 + i] if i < vi else F_[6 + i]; U = [F_[2 + i] + G(i) * D for i in range(5)]; CURZ[0] = zP(kd, pf, i2, F_[0], F_[1], U); x, _ = leafQ(kd, box, lift)
        except Bad: x = None
        finally: FLT[0] = None
        if x is not None: return dict(m=lf, r=rb, s=[x], h=hs, ratio=x["ratio"]), None
    return None, ax if rt else 1j * np.abs(S.c)
def growP(kd, vi, C, r, box, l, cap):
    st = collections.Counter()
    def go(C, box, k, na=(0, 0, 0)):
        st['tried'] += 1
        if st['open'] or st['tried'] > 3 * cap or st['leaves'] >= cap: st['open'] += 1; return None
        try: o, c = leafP(kd, vi, C, r, box, l)
        except Exception as ex:
            o, c = None, None; st[type(ex).__name__] += 1
            if os.environ.get('TRACE') and st[type(ex).__name__] == 1: import traceback; traceback.print_exc()
        if o: st['leaves'] += 1; st['least'] = min(st['least'] or 9., o['ratio']); return o
        if k >= DMX: st['open'] += 1; return None
        ax = axis_of(c, C)
        if na[ax] >= KAX: ax = min(range(3), key=lambda j: na[j])
        if na[ax] >= KAX: st['open'] += 1; return None
        nb = tuple(v + (j == ax) for j, v in enumerate(na)); q = []
        for sg_ in (-1, 1): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg_ * h2[ax]; q.append(go(C @ HM[ax, sg_].T, (c2, h2), k + 1, nb))
        return [ax] + q
    t = go(C, box, 0); return t, st
def growPO(kd, vi, C, r, box, l, cap):
    """maker11's growO (thin_v24.py) for pairs: the axis along which most halves close at once, a half outside of the cell counts as free, an axis halved more often than the others pays FREEH a step"""
    st = collections.Counter()
    def half(C, box, ax, sg): c2, h2 = list(box[0]), list(box[1]); h2[ax] /= 2; c2[ax] += sg * h2[ax]; return C @ HM[ax, sg].T, (c2, h2)
    def full(C, box):
        st['tried'] += 1
        try: return leafP(kd, vi, C, r, box, l)[0]
        except Exception as ex: st[type(ex).__name__] += 1; return None
    def go(C, box, lf, na):
        if lf: st['leaves'] += 1; st['least'] = min(st['least'] or 9., lf['ratio']); return lf
        if st['open'] or sum(na) >= DMX or st['leaves'] >= cap or st['tried'] > 8 * cap + 60: st['open'] += 1; return None
        best = None; mn = min(na)
        for a in sorted(range(3), key=lambda a: (na[a], a)):
            if na[a] >= KAX: continue
            K = [half(C, box, a, sg) for sg in (-1, 1)]; T = [full(*k) for k in K]; n = sum(x is None for x in T); e = sum(x is not None and all(y['mu'] == 8 for y in x['s']) for x in T); v = 0. if n == 0 else n - .5 * e + (0. if e else FREEH * (na[a] - mn))
            if best is None or v < best[0]: best = (v, a, K, T)
            if n == 0: break
        if best is None: st['open'] += 1; return None
        _, ax, K, T = best; nb = tuple(v + (j == ax) for j, v in enumerate(na)); return [ax] + [go(k[0], k[1], x, nb) for k, x in zip(K, T)]
    t = go(C, box, full(C, box), (0, 0, 0)); return t, st
def digl(D): return '[' + ', '.join('((%d, %d, %d), %s)' % (m + (z_(v),)) for m, v in D) + ']'
def lfP(t):
    if t["m"] == "e": return ".e %d [%s] %s" % (t["r"], ", ".join("⟨%s⟩" % ", ".join(map(z_, h)) for h in t["h"]), swt(t["s"][0]))
    if t["m"] == "d": return ".o (.d %d %s)" % (t["r"], swt(t["s"][0]))
    return ".o (.o (.o (.b %d %s)))" % (t["r"], swt(t["s"][0])) if t["m"] == "b" else ".o (.o (.o (.r %s %s %s %s %s)))" % ("true" if t["e"] else "false", digl(t["q1"]), digl(t["q2"]), swt(t["s"][0]), swt(t["s"][1]))
def treeTP(t): return '.lf (%s)' % lfP(t) if isinstance(t, dict) else '.nd %d (%s) (%s)' % (t[0], treeTP(t[1]), treeTP(t[2]))
def costP(t): return (.3 if t['m'] != 'e' else 1.) + sum(costL(x) for x in t['s']) if isinstance(t, dict) else costP(t[1]) + costP(t[2])
def piecesP(t, r, l, b, lk, vi):
    B, k = [], [0]; T_ = 'lfP9 %s_d %s %d %s_pd cb %s' % (r, lk, vi, r, b)
    def go(t, s):
        if isinstance(t, dict) or costP(t) <= PC:
            n = k[0]; k[0] += 1; B.append('def %s_t%s%d : Tr CBLP.PL4 := %s' % (r, l, n, treeTP(t))); B.append('kchk %s_%s%d : genB (%s) %s_t%s%d %s' % (r, l, n, T_, r, l, n, s)); return '%s_t%s%d' % (r, l, n), '%s_%s%d' % (r, l, n)
        a, p = go(t[1], '(S3.L %s %d)' % (s, t[0])); c, q = go(t[2], '(S3.R %s %d)' % (s, t[0])); return '(.nd %d %s %s)' % (t[0], a, c), '(nd_ok %s %s)' % (p, q)
    a, p = go(t, 'S3.root'); return B + ['def %s_t%s : Tr CBLP.PL4 := %s' % (r, l, a), 'kjoin %s_%s : treeP9 %s_d %s %d %s_pd cb %s %s_t%s := treeP9_of (t := %s_t%s) %s_h (show genB (%s) %s_t%s S3.root = true from %s)' % (r, l, r, lk, vi, r, b, r, l, r, l, r, T_, r, l, p)]
def order(C):
    """the kinds, nearest first: E = +-1, F = +-1, F = +-E at the centre"""
    E, F = C[2, 0], C[3, 0]; return [k for _, k in sorted([(abs(E - 1), 'Cp'), (abs(E + 1), 'Cm'), (abs(F - 1), 'D2p'), (abs(F + 1), 'D2m'), (abs(F - E), 'D1p'), (abs(F + E), 'D1m')])]
if __name__ == '__main__':
    TCERT = float(os.environ.get('TCERT', '120')); EX, EVERY = [], os.environ.get('EVERY_STATE')      # EVERY_STATE: every state of the search of a certificate as a file of its own (a clock had stopped some searches)
    LSET = set(open(ONLYL).read().split('\n')) if ONLYL else (); t0 = time.time(); LEFT, keep, H, CO, KU, MD_ = [], [], collections.Counter(), 0., collections.Counter(), collections.Counter()
    def modes(t): return collections.Counter([t['m']]) if isinstance(t, dict) else modes(t[1]) + modes(t[2])
    for f in FILES:
        for q in certsP(f):
            w = [not ONLYL or '%s %s %s' % (q['mod'].split('.')[-1], q['c'], l) in LSET for l in 'pm']
            if not any(w): continue
            P = polysP(q); E = [G1.entry(P[j], int(q['rR'][j]), int(q['rI'][j])) for j in range(12)]; C, r, box = startP(q, E); best = None; SC_ = {}; tc_ = time.time()
            for cs in os.environ.get("CAPS", "1,8,%d" % MAXL).split(","):
                cap = int(cs.lstrip('o')); gf = growPO if cs[0] == 'o' else growP
                KO = order(C)[:6 if cap == 1 else 4] if cap < 100 else [y[2] for y in sorted((SC_.get(x, 9), i, x) for i, x in enumerate(order(C)[:4]))][:2]
                for kd in KO:
                    if time.time() - tc_ > TCERT: break
                    T = []
                    for l in (1, -1):
                        if cap > 1 and T and T[0] is None: T.append(None); continue
                        t, st = gf(kd, q['vi'], C, r, box, l, cap); T.append(None if st['open'] else (t, st['leaves'], st['least'], costP(t)))
                    sc = (sum(x is None for x in T), sum(x[3] for x in T if x))
                    if best is None or sc < best[0]:
                        best = (sc, kd, T, st)
                        if EVERY and any(T): EX.append((q, E, C, r, box, kd, T))
                    SC_[kd] = sc[0] - .001 * st['leaves']
                    if best[0][0] == 0 and cap > 1: break
                    if best[0][0] == 0 and cap == 1 and min(x[2] for x in best[2]) > 1.5: break
                if best[0][0] == 0: break
            _, kd, T, st = best; KU[kd] += 1
            for l, t in zip('pm', T):
                if t: H[t[1]] += 1; CO += t[3]; MD_ += modes(t[0])
                else: LEFT.append((q['mod'], q['c'], q['root'], q['part'], kd, l, 'box %s' % ' '.join('%.6f' % x for x in box[0] + box[1]), 'SIG %.3e' % abs(C[11, 0]), ' '.join('%s:%s' % (k, v) for k, v in st.items())))
            if any(T): keep.append((q, E, C, r, box, kd, T))
    nm = os.path.basename(FILES[0])[:-5]; print(nm, 'certificates', len(keep), 'lifts closed', sum(H.values()), 'left', len(LEFT), 'by leaves', dict(sorted(H.items())), 'cost %.0f' % CO, 'kinds', dict(KU), 'modes', dict(MD_), 'secs %.0f' % (time.time() - t0), flush=True)
    if os.environ.get('SHOW'): print('\n'.join(map(str, LEFT[:int(os.environ['SHOW'])])))
    os.makedirs(LOUT + '/' + LPK, exist_ok=True); open('%s/%s.left.tsv' % (LOUT, nm), 'w').write(''.join('\t'.join(map(str, x)) + '\n' for x in LEFT))
    if not ONLY:
        G, cur, k = [], [], 0.
        for x in keep:
            n = sum(t[3] for t in x[6] if t)
            if cur and k + n > LPER: G.append(cur); cur, k = [], 0.
            cur.append(x); k += n
        if cur: G.append(cur)
        G += [[x] for x in EX]
        for n, grp in enumerate(G):
            NM_ = '%s_%s%d' % (nm, os.environ.get('SUF', ''), n); B, info = [], []
            for q, E, C, r, box, kd, T in grp:
                c = q['c']; M = kmsP(C, r); CURZ[0] = [M[0], M[1]] + [kone(0.)] * 5; wr, wi = rootpoly(kd, C, r, box); z = lambda v: str(v) if v >= 0 else '(%d)' % v; lk = LK[kd]
                B += ['/-- pair certificate %s.%s, solutions %d and %d, V_%d = 1, in the kind %s -/' % (q['mod'], c, q['root'], q['part'], q['vi'], kd), 'def %s_pd : PD := ⟨%s, unpY [%s]⟩' % (c, ', '.join(z(int(v)) for ab in zip(q['pc'], q['h']) for v in ab), ', '.join('(%s, %s, %d)' % (pack(e[0], 96), pack(e[1], 96), e[2]) for e in E)),
                      'def %s_d : QX := d%s (unp 160 mon6 %s) (unp 160 mon6 %s)' % (c, kd, pack(wr, 160), pack(wi, 160)), 'kchk %s_h : headP %s_d %s_pd' % (c, c, c)]
                for l, b, t in (('p', 'false', T[0]), ('m', 'true', T[1])):
                    if t: B += piecesP(t[0], c, l, b, lk, q['vi'])
                B.append(''); info.append(dict(tree='P', leaf=9, mod=q['mod'], c=c, root=q['root'], part=q['part'], vi=q['vi'], kind=kd, p=bool(T[0]), m=bool(T[1]), leaves=[t[1] if t else 0 for t in T], ratio=[round(t[2], 2) if t else 0 for t in T], cost=[round(t[3], 1) if t else 0 for t in T], Y=[[pack(e[0], 96), pack(e[1], 96), e[2]] for e in E]))
            X = ['import CBLP.LeafP9', 'import E1FLC.DatV1', 'import CSL1.KthV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '', '/-! # %s.%s (emit_lp_v15c.py, maker05, 2026-12-25): kills of pair certificates of the light chart gcp (%s), both solutions, both lifts, trees CBLP.treeP9 -/' % (LPK, NM_, grp[0][0]['mod']), '', 'noncomputable section', '', 'namespace %s.%s' % (LPK, NM_), 'open CBLP E1FLC CSL1 ZQK R0SC.Box MixTM5 KGT KGS', '', '/-- the cell %s: ranges of rho2, rho3, s, re a2, im a2 in units 2^-64 -/' % CNM, 'def cb : CB := ⟨%s⟩' % ', '.join(z(v) for v in CBX), '']
            open('%s/%s/%s.lean' % (LOUT, LPK, NM_), 'w').write('\n'.join(X + B + ['end %s.%s' % (LPK, NM_), '', 'end', ''])); json.dump(info, open('%s/%s/%s.json' % (LOUT, LPK, NM_), 'w'))
