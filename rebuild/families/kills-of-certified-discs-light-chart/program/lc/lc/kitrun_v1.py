"""kitrun_v1.py (maker07, 2026-12-24): THE LEAF OF CSL1.RefBV3 WITH THE ERROR RULES OF THE LEAN KIT (exec'd after kitm_v2.py): run of the program (R0SC.Box.runS), logarithms (logT: l1 norm < 1, rest q^6 / (6 (1 - q))), phases (wideQ, notRealQ), sizes (sizeLe), mass test with q^3 or q^2 (CSL1.boxTM).
leafK(kind, sg, Y, box, q3list) -> list of per-sign data or None.  Ratios: allowed radius / radius as Lean counts it."""
def kscale(x, z): a, b = abs(z.real), abs(z.imag); return KM(x.c * z, a * x.er + b * x.ei, a * x.ei + b * x.er)
class RK:
    def __init__(s, QS, g): s.PW = {1: KM(np.zeros(N, complex), QS, QS), 2: g}
    def pw(s, n):
        if n not in s.PW: s.PW[n] = s.pw(n - 2) * s.PW[2]
        return s.PW[n]
    def conv(s, x, d): return x if d == 0 else (x[0] - d, x[1] * s.pw(d))
def ksteps(R, ST, regs):
    for op in ST:
        k = op[0]
        if k in ('add', 'sub', 'cadd'):
            if k == 'cadd': x = regs[op[4]]; y = (0, kone(complex(op[1], op[2]) / op[3]))
            else: x, y = regs[op[1]], regs[op[2]]
            e = min(x[0], y[0]); u, v = R.conv(x, x[0] - e), R.conv(y, y[0] - e); z = (e, u[1] + v[1] if k != 'sub' else u[1] - v[1])
        elif k == 'mul': x, y = regs[op[1]], regs[op[2]]; z = (x[0] + y[0], x[1] * y[1])
        elif k == 'neg': x = regs[op[1]]; z = (x[0], -x[1])
        elif k == 'smul': x = regs[op[4]]; z = (x[0], kscale(x[1], complex(op[1], op[2]) / op[3]))
        elif k == 'inv': x = regs[op[1]]; z = (-x[0], x[1].inv())
        regs.append(z)
def klog(x):
    """(centre, model of log(x / centre)) or None"""
    a = x.c[0]
    if a == 0: return None
    g = kscale(x, 1 / a) - kone(1.); q = g.mag()
    if not q < .999: return None
    e = q ** 6 / (6 * (1 - q)); h = kone(.2)
    for z in (-.25, 1 / 3., -.5, 1.): h = h * g + kone(z)
    h = h * g; return a, KM(h.c, h.er + e, h.ei + e)
class FK:
    def __init__(s, F, QS): s.l = [klog(x[1]) for x in F]; s.ex = [x[0] for x in F]; s.n = len(F); s.QS = QS; s.ok = all(s.l)
    def prod(s, L):
        """argument of the constant, model of the logarithm (c, er, ei), log |constant|, exponent"""
        w = [0] * s.n
        for i, m in L: w[i] += m
        c = np.zeros(N, complex); er = ei = lg = ar = 0.; ex = 0
        for i in range(s.n):
            if w[i]: a, l = s.l[i]; c += w[i] * l.c; er += abs(w[i]) * l.er; ei += abs(w[i]) * l.ei; lg += w[i] * math.log(abs(a)); ar += w[i] * math.atan2(a.imag, a.real); ex += w[i] * s.ex[i]
        return ar, c, er, ei, lg, ex
    def size(s, L):
        ar, c, er, ei, lg, ex = s.prod(L); x = (float(np.abs(c.real).sum()) + er) * 1.015 + .005      # a little more than Lean: the bound (8 / (8 - x))^8 is steep
        return 99. if x >= 7.9 or ex < 0 else lg + 8 * math.log(8 / (8 - x)) + (ex * math.log(s.QS) if ex else 0.)
def pwide(ar, eta): lim = max(abs(math.sin(ar)), 1.57 - math.cos(ar) if math.cos(ar) < 0 else 0.); return lim / max(eta, 1e-12)
def pnreal(ar, eta): return nreal((0., ar, eta))
def kphase(F, L, gl=None, m=0):
    ar, c, er, ei, lg, ex = F.prod(L)
    if gl: ar += m * math.atan2(gl[0].imag, gl[0].real); c = c + m * gl[1].c; ei += abs(m) * gl[1].ei
    return ar, float(np.abs(c.imag).sum()) + ei, c
def kways(F, L, gl):
    em = F.prod(Lmu)[5]; ex = F.prod(L)[5]; o = []
    for md, j in ((0, 1), (1, 3)):
        if ex and (em == 0 or j * ex % em): continue
        k = -j * ex // em if ex else 0; o.append((md, k) + kphase(F, [(i, j * m) for i, m in L] + [(i, k * m) for i, m in Lmu])); break
    if ex % 2 == 0 and ex and gl: o.append((2, 0) + kphase(F, L, gl, ex // 2))
    return o
def kchoose1(F, gl, s0, s1):
    if F.size(LQ4) > math.log(512.) - .02: return None, 0., None
    best = dict(rp=0, rm=0, mp=0, mm=0, mg=0, ep=0, em=0, eg=0, k3=1, k5=1); ra = rb = 0.; pa = pb = None
    for md, k, a, e, c in kways(F, Lb(13), gl):
        x = pwide(a, e)
        if x > ra or pa is None: ra = x; pa = c; best.update(rp=0, mp=md, ep=k)
    for md, k, a, e, c in kways(F, Lb(14), gl):
        x = pwide(a + math.pi, e)
        if x > rb or pb is None: rb = x; pb = c; best.update(rm=0, mm=md, em=k)
    if s1 < 1:
        z = F.size([(i, -m) for i, m in Lb(14)]); need = math.log(1.02 * 1458 / (s0 ** 12 * (1 - s1 ** 4) ** 3))
        if z < 90 and -z - .02 > need and rb < 1.3: rb = 9.; best.update(rm=1, mm=0, em=0, k3=int(math.exp(min((need - z) / 2, 60.))) + 2)
        if ra < 1.3:
            z = F.size(L5(13)); need = math.log(1.02 * 1944 / (s0 ** 8 * (1 - s1 ** 4) ** 5))
            if z < 90 and -z - .02 > need:
                for md, k, a, e, c in kways(F, Lp(13), gl):
                    x = pnreal(a, e)
                    if x > ra: ra = x; pa = c; best.update(rp=1, mp=0, ep=0, mg=md, eg=k, k5=int(math.exp(min((need - z) / 2, 60.))) + 2)
    return best, min(ra, rb), (pa if ra <= rb else pb)
class Leaf:
    """one sub-box: the constant part once, tests for given ten numbers"""
    def __init__(s, kind, sg, box):
        s.kind, s.sg = kind, sg; pc, h = box; s.box = box; s.P = PR[KIND[kind, sg]]; s.r2, s.r3, s.s = klin(pc[0], h[0], 0), klin(pc[1], h[1], 1), klin(pc[2], h[2], 2); s2 = s.s * s.s; is2 = s2.inv(); s.A2 = []
        for z in (W3, W3.conjugate()): x = (kone(1.) + s2) * (kone(1.) + kscale(s2, z)) * is2; q, _ = root(TM(x.c), 2, np.sqrt(x.c[0])); s.A2.append(kroot(x, q.c))
        s.s0, s.s1 = pc[2] - h[2], pc[2] + h[2]; s.sl64 = int(s.s0 * S64) - 4096
    def first(s, Y):
        """registers after the first part of the program"""
        QS = math.sqrt(Y[1].mag()) * 1.0001; R = RK(QS, Y[1]); fr = FR[s.kind]; regs = [(0, s.r2), (0, s.r3), (0, s.s), (0, Y[0]), (1, kone(1.))] + [(fr[i], Y[i + 2]) for i in range(5)] + [(0, s.A2[0]), (0, s.A2[1]), (0, kone(W3)), (0, kone(W3.conjugate())), (0, kone(float(s.sg)))]
        n0, n1, O = s.P['n0'], s.P['n1'], s.P['outs']; ksteps(R, s.P['steps'][n0:n0 + n1], regs); return QS, R, regs, FK([regs[O[0]], regs[O[2]]], QS)
    def mass(s, st, q3, g):
        """(mode, ratio) of the mass test: 1 with q^3, 2 with q^2, 0 = exponent 0 (md of boxTS)"""
        QS, R, regs, F1 = st
        if not F1.ok: return None
        ex = F1.prod([(1, 1), (0, -1)])[5]
        if ex == 0: a, e, c = kphase(F1, [(1, 1), (0, -1)]); return 0, pwide(a, e), c
        b = None
        if ex % 2 == 0:
            gl = klog(g)
            if gl: a, e, c = kphase(F1, [(1, 1), (0, -1)], gl, ex // 2); b = (2, pwide(a, e), c)
        if ex % 3 == 0 and q3 is not None:
            ql = klog(q3)
            if ql:
                a, e, c = kphase(F1, [(1, 1), (0, -1)], ql, ex // 3); x = pwide(a, e)
                if b is None or x > b[1]: b = (1, x, c)
        return b
    def full(s, st, g):
        """(par, thr, ratio, polynomial that decides the axis)"""
        QS, R, regs, F1 = st; n0, n1, O = s.P['n0'], s.P['n1'], s.P['outs']; regs = list(regs); ksteps(R, s.P['steps'][n0 + n1:], regs); F = FK([regs[j] for j in O], QS)
        if not F.ok: return None, None, 0., None
        S = [(F.size(Lw1(W, a, b)), F.size(Lw2(W, a, b))) for W, a, b in ((15, 19, 21), (16, 19, 21), (17, 20, 22), (18, 20, 22))]; ch = choose(s.sl64, max(p for p, q in S), max(q for p, q in S)); b, ra, c = kchoose1(F, klog(g), s.s0, s.s1); return b, ch and ch[0], (ra if ch and b else 0.), c
