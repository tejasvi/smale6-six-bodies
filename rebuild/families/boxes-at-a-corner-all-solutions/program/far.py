"""far.py: the certificate of a box in (p, la) for the twelve solutions L2, L2d, which go to infinity at the corner t = 0, g^2 = 2.
Chart: t^2 = la p^3, g^2 = 2 - (1 - la) p^3, so p >= 0, la = t^2 / p^3 in [0, 1], and the corner is p = 0 for every la.  Unknowns: s = S / p, v = r s, r = lam A2 + t^m p y (lam = -1; m = 6: u13 near u23, m = 8: u13 near -u23),
t^2 u12 = p U12, u13 = p U13, u23 = p U23.  S^3 = -mu3 A3 / Eh, where p^3 Eh = r^3 + mu2 A2.  Values are p^e la^f times a Taylor model."""
import end_kit as EK
mp = EK.mp; TK = EK.TK; P = EK.P; K = EK.K; ONE = EK.ONE; V = EK.V; _e = EK._e
fx = EK.fx; cst = EK.cst; add = EK.add; sub = EK.sub; neg = EK.neg; ptr = EK.ptr; W3 = EK.W3
one_ = TK.tk_cst(P, False, 1)

# ---------------- base program: env0 = [p, la, i, om, om2], steps 5 rg, 6 n3, 7 in1, 8 in3, 9 iS, 10 iden
bp, bl, bii, bom, bom2 = (V(i) for i in range(5)); brg, bn3, bin1, bin3, biS, biden = (V(i) for i in range(5, 11))
bp3 = bp * bp * bp; bt2 = bl * bp3; bG = 2 - (1 - bl) * bp3; bg = bG * brg; bt4 = bt2 * bt2
ba2 = 1 - bt4 + bii * bg * bt2; bA2 = ba2 * ba2
bn1 = EK.ex_of_poly(EK.PN1, bt4, bG); bn2 = EK.ex_of_poly(EK.PN2, bt4, bG); bqq = EK.ex_of_poly(EK.PQQ, bt4, bG)
brad3 = (1 - bt4) * bG * bqq * bqq
BASE_STEPS = [('rsqrt', bG), ('cbrt', brad3), ('inv', bn1), ('inv', bn3), ('inv', bn1 + bn2 + bn3), ('inv', bn1 * ba2 + bn2)]
bma2 = bt2 - bii * bg; beh = bma2 * (1 + ba2)
PPP = EK.padd(EK.padd(EK.PN2, EK.PN1, -1), {(0, 0): 6, (0, 1): -3}, -1)       # n2 - n1 - 3 (2 - G) = T pp
assert all(i >= 1 for i, j in PPP); PPP = {(i - 1, j): c for (i, j), c in PPP.items()}
bpp = EK.ex_of_poly(PPP, bt4, bG)
bE0 = bA2 * bin1 * (3 * (1 - bl) + bl * (bt2 * bpp + bn1 * beh * (1 + bA2)))
NAMES = ['p', 'p2', 'la', 't2', 't4', 't6', 'a2', 'A2', 'eh', 'mu3', 'w1', 'w2', 'w3', 'A3', 'a3', 'om', 'om2', 'ma2', 'E0']
BASE_EX = [bp, bp * bp, bl, bt2, bt4, bt2 * bt4, ba2, bA2, beh, bn3 * bin1, bn1 * biS, bn2 * biS, bn3 * biS,
           -((bn1 + bn2 * bA2) * bin3), -((bn3 * ba2) * biden), bom, bom2, bma2, bE0]
IXC = {n: i + 1 for i, n in enumerate(NAMES)}; NB = len(NAMES) + 1
B = {n: V(i) for n, i in IXC.items()}; y = V(0)

def base_pt(p, la):
    p = mp.mpf(p); la = mp.mpf(la); env = [p, la, mp.mpc(0, 1), W3, W3 * W3]; xs = []
    for kind, R in BASE_STEPS:
        v = EK.ev_c(R.t, env); x = 1 / mp.sqrt(mp.re(v)) if kind == 'rsqrt' else mp.cbrt(mp.re(v)) if kind == 'cbrt' else 1 / v
        env.append(x); xs.append(x)
    b = {n: EK.ev_c(e.t, env) for n, e in zip(NAMES, BASE_EX)}; b['xs'] = xs; b['t'] = mp.sqrt(la * p ** 3); b['g'] = mp.sqrt(2 - (1 - la) * p ** 3)
    b['mu2'] = EK.ev_c((bn2 * bin1).t, env); b['n1'] = EK.ev_c(bn1.t, env)
    return b
def base_env_pt(b): return [b[n] for n in NAMES]

def base_tk(pc, hp, lc, hl):
    """TK base env on |X| <= hp, |Y| <= hp with p = pc + X, la = lc + (hl / hp) Y."""
    h = mp.mpf(hp); D = (fx(h), fx(h), []); C = EK.Ctx(D, K)
    pT = add(cst(pc), ([[(0, 0, 0, 0)], [(ONE, 0, 0, 0), (0, 0, 0, 0)]], [], 0))
    lT = add(cst(lc), ([[(0, 0, 0, 0)], [(0, 0, 0, 0), ptr(mp.mpf(hl) / h)]], [], 0))
    pts = [base_pt(mp.mpf(pc) + h * a, mp.mpf(lc) + mp.mpf(hl) * b) for a, b in EK.GRID]
    env = [pT, lT, EK.TKI, EK.OMG, EK.OMG2]; cands = []
    for k, (kind, R) in enumerate(BASE_STEPS):
        Rv = EK.ev_tk(R.t, env, C)
        cand = EK.inv_cand(C, Rv) if kind == 'inv' else EK.fit([q['xs'][k] for q in pts], h, real=True)
        x = EK.cert_step(C, kind, Rv, cand)
        if x is None: return None, 'base_step_%d' % k
        cands.append(cand); env.append(x)
    return dict(D=D, C=C, env=[EK.ev_tk(e.t, env, C) for e in BASE_EX], cands=cands, b0=base_pt(pc, lc), box=(pc, hp, lc, hl)), 'ok'

# ---------------- the two programs
def progC(mode):
    lam = -1; m = 6 if mode == 'gen' else 8
    A2, A3, a2, a3, eh, mu3, ma2, p, p2, la, t2, t4, t6 = (B[n] for n in ('A2', 'A3', 'a2', 'a3', 'eh', 'mu3', 'ma2', 'p', 'p2', 'la', 't2', 't4', 't6'))
    tm = t6 if m == 6 else t6 * t2; tm2 = t4 if m == 6 else t6
    x = tm * (p * y); r = lam * A2 + x
    w = y * (2 * lam * A2 + x)                           # r^2 - A2^2 = t^m p w
    Eh = B['E0'] + la * tm2 * p * y * (3 * A2 * A2 + 3 * lam * A2 * x + x * x)
    steps = [('inv', Eh)]; ir = V(NB)
    steps += [('cbrt', -(mu3 * A3 * ir))]; S = V(NB + 1); Vv = r * S
    T13 = -((1 - A3) * (p2 * A3 - Vv * Vv)); T23 = -((A2 - A3) * (p2 * A3 - A2 * S * S))
    steps += [('rsqrt', eh * S ** 2 * (A2 * eh - tm2 * (p * w))), ('rsqrt', T13), ('rsqrt', T23)]
    U12, U13, U23 = V(NB + 2), V(NB + 3), V(NB + 4); nx = NB + 5; refs = ['ir', 'S', 'U12', 'U13', 'U23']
    Kq = p2 * A3 * A3 - A2 * A2 * S ** 2
    Phat = -(a3 * S ** 3 * Vv ** 3 * w * U12 ** 3); Qh = -(a2 * Vv ** 3 * (p2 * A3 * A3 - Vv ** 2))
    if mode == 'd':
        steps += [('inv', T13 * T23 * (U13 + lam * U23))]; iw = V(nx); nx += 1; refs.append('iw')
        Nh = eh * A3 * (p2 - A2 * S ** 2) - (1 - A3) * S ** 2 * tm2 * (p * w)
        dh = Nh * iw; qsum = U13 ** 2 + lam * U13 * U23 + U23 ** 2
        H0 = Kq * ma2 * (1 + a2 + a2 ** 2) - lam * a2 * tm2 * (p * y) * Kq + (a2 ** 3 + lam * a2 * x) * tm2 * (p * w) * S ** 2
        F = Phat + Qh * dh * qsum + Vv ** 2 * S * H0 * U23 ** 3
    else:
        F = Phat + Qh * U13 ** 3 + S * Vv ** 2 * Kq * U23 ** 3
    rot = []; rv = {}; OMS = {1: B['om'], 2: B['om2']}
    for k in (1, 2):
        vk = OMS[k] * Vv; rk2 = OMS[3 - k] * r * r
        rot += [('rsqrt', eh * S ** 2 * (A2 - rk2)), ('rsqrt', -((1 - A3) * (p2 * A3 - vk * vk)))]
        rv[k] = (vk, rk2, V(nx), V(nx + 1)); nx += 2
    n3 = -(A2 * (Vv ** 3 - S ** 3)); j = 3 * m // 2 + 1 - 2          # D12 = -s^2 t^m p w = p^(3m/2 - 1) la^(m/2) (-S^2 w)
    sv0 = dict(s=(S, -1, 0), v=(Vv, -1, 0), u12=(U12, -2, -1), u13=(U13, 1, 0), u23=(U23, 1, 0),
               D12=(-(S ** 2 * w), j, m // 2), D13=(p2 * A3 * A3 - Vv ** 2, -2, 0), D23=(Kq, -2, 0), N3h=(n3, -3, 0))
    # rotated terms: P' = p^-3 t^-3 MP, Q' = p^-2 MQ, R' = p^-2 MR
    rotM = {}
    for k in (1, 2):
        vk, rk2, U, u = rv[k]
        rotM[k] = (a3 * S * vk ** 3 * (S ** 2 * (A2 * A2 - rk2)) * U ** 3, -(a2 * vk ** 3 * (p2 * A3 * A3 - vk ** 2) * u ** 3), S * vk ** 2 * Kq * U23 ** 3)
    comps = dict(S=S, U12=U12, U13=U13, U23=U23)
    return dict(steps=steps, F=F, rot=rot, sv0=sv0, rotM=rotM, sexp=S, comps=comps, refs=refs, lam=lam, m=m, mode=mode)
PROGS = {'L2c': progC('gen'), 'L2dc': progC('d')}

class SVC2:      # values with two scales: (x, e, f) = p^e la^f x, as in C41Case1EndXT.SclOps2V1
    def __init__(s, C, tT, uT): s.C = C; s.one = one_; s.pw = {0: one_, 1: tT}; s.upw = {0: one_, 1: uT}
    def tpow(s, n):
        if n not in s.pw: s.pw[n] = s.C.mul(s.pw[1], s.tpow(n - 1))
        return s.pw[n]
    def upow(s, n):
        if n not in s.upw: s.upw[n] = s.C.mul(s.upw[1], s.upow(n - 1))
        return s.upw[n]
    def align(s, a, e, f):
        m = a[0]
        if a[1] > e: m = s.C.mul(s.tpow(a[1] - e), m)
        if a[2] > f: m = s.C.mul(s.upow(a[2] - f), m)
        return m
    def add(s, a, b):
        e = min(a[1], b[1]); f = min(a[2], b[2]); return (add(s.align(a, e, f), s.align(b, e, f)), e, f)
    def neg(s, a): return (neg(a[0]), a[1], a[2])
    def sub(s, a, b): return s.add(a, s.neg(b))
    def mul(s, a, b): return (s.C.mul(a[0], b[0]), a[1] + b[1], a[2] + b[2])
    def pow(s, a, n):
        if n == 0: return (s.one, 0, 0)
        if n == 1: return a
        return s.mul(a, s.pow(a, n - 1))
    def cst(s, n): return (TK.tk_cst(P, n < 0, abs(n)), 0, 0)
    def conj(s, a): return (EK.tk_conj(a[0]), a[1], a[2])
    def re(s, a): return (EK.tk_re(a[0]), a[1], a[2])

def class_kills(pr, BT, envD):
    C = BT['C']; g = lambda n: BT['env'][IXC[n] - 1]; S = SVC2(C, g('p'), g('la')); q = {n: (g(n), 0, 0) for n in ('a2', 'a3', 'A2', 'A3', 'w1', 'w2', 'w3')}; q['omA2'] = (g('eh'), 3, 1); q['omA3'] = (sub(one_, g('A3')), 0, 0)
    for n, (ex, e, f) in pr['sv0'].items(): q[n] = (EK.ev_tk(ex.t, envD, C), e, f)
    return EK.Kills(S, q).first(('e3d', 'holder', 'imNz', 'reNeg'))


def run_pt(pr, b, yv, refs):
    env = [yv] + base_env_pt(b); xs = EK.run_steps_pt(pr['steps'], env, refs); return EK.ev_c(pr['F'].t, env), xs, env

def seeds(b):
    """start values of the 12 classes at the point b: (kind, cube root k, sign of U12, step values at y = 0)."""
    out = []; A2, A3, eh, mu3, p2 = b['A2'], b['A3'], b['eh'], b['mu3'], b['p2']; ir = 1 / b['E0']; S0 = mp.cbrt(-(mu3 * A3 * ir))
    for kind in ('L2c', 'L2dc'):
        for k in range(3):
            S = S0 * W3 ** k; Vv = -A2 * S; T13 = -((1 - A3) * (p2 * A3 - Vv * Vv)); T23 = -((A2 - A3) * (p2 * A3 - A2 * S * S))
            u12 = 1 / (eh * S * mp.sqrt(A2)); u13 = 1 / mp.sqrt(T13); u23 = 1 / mp.sqrt(T23)
            if (kind == 'L2c') != (mp.re(u13 / u23) > 0): u23 = -u23
            for sg in (1, -1): out.append((kind, k, sg, [ir, S, sg * u12, u13, u23] + ([1 / (T13 * T23 * (u13 - u23))] if kind == 'L2dc' else [])))
    return out

def newton(pr, b, yv, refs, it=60):
    for _ in range(it):
        Fv, xs, _ = run_pt(pr, b, yv, refs); hh = mp.mpf(10) ** -25 * max(1, abs(yv))
        F1 = run_pt(pr, b, yv + hh, xs)[0]; F0 = run_pt(pr, b, yv - hh, xs)[0]; dy = Fv / ((F1 - F0) / (2 * hh)); yv = yv - dy; refs = xs
        if abs(dy) < mp.mpf(10) ** -45 * max(1, abs(yv)): break
    return yv, run_pt(pr, b, yv, refs)[1]

def rot_pt(pr, b, yv, xs, rrefs):
    env = [yv] + base_env_pt(b) + list(xs); out = []
    for j, (kind, R) in enumerate(pr['rot']):
        c = 1 / mp.sqrt(EK.ev_c(R.t, env))
        if rrefs is not None and abs(c + rrefs[j]) < abs(c - rrefs[j]): c = -c
        env.append(c); out.append(c)
    return out

def track(pr, pc, hp, lc, hl, y0, refs0, rr0, pts_b=None):
    G = EK.GRID; order = sorted(range(len(G)), key=lambda i: G[i][0] ** 2 + G[i][1] ** 2); sol = {}
    for i in order:
        a, c = G[i]; b = pts_b[i] if pts_b else base_pt(pc + hp * a, lc + hl * c)
        if sol: j = min(sol, key=lambda j: (G[j][0] - a) ** 2 + (G[j][1] - c) ** 2); ys, rs, rr = sol[j]
        else: ys, rs, rr = y0, refs0, rr0
        yn, xs = newton(pr, b, ys, rs); sol[i] = (yn, xs, rot_pt(pr, b, yn, xs, rr))
    n = range(len(G)); f = lambda g: EK.fit([g(sol[i]) for i in n], hp)
    return f(lambda s: s[0]), [f(lambda s, j=j: s[1][j]) for j in range(len(pr['steps']))], [f(lambda s, j=j: s[2][j]) for j in range(len(pr['rot']))]

RAD = [fx(mp.mpf(r)) for r in ('1e-12', '1e-9', '1e-7', '1e-6', '1e-5', '1e-4', '1e-3', '1e-2', '3e-2', '0.1', '0.2', '0.4', '0.8')]

def certificate(pc, hp, lc, hl):
    """the twelve solutions of the families L2, L2d over a box in (p, la)"""
    BT, why = base_tk(pc, hp, lc, hl); assert BT is not None, why; b0 = BT['b0']; C = BT['C']; recs = []; pb = [base_pt(pc + hp * a, lc + hl * c) for a, c in EK.GRID]
    for kind, k, sg, refs in seeds(b0):
        pr = PROGS[kind]; yc, xs = newton(pr, b0, mp.mpc(0), refs); yf, xf, rf = track(pr, pc, hp, lc, hl, yc, xs, rot_pt(pr, b0, yc, xs, None), pb); kc, why = EK.krawczyk(pr, BT, yf, xf, RAD); assert kc is not None, why
        envD = EK.cert_steps(C, pr['rot'], kc['envB'], rf); assert envD is not None; kP, kM = class_kills(pr, BT, envD); assert kP and kM
        recs.append(dict(kind=kind, rad=kc['rad'], A=kc['A'], zf=yf, xf=xf, rf=rf, killP=kP, killM=kM, comps=[EK.ev_tk(pr['comps'][n].t, envD, C) for n in ('S', 'U12', 'U13', 'U23')]))
    return dict(box=(pc, hp, lc, hl), recs=recs, basecands=BT['cands'])
