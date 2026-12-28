import sys, os, math, cmath
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aff_v1 import *
import frgen_v1 as FR
z_ = lambda v: str(v) if v >= 0 else '(%d)' % v
dl_ = lambda d: '⟨%s⟩' % ', '.join(z_(q) for q in d)
class PT: pass
NP = ('a', 'a2', 'b', 'b2', 'f', 'f1', 'nu', 'nu1', 'kap', 'nk', 'K', 'qa')
def ptab(bx, U, near=None):
    E, A, T = mM(bx), rng(bx[2], bx[3]), rng(bx[4], bx[5]); aE, aA, aT = par(E, 1), par(A, 2), par(T, 3); c4, c3, c2, om, X, M2, M3 = coefs(aE, aA, aT)
    z = FR.rootnear(bx, cen(U) if near is None else near); C = FR.mkCo(bx); u0 = rd(z)
    if not FR.inD((u0[0], u0[1], 0), U): raise NoTab('root outside')
    c = [acen(q) for q in (c4, c3, c2)]; f4 = z ** 4 + 2 * z; f3 = 4 * z ** 3 + 2; dF = c[0][0] * (4 * z ** 3 + 2) + c[1][0] * 12 * z * z + c[2][0] * 2 * z
    wu = [u0] + [rd(-(c[0][i] * f4 + c[1][i] * f3 + c[2][i] * z * z) / dF) for i in (1, 2, 3)]; Wu = tuple((x, y, 0) for x, y in wu); Fh = hull(aF(c4, c3, c2, Wu)); G = FR.dd(C, hull(Wu), U)
    if lo(G) < 1: raise NoTab('dd')
    if lo(hull(M3)) < 879609302221: raise NoTab('m3')
    q = quo(G, Fh, (0, 0)); u = (add(Wu[0], q), Wu[1], Wu[2], Wu[3]); a = amul(u, u); Ea = dbl(amul(aE, a)); P2 = aadd(M2, Ea); w = [wu]
    def Q(p, r): v = wquo(p, r); w.append(v); return aquo(p, r, v)
    f = Q(P2, M3); nu = aneg(Q(P2, Ea)); b = aneg(amul(a, f)); K = amul(aadd(amul(om, aA), a), asub(a, b)); qa = aadd(AONE, Q(asub(a, AONE), AONE)); d = hi(mul(E, T)); kd = (9 * P40, 0, ((2 * (d * d)) >> 40) + 1)
    if not (d <= (1 << 38) and quoOK(kd)): raise NoTab('kap')
    B = PT(); B.a = hull(a); B.a2 = hull(amul(a, a)); B.b = hull(b); B.b2 = hull(amul(b, b)); B.f = hull(f); B.f1 = hull(aadd(AONE, f)); B.nu = hull(nu); B.nu1 = hull(aadd(AONE, nu)); B.kap = kd; B.nk = hull(amul(nu, K)); B.K = hull(K); B.qa = hull(qa)
    bm = hull(asub(b, AONE)); B.qL = (lo(B.b) << 40) // max(1, hi(bm)); B.w = w; B.bm = bm; B.u = hull(u); B.S = []; fc, nc = cen(B.f).real, cen(B.nu).real; a2, b2 = amul(a, a), amul(b, b); C_ = lambda v: (v, 0, 0)
    for r0 in ((1 + nc) ** (1 / 3), None):
        rr = 1.0 if r0 is None else r0; rho = 0.0 if r0 is None else 1 / (1 + r0 + r0 * r0); g = 9 * (fc / ((1 + fc) * (rr * rr + fc))) ** 1.5 * rr; ws = [round(v * P40) for v in (rho, g, (rr + 1) * rho)]
        B.S.append((*ws, hull(aadd(aadd(asub(K, a2), amul(acs(C_(ws[0])), b2)), amul(acs(C_(ws[1])), asub(amul(acs(C_(ws[2])), a2), K))))))
    return B
def lox(d): return max(max(nlb(d[0], d[1]), abs(d[0]), abs(d[1])) - d[2], 0)
def domE(e, u, v, w): E = 1 << e; return (E + 1) * v + (E + E * E) * w + 1 <= E * u
def fN(N, p, q): return (N * N * (p ** 3 * q ** 3)) << 320
def fA(k, X, n, q, Z, l, d): return (k * X * n) ** 2 * (q ** 3 * Z * Z * l * l) * d ** 3
def fC(k, X, f, r, V, p): return ((k * X) ** 2 * (f ** 3 * r * r * V * V) * p ** 3) << 80
ES = (0, 1, 2, 3, 4, 5)
def ptest(B, X, Z, R, W):
    X2, Z2, R2 = mul(X, X), mul(Z, Z), mul(R, R); NN = add(mul(B.nu, sub(Z, mul(B.a2, X))), mul(X, add(mul(B.b2, sub(R, ONE)), B.nk))); xa = sub(X2, mul(B.a, Z2)); al = sub(mul(B.a2, Z2), X2); Y2 = mul(R2, X2); yb = sub(Y2, mul(B.b, Z2)); be = sub(mul(B.b2, Z2), Y2)
    u = fA(lox(B.kap), lox(X), lox(R), B.qL, lox(Z), lox(be), lox(xa)); n = fN(hi(NN), hi(xa), hi(yb)); a1 = fA(hi(B.kap), hi(X), hi(B.nu1), hi(B.qa), hi(Z), hi(al), hi(yb))
    for e in ES:
        if domE(e, u, n, a1): return 6 | e << 3
        if domE(e, u, a1, n): return 7 | e << 3
    Dk = mul(B.f1, add(R2, B.f))
    def six(nd, NN, V, bit):
        uL, uH = fN(lox(NN), lox(xa), lox(Dk)), fN(hi(NN), hi(xa), hi(Dk)); vL, vH = fA(lox(B.kap), lox(X), lox(nd), lox(B.qa), lox(Z), lox(al), lox(Dk)), fA(hi(B.kap), hi(X), hi(nd), hi(B.qa), hi(Z), hi(al), hi(Dk)); wL, wH = fC(lox(B.kap), lox(X), lox(B.f), lox(R), lox(V), lox(xa)), fC(hi(B.kap), hi(X), hi(B.f), hi(R), hi(V), hi(xa))
        for e in ES:
            for t, (p, q, r) in enumerate(((uL, vH, wH), (uL, wH, vH), (vL, uH, wH), (vL, wH, uH), (wL, uH, vH), (wL, vH, uH))):
                if domE(e, p, q, r): return t | e << 3 | bit << 6
        return None
    V = sub(mul(B.a2, sub(R2, ONE)), B.nk); c = six(B.nu, NN, V, 0)
    if c is not None: return c
    u = fA(lox(B.kap), lox(X), lox(mul(B.nu, R)), B.qL, lox(Z), lox(be), lox(Dk)); n = fN(hi(NN), hi(yb), hi(Dk)); p1 = fC(hi(B.kap), hi(mul(X, B.nu1)), hi(B.f), hi(R), hi(V), hi(yb))
    for e in ES:
        if domE(e, u, n, p1): return 6 | e << 3 | 64
        if domE(e, u, p1, n): return 7 | e << 3 | 64
    q = add(add(ONE, R), R2)
    if not nz(q): return None
    rho = mul(sub(ONE, W), dinv(q)); return six(ONE, add(sub(Z, mul(B.a2, X)), mul(X, add(mul(B.b2, rho), B.K))), sub(mul(B.a2, mul(add(R, ONE), rho)), B.K), 1)
def stest(B, X, Z, R, W):
    R2 = mul(R, R); q = add(add(ONE, R), R2)
    if not nz(q): return None
    Dk = mul(B.f1, add(R2, B.f)); kw = wenc(cmath.sqrt(cen(B.f) / cen(Dk)))
    if kw is None: return None
    dl = rootR(Dk, B.f, kw[1])
    if not rootOK(Dk, B.f, kw[1], dl): return None
    X2, Z2 = mul(X, X), mul(Z, Z); xa, al = sub(X2, mul(B.a, Z2)), sub(mul(B.a2, Z2), X2); lx = lox(xa)
    if lx < 1: return None
    L = (hi(B.kap) * hi(X)) ** 2 * (hi(B.qa) ** 3 * hi(Z) ** 2 * hi(al) ** 2); d = (lx ** 3) << 240; m = math.isqrt(L // (d << 32))
    while (m << 16) ** 2 * d < L: m += 1
    if m >= 1 << 24: return None
    rA = m << 16; rho = mul(sub(ONE, W), dinv(q)); g = mul(B.kap, mul(cube((kw[1][0], kw[1][1], dl)), R)); C_ = lambda v: (v, 0, 0)
    for j, (w1, w2, w3, E) in enumerate(B.S):
        S = lambda g: add(Z, mul(X, add(E, add(mul(B.b2, sub(rho, C_(w1))), add(mul(sub(g, C_(w2)), sub(mul(C_(w3), B.a2), B.K)), mul(g, mul(B.a2, sub(mul(add(R, ONE), rho), C_(w3)))))))))
        if rA + 1 <= lox(S(g)) and rA + 1 <= lox(S(neg(g))): return kw[0][0] | kw[0][1] << 24 | m << 48 | j << 72
    return None
def ptestL(B, rL, X, Z, R):
    X2, Z2, R2 = mul(X, X), mul(Z, Z), mul(R, R); NN = add(mul(B.nu, sub(Z, mul(B.a2, X))), mul(X, add(mul(B.b2, sub(R, ONE)), B.nk))); xa = sub(X2, mul(B.a, Z2)); al = sub(mul(B.a2, Z2), X2); Y2 = mul(R2, X2); yb = sub(Y2, mul(B.b, Z2)); be = sub(mul(B.b2, Z2), Y2)
    u = fA(lox(B.kap), lox(X), rL, B.qL, lox(Z), lox(be), lox(xa)); n = fN(hi(NN), hi(xa), hi(yb)); a1 = fA(hi(B.kap), hi(X), hi(B.nu1), hi(B.qa), hi(Z), hi(al), hi(yb))
    for e in ES:
        if domE(e, u, n, a1): return e << 1
        if domE(e, u, a1, n): return 1 | e << 1
    return None
def corner(B, X, R):
    up = lambda d, p, q: hi(d) * p <= q * P40; dn = lambda d, p, q: q * P40 <= lox(d) * p; X2, R2 = mul(X, X), mul(R, R); qo = lambda n, d: lox(d) >= 1 and 5 * hi(n) <= 2 * lox(d)
    return up(B.kap, 5, 46) and dn(X, 10, 7) and up(X, 5, 6) and dn(R, 5, 4) and up(R, 4, 5) and dn(B.a, 5, 4) and up(sub(B.a, ONE), 5, 11) and dn(B.b, 10, 9) and up(B.b, 10, 11) and up(sub(B.a, B.b), 5, 11) and up(sub(mul(X2, X), ONE), 5, 11) and qo(B.qa, sub(X2, B.a)) and qo(B.f, mul(B.f1, add(R2, B.f))) and up(sub(mul(R2, X2), B.b), 16, 1) and up(sub(B.b, ONE), 16, 1)
def corner2(B, X, R):
    up = lambda d, p, q: hi(d) * p <= q * P40; dn = lambda d, p, q: q * P40 <= lox(d) * p; X2, R2 = mul(X, X), mul(R, R); Dk = mul(B.f1, add(R2, B.f))
    return up(B.kap, 5, 46) and dn(X, 20, 17) and up(X, 20, 23) and dn(R, 10, 9) and up(R, 10, 11) and dn(B.a, 10, 9) and up(sub(B.a, ONE), 5, 11) and dn(sub(B.a, ONE), 5, 9) and dn(B.b, 7, 6) and up(B.b, 7, 8) and up(sub(B.a, B.b), 5, 11) and up(sub(mul(X2, X), ONE), 5, 13) and up(sub(B.a2, X2), 5, 11) and 12 * hi(sub(X2, B.a)) <= lox(B.qa) and lox(Dk) >= 1 and 20 * hi(B.f) <= 11 * lox(Dk) and up(sub(B.b, ONE), 7, 1) and dn(sub(B.b2, mul(R2, X2)), 10, 9) and up(sub(mul(B.a2, R2), B.b2), 5, 11) and up(B.nu, 80, 1)
def corner3(B, X, R):
    up = lambda d, p, q: hi(d) * p <= q * P40; dn = lambda d, p, q: q * P40 <= lox(d) * p; X2, R2 = mul(X, X), mul(R, R); qo = lambda u, v, n, d: lox(d) >= 1 and u * hi(n) <= v * lox(d)
    return up(B.kap, 5, 46) and dn(X, 20, 17) and up(X, 20, 23) and dn(R, 20, 19) and up(R, 20, 21) and dn(B.a, 20, 17) and up(sub(B.a, ONE), 5, 11) and dn(B.b, 7, 6) and up(B.b, 7, 8) and up(sub(B.a, B.b), 5, 11) and up(sub(mul(X2, X), ONE), 5, 13) and qo(20, 7, B.qa, sub(X2, B.a)) and qo(10, 3, B.f, mul(B.f1, add(R2, B.f))) and up(sub(mul(R2, X2), B.b), 7, 1) and up(sub(B.b, ONE), 7, 1)
def corner4(B, X, R):
    up = lambda d, p, q: hi(d) * p <= q * P40; dn = lambda d, p, q: q * P40 <= lox(d) * p; X2, R2 = mul(X, X), mul(R, R); qo = lambda u, v, n, d: lox(d) >= 1 and u * hi(n) <= v * lox(d)
    return up(B.kap, 5, 46) and dn(X, 10, 7) and up(X, 20, 23) and dn(R, 20, 19) and up(R, 7, 8) and dn(B.a, 4, 3) and up(sub(B.a, ONE), 5, 11) and dn(B.b, 40, 33) and up(B.b, 40, 47) and up(sub(B.a, B.b), 5, 11) and qo(20, 7, B.qa, sub(X2, B.a)) and qo(10, 3, B.f, mul(B.f1, add(R2, B.f))) and up(sub(mul(R2, X2), B.b), 16, 3) and up(sub(B.b, ONE), 40, 7)
HK = [True]
def ptestX(m, B, X, Z, R, W):
    c = ptest(B, X, Z, R, W)
    if c is not None or not m or not HK[0]: return c
    return 56 if corner(B, X, R) else 57 if corner2(B, X, R) else 58 if corner3(B, X, R) else 59 if corner4(B, X, R) else None
def wq(v):
    a, b = round(v.real * 64), round(v.imag * 64)
    if not (-8388608 <= a < 8388608 and -8388608 <= b < 8388608): return None
    return (a + 8388608, b + 8388608), (a << 34, b << 34)
def leafP(m, B, l0, h0, cx, cy, h):
    if eout(l0, h0, cx, cy, h): return Bits(1, 3)
    V = (cx, cy, sqR(h)); X, Z = (V, ONE) if m else (ONE, V); x3 = cube(X)
    if not quoOK(x3): return None
    z3 = ONE if m else cube(Z); w = wq(cen(z3) / cen(x3))
    if w is None: return None
    W = quo(x3, z3, w[1]); dq = add(ONE, mul(B.nu, sub(ONE, W))); r3 = (hi(dq) << 80); g = int((hi(dq) / P40) ** (1 / 3) * 1048576)
    while (g << 20) ** 3 < r3: g += 1
    if g < 16777216:
        c = ptest(B, X, Z, (0, 0, g << 20), W)
        if c is not None: o = Bits(6, 3); o.put(w[0][0], 24); o.put(w[0][1], 24); o.put(g, 24); o.put(c, 7); return o
        for t in (.6, .4, .25, .12):
            g1 = int(g * t); c = ptest(B, X, Z, (0, 0, g1 << 20), W); d = ptestL(B, g1 << 20, X, Z, (0, 0, g << 20)) if c is not None else None
            if d is not None: o = Bits(3, 3); o.put(w[0][0], 24); o.put(w[0][1], 24); o.put(g, 24); o.put(g1, 24); o.put(c, 7); o.put(d, 4); return o
    s = wenc(cen(dq) ** (1 / 3))
    if s is None: return None
    ok, R = cbAll(ONE, dq, s[1])
    if not ok: return None
    r0 = (s[1][0], s[1][1], R); C = []; o = Bits(5, 3); o.put(w[0][0], 24); o.put(w[0][1], 24); o.put(s[0][0], 24); o.put(s[0][1], 24)
    for r in (mul(OM1, r0), mul(OM2, r0)):
        c = ptestX(m, B, X, Z, r, W)
        if c is None: return None
        C.append(c)
    c = ptestX(m, B, X, Z, r0, W)
    if c is not None: o.put(c, 7); o.put(C[0], 7); o.put(C[1], 7); return o
    if C[0] in (56, 57, 58, 59) or C[1] in (56, 57, 58, 59): return None
    c = stest(B, X, Z, r0, W)
    if c is None: return None
    o.v ^= 1; o.put(c, 73); o.put(C[0], 7); o.put(C[1], 7); return o
WHERE = [None]
def runP(m, B, l0, h0, cx, cy, h, hmin, cnt, lim):
    o = leafP(m, B, l0, h0, cx, cy, h); cnt[0] += 1
    if o: cnt[1 if o.v & 7 != 1 else 2] += 1; return o
    if h <= hmin or h % 2 or cnt[0] > lim: WHERE[0] = (cx / P40, cy / P40, h / P40); return None
    k = h // 2; q = Bits(7, 3)
    for sx, sy in ((-1, -1), (-1, 1), (1, -1), (1, 1)):
        t = runP(m, B, l0, h0, cx + sx * k, cy + sy * k, k, hmin, cnt, lim)
        if t is None: return None
        q.app(t)
    return q
def icb(n):
    k = int(round(float(n) ** (1 / 3)))
    while k ** 3 > n: k -= 1
    while (k + 1) ** 3 <= n: k += 1
    return k
def cellP(bx, U, near=None, X0=1.75, lim=6000, hmin=1 / 4096):
    try: B = ptab(bx, U, near)
    except NoTab as e: return None, 'no table %s' % e
    nl, nh, n1 = lo(B.nu), hi(B.nu), hi(B.nu1); o = {}; o['B'] = B; o['bx'] = bx; o['u'] = U
    for fr in (.85, .7, .5):
        l0 = icb(int(fr * nl / n1 * P40 ** 3)); y1 = icb(((nl << 120) - n1 * l0 ** 3) >> 40) - 1; y2 = icb(((nh << 120) + n1 * l0 ** 3) >> 40) + 2
        if y1 < 1 or not (y1 ** 3 * P40 + n1 * l0 ** 3 <= nl << 120 and (nh << 120) + n1 * l0 ** 3 <= y2 ** 3 * P40): continue
        X, Y = (0, 0, l0), (0, 0, y2); xa, al, yb, be = sub(mul(X, X), B.a), sub(B.a2, mul(X, X)), sub(mul(Y, Y), B.b), sub(B.b2, mul(Y, Y)); N = add(B.nu, sub(mul(B.b2, Y), mul(mul(B.a2, B.nu1), X)))
        if domE(0, fA(lox(B.kap), y1, P40, B.qL, P40, lox(be), lox(xa)), fN(hi(N), hi(xa), hi(yb)), fA(hi(B.kap), hi(X), n1, hi(B.qa), P40, hi(al), hi(yb))): break
    else: return None, 'small region: |b-1| %.3f' % (hi(B.bm) / P40)
    o['l0'], o['y1'], o['y2'] = l0, y1, y2; X0i = int(X0 * 1024) << 30; zz = -(-(1 << 80) // X0i); Z0 = -(-zz // (1 << 24)) * (1 << 24); o['X0'], o['Z0'] = X0i, Z0; o['cnt'] = {}
    for nm, m, a, b in (('F', False, 0, Z0), ('M', True, l0, X0i)):
        c = [0, 0, 0]; q = runP(m, B, a, b, 0, 0, b, int(hmin * P40), c, lim); o['cnt'][nm] = tuple(c)
        if q is None: return None, '%s open at (%.4f, %.4f) h %.5f after %s, |b-1| %.4f' % (nm, *WHERE[0], c, hi(B.bm) / P40)
        o[nm] = q
    o['nodes'] = 60 * sum(c[1] for c in o['cnt'].values()); return o, ''
def spots(B):
    nu = cen(B.nu); y = -cmath.sqrt(cen(B.b)); x = -((-(y ** 3) - nu) / (1 + nu)) ** (1 / 3); r = cmath.sqrt(cen(B.a)); return x, r, -r
def squareP(B, l0, X0, cx, cy, h, lim=80, div=16):
    c = [0, 0, 0]; q = runP(True, B, l0, X0, cx, cy, h, max(h // div, 1 << 28), c, lim); return (q, 60 * (c[1] + 1)) if q is not None else None
HEADP = '''import S0EY.PoleFV1
import S0EY.PoleEV2

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.all false

/-! base box near `u3 = 1`: exclusion by the pole leaf, generated by pole_gen_v1.py (s0ePlace2) -/

noncomputable section

'''
def ptsl(B): return '⟨⟨%s, %d⟩, %s⟩' % (', '.join(dl_(getattr(B, k)) for k in NP), B.qL, ', '.join('⟨%s, %s, %s, %s⟩' % (*(z_(v) for v in q[:3]), dl_(q[3])) for q in B.S))
def ptwl(B): return '⟨%s⟩' % ', '.join('⟨%s⟩' % ', '.join(z_(q) for p in w for q in p) for w in B.w)
def emitP(ns, o):
    B = o['B']; w4 = lambda w: '⟨%s⟩' % ', '.join(z_(q) for p in w for q in p); hx = lambda q: '0x%x' % (q.v | (1 << q.n))
    return HEADP + 'namespace %s\n\nopen S0EX CSFR S0EJ S0EA S0EY\n\ndef B0 : BX := ⟨%s⟩\ndef U0 : D := %s\ndef t0 : PTS := ⟨⟨%s, %d⟩, %s⟩\ntheorem tab0 : PTab B0 U0 t0 := ptab_of_aff ⟨%s⟩ t0 (by decide +kernel)\ntheorem small0 : psmall t0.T %d %d %d = true := by decide +kernel\ntheorem runM : PEx true t0 %d %d %d [] := PEx.run2 40 %s (by decide +kernel)\ntheorem runF : PEx false t0 0 %d %d [] := PEx.run2 40 %s (by decide +kernel)\n/-- no lead point over the base box has its root `u2` in the disc -/\ntheorem ex : Ex (PtR fun _ => True) B0 U0 := ex_pole tab0 small0 (by decide +kernel) runM runF\n\nend %s\n\nend\n\n#print axioms %s.ex\n' % (
        ns, ', '.join(z_(q) for q in o['bx']), dl_(o['u']), ', '.join(dl_(getattr(B, k)) for k in NP), B.qL, ', '.join('⟨%s, %s, %s, %s⟩' % (*(z_(v) for v in q[:3]), dl_(q[3])) for q in B.S), ', '.join(w4(w) for w in B.w), o['l0'], o['y1'], o['y2'], o['l0'], o['X0'], o['X0'], hx(o['M']), o['Z0'], o['Z0'], hx(o['F']), ns, ns)
if __name__ == '__main__':
    import time
    from fieldy_v1 import field_root, roots, disc
    from pole_v1 import solve
    F_ = __import__('fractions').Fraction
    for s in (.0118, .0235, .05, .09, .15, .2, .25):
        q = (1 / 3, 2.0)
        for i in range(1, 21): q = solve(s * i / 20, *q, 3)
        u0 = min(roots(s, *q), key=lambda v: abs(v[1] - 1))[0]
        for lam in (.25, .5, 1, 1.5):
            d = (.0039 * lam, .0104 * lam, .0312 * lam); b = tuple(F_(round((c + sg * w) * 2 ** 24), 2 ** 24) for c, w in zip((s, *q), d) for sg in (-1, 1)); bx = tuple(int(v * P40) for v in b); zc, rad = disc(b, u0); U = (round(zc.real * P40), round(zc.imag * P40), int(1.3 * rad * P40)); t = time.time(); o, w = cellP(bx, U, u0)
            print('s %.4f A %.4f T %.4f lam %.2f' % (s, *q, lam), ('ok squares %s bits %d |b-1| %.4f' % (o['cnt'], o['M'].n + o['F'].n, hi(o['B'].bm) / P40)) if o else w, '%.1f s' % (time.time() - t), flush=True)
