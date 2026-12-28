"""end_kit.py: E: expressions as in the Lean files (TTR41CX.T1.Ex), evaluated on numbers (ev_c), on Taylor models (ev_tk) and with their slopes (ev_ss); certified inverse, cube root and 1 / square root;
polynomials of degree 6 through 81 points of a box (fit); krawczyk: the radius of a tube in which there is exactly one solution; Kills: tests by sign or argument that exclude a true point."""
import mpmath as mp
import tk_mirror as TK
from tra1_mirror import cb_up, cb_lo2, cb_imNz, cb_reNeg, cb_notNonnegReal
P = 128; K = 6; Kd = 3; ONE = 1 << P; TWO_P = mp.mpf(2) ** P
mp.mp.dps = 60

def fx(x): return int(mp.nint(mp.mpf(x) * TWO_P))
def ptc(z):
    z = mp.mpc(z); a = fx(mp.re(z)); b = fx(mp.im(z)); return (max(a, 0), max(-a, 0), max(b, 0), max(-b, 0))
def ptr(x):
    a = fx(mp.mpf(x)); return (max(a, 0), max(-a, 0), 0, 0)
def cst(z): return TK.tk_ofPt(ptc(z))
add, sub, neg = TK.tk_add, TK.tk_sub, TK.tk_neg
def tk_conj(f): return TK.tk_conjData(f)
def tk_re(f): return ([[(a[0], a[1], 0, 0) for a in A] for A in f[0]], [(a[0], a[1], 0, 0) for a in f[1]], f[2])
def isqrt(n):
    x = int(mp.sqrt(n)) + 2
    while x * x > n: x -= 1
    return x
Q3 = isqrt(3 * (1 << (2 * (P - 1))))                       # checkSqrt3Half P Q3
OMG = TK.tk_ball((0, 1 << (P - 1), Q3, 0), 1)               # tkOmg P Q3
OMG2 = TK.tk_ball((0, 1 << (P - 1), 0, Q3), 1)              # tkOmg2 P Q3
TKI = TK.tk_ofPt((0, 0, 1 << P, 0))                         # tkI P
W3 = mp.exp(2j * mp.pi / 3)

class Ctx:
    def __init__(s, D, Kv): s.D = D; s.Kv = Kv
    def mul(s, f, g): return TK.tk_mul(P, s.Kv, s.D, f, g)
    def cb(s, f): return TK.tk_toCB(P, s.D, f)

# ---------------- expressions as in TTR41CX.T1.Ex: variable, integer constant, sum, difference, product, negative, power ----------------
class E:
    def __init__(s, t): s.t = t
    def __add__(s, o): return E(('+', s.t, _e(o).t))
    def __radd__(s, o): return E(('+', _e(o).t, s.t))
    def __sub__(s, o): return E(('-', s.t, _e(o).t))
    def __rsub__(s, o): return E(('-', _e(o).t, s.t))
    def __mul__(s, o): return E(('*', s.t, _e(o).t))
    def __rmul__(s, o): return E(('*', _e(o).t, s.t))
    def __neg__(s): return E(('n', s.t))
    def __pow__(s, k): return E(('^', s.t, k))
def _e(o):
    if isinstance(o, E): return o
    if isinstance(o, int): return E(('c', o < 0, abs(o)))
    raise TypeError(o)
def V(i): return E(('v', i))

def ev_tk(t, env, Cx):
    k = t[0]
    if k == 'v': return env[t[1]]
    if k == 'c': return TK.tk_cst(P, t[1], t[2])
    if k == '+': return add(ev_tk(t[1], env, Cx), ev_tk(t[2], env, Cx))
    if k == '-': return sub(ev_tk(t[1], env, Cx), ev_tk(t[2], env, Cx))
    if k == '*': return Cx.mul(ev_tk(t[1], env, Cx), ev_tk(t[2], env, Cx))
    if k == 'n': return neg(ev_tk(t[1], env, Cx))
    if k == '^':
        x = ev_tk(t[1], env, Cx); n = t[2]
        def npow(n):
            if n == 0: return TK.tk_cst(P, False, 1)
            if n == 1: return x
            return Cx.mul(x, npow(n - 1))
        return npow(n)
    raise ValueError(k)

def ev_ss(t, env, Cx):
    k = t[0]
    if k == 'v': return env[t[1]]
    if k == 'c': return (TK.tk_cst(P, t[1], t[2]), TK.tk_cst(P, False, 0))
    if k in '+-':
        a, b = ev_ss(t[1], env, Cx), ev_ss(t[2], env, Cx)
        f = add if k == '+' else sub
        return (f(a[0], b[0]), f(a[1], b[1]))
    if k == '*':
        a, b = ev_ss(t[1], env, Cx), ev_ss(t[2], env, Cx)
        return (Cx.mul(a[0], b[0]), add(Cx.mul(a[0], b[1]), Cx.mul(b[0], a[1])))
    if k == 'n':
        a = ev_ss(t[1], env, Cx); return (neg(a[0]), neg(a[1]))
    if k == '^':
        x = ev_ss(t[1], env, Cx); n = t[2]
        def npow(n):
            if n == 0: return (TK.tk_cst(P, False, 1), TK.tk_cst(P, False, 0))
            if n == 1: return x
            y = npow(n - 1)
            return (Cx.mul(x[0], y[0]), add(Cx.mul(x[0], y[1]), Cx.mul(y[0], x[1])))
        return npow(n)
    raise ValueError(k)

def ev_c(t, env):
    k = t[0]
    if k == 'v': return env[t[1]]
    if k == 'c': return mp.mpf(-t[2] if t[1] else t[2])
    if k == '+': return ev_c(t[1], env) + ev_c(t[2], env)
    if k == '-': return ev_c(t[1], env) - ev_c(t[2], env)
    if k == '*': return ev_c(t[1], env) * ev_c(t[2], env)
    if k == 'n': return -ev_c(t[1], env)
    if k == '^': return ev_c(t[1], env) ** t[2]
    raise ValueError(k)

# ---------------- certified steps: inverse, cube root, 1 / square root (certInv, certCbrt, certRsqrt) ----------------
def cert_inv(Cx, g, cand):
    c = TK.noE(cand); dm = sub(TK.tk_cst(P, False, 1), Cx.mul(g, c)); d = cb_up(Cx.cb(dm))
    if not d < ONE: return None
    return (c[0], c[1], (cb_up(Cx.cb(c)) * d) // (ONE - d) + 1)
def cert_cbrt(Cx, g, cand):
    c = TK.noE(cand); res = sub(g, Cx.mul(c, Cx.mul(c, c))); rRes = cb_up(Cx.cb(res)); cLo2 = cb_lo2(Cx.cb(c))
    if not 0 < cLo2: return None
    rad = ((rRes << (P + P)) // cLo2) + 1
    if not 64 * rad * rad < cLo2: return None
    return (c[0], c[1], rad)
def cert_rsqrt(Cx, g, cand):
    c = TK.noE(cand); res = sub(TK.tk_cst(P, False, 1), Cx.mul(Cx.mul(c, c), g)); d = cb_up(Cx.cb(res))
    if not 2 * d < ONE: return None
    rad = (cb_up(Cx.cb(c)) * d) // (ONE - d) + 1
    if not 4 * rad * rad < cb_lo2(Cx.cb(c)): return None
    return (c[0], c[1], rad)
def cert_step(Cx, kind, R, cand):
    if kind == 'cbrt': return cert_cbrt(Cx, R, cand)
    if kind == 'rsqrt': return cert_rsqrt(Cx, R, cand)
    if kind == 'inv': return cert_inv(Cx, R, cand)
    if kind == 'val': return R
    raise ValueError(kind)
def inv_cand(Cx, g): return TK.noE(TK.invCand(P, Cx.Kv, Cx.D, g))

# ---------------- grid fitting on |X| <= h, |Y| <= h ----------------
NG = K + 3
CH = [mp.cos((2 * i + 1) * mp.pi / (2 * NG)) for i in range(NG)]
if NG % 2 == 1: CH[NG // 2] = mp.mpf(0)
GRID = [(a, b) for a in CH for b in CH]
MONO = [(d - j, j) for d in range(K + 1) for j in range(d + 1)]
_A = mp.matrix([[a ** p * b ** q for p, q in MONO] for a, b in GRID])
PINV = (_A.T * _A) ** -1 * _A.T
def fit(vals, h, real=False):
    c = PINV * mp.matrix(vals); rows = []; k = 0
    for d in range(K + 1):
        row = []
        for j in range(d + 1):
            row.append(ptr(mp.re(c[k]) / h ** d) if real else ptc(c[k] / h ** d)); k += 1
        rows.append(row)
    return (rows, [], 0)

class Kills:
    """the four quantities whose sign or argument excludes a true point: N5 conj(N3) (not real, or negative) and E3 (not real and >= 0), Hol (negative); q: values a2 a3 A2 A3 w1 w2 w3 omA2 omA3 s v u12 u13 u23 N3h; computed when they are asked for"""
    def __init__(s, S, q):
        M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow; s.S = S; s.q = q; ss, v = q['s'], q['v']
        s.W12 = M(M(Pw(q['a2'], 3), Pw(ss, 3)), Pw(q['u12'], 3)); s.W13 = M(Pw(q['a3'], 3), Pw(q['u13'], 3)); s.W23 = M(M(M(Pw(q['a2'], 3), Pw(q['a3'], 3)), Pw(ss, 3)), Pw(q['u23'], 3)); s.v3 = Pw(v, 3); s._e3 = s._n = s._h = None
    def n5n3c(s):
        if s._n is None:
            S = s.S; M = S.mul; Ad = S.add; q = s.q
            N5 = q['N5h'] if 'N5h' in q else Ad(Ad(S.neg(M(M(M(q['A3'], q['omA2']), s.v3), s.W12)), M(M(M(q['A2'], q['omA3']), s.v3), s.W13)), M(S.sub(q['A3'], q['A2']), s.W23)); s._n = M(N5, S.conj(q['N3h']))
        return s._n
    def e3(s):
        if s._e3 is None:
            S = s.S; M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow; q = s.q; x, v, N3 = q['s'], q['v'], q['N3h']
            Z1 = Ad(Ad(M(M(q['omA2'], s.W12), Sb(M(q['w2'], N3), M(M(q['w3'], q['A3']), s.v3))), M(M(M(M(q['w3'], q['A2']), q['omA3']), Pw(x, 3)), s.W13)), M(M(q['w3'], Sb(q['A3'], q['A2'])), s.W23))
            C1 = Ad(Ad(M(q['w1'], Pw(x, 2)), M(q['w2'], Pw(v, 2))), M(q['w3'], M(Pw(x, 2), Pw(v, 2)))) if 'C1h' not in q else q['C1h']
            s._e3 = M(M(Pw(C1, 3), Pw(S.conj(x), 6)), M(Pw(Z1, 2), Pw(S.conj(N3), 2)))
        return s._e3
    def hol(s, sg):
        """sg = -1: all u's with the other sign; only N5 changes its sign"""
        S = s.S; M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow; q = s.q; x, N3 = q['s'], q['N3h']
        if s._h is None:
            e3re = S.re(s.e3()); Rh = M(N3, S.conj(N3)); w3Q = M(q['w3'], S.re(s.n5n3c())); s12 = Pw(M(x, S.conj(x)), 6); uM = Ad(Ad(M(q['w1'], q['w2']), M(q['w1'], q['w3'])), M(q['w2'], q['w3']))
            s._h = (M(e3re, Pw(Rh, 3)), Rh, M(S.cst(9), w3Q), M(uM, Pw(Rh, 2)), M(S.cst(9), M(Rh, w3Q)), M(S.cst(24), Pw(w3Q, 2)), s12)
        a, Rh, c, d, e, f, s12 = s._h
        if sg < 0: c = S.neg(c); e = S.neg(e)
        return Sb(M(a, Ad(Rh, c)), M(s12, Pw(Ad(Ad(d, e), f), 3)))
    def test(s, name, sg):
        cb = s.S.C.cb
        if name == 'e3d': return cb_notNonnegReal(cb(s.e3()[0]))
        if name == 'holder': return cb_reNeg(cb(s.hol(sg)[0]))
        n = s.n5n3c()[0]; return (cb_imNz if name == 'imNz' else cb_reNeg)(cb(n if sg > 0 else neg(n)))
    def first(s, order): return [next((n for n in order if s.test(n, sg)), None) for sg in (1, -1)]


# ---------------- point evaluation with branch tracking ----------------
def run_steps_pt(steps, env, refs):
    out = []
    for j, (kind, R) in enumerate(steps):
        Rv = ev_c(R.t, env)
        if kind == 'cbrt':
            c = mp.cbrt(Rv); x = min([c, c * W3, c * W3 * W3], key=lambda y: abs(y - refs[j]))
        elif kind == 'rsqrt':
            c = 1 / mp.sqrt(Rv); x = c if abs(c - refs[j]) <= abs(c + refs[j]) else -c
        elif kind == 'inv':
            x = 1 / Rv
        else:
            x = Rv
        env.append(x); out.append(x)
    return out

# ---------------- certification of one root ----------------
def cert_steps(Cx, steps, env, cands):
    env = list(env)
    for (kind, R), cand in zip(steps, cands):
        x = cert_step(Cx, kind, ev_tk(R.t, env, Cx), cand)
        if x is None: return None
        env.append(x)
    return env

def slope_steps(Cx, steps, envT, ssEnv):
    """as slopeSteps in Lean: slopes of the branches by the rules of divided differences"""
    ss = list(ssEnv); k = len(ssEnv)
    for kind, R in steps:
        Rv, Rs = ev_ss(R.t, ss, Cx)
        x = envT[k]
        if kind == 'cbrt':
            w = add(add(Cx.mul(x, x), Cx.mul(x, x)), Cx.mul(x, x))
            iw = cert_inv(Cx, w, TK.invCand(P, Cx.Kv, Cx.D, w))
            if iw is None: return None
            s_ = Cx.mul(Rs, iw)
        elif kind == 'rsqrt':
            x2 = Cx.mul(x, x); s2 = add(x, x)
            is_ = cert_inv(Cx, s2, TK.invCand(P, Cx.Kv, Cx.D, s2))
            if is_ is None: return None
            s_ = neg(Cx.mul(Cx.mul(x2, x2), Cx.mul(is_, Rs)))
        elif kind == 'inv':
            s_ = neg(Cx.mul(Cx.mul(x, x), Rs))
        else:
            s_ = Rs
        ss.append((x, s_)); k += 1
    return ss

def krawczyk(pr, BT, zC, xc_c, rad_try):
    C = BT['C']; envb = BT['env']
    envC = cert_steps(C, pr['steps'], [zC] + envb, xc_c)
    if envC is None: return None, "centre_steps"
    FC = ev_tk(pr['F'].t, envC, C)
    one = TK.tk_cst(P, False, 1); zero = TK.tk_cst(P, False, 0)
    ssC = slope_steps(C, pr['steps'], envC, [(zC, one)] + [(x, zero) for x in envb])
    if ssC is None: return None, "centre_slope"
    _, sl = ev_ss(pr['F'].t, ssC, C)
    A = TK.noE(TK.invCand(P, K, C.D, sl)); A = (A[0][:Kd + 1], [], 0)
    aEw = cb_up(C.cb(C.mul(A, FC)))
    for rad in rad_try:
        zB = TK.tk_ballAt(zC, rad)
        envB = cert_steps(C, pr['steps'], [zB] + envb, xc_c)
        if envB is None: continue
        ssB = slope_steps(C, pr['steps'], envB, [(zB, one)] + [(x, zero) for x in envb])
        if ssB is None: continue
        _, slB = ev_ss(pr['F'].t, ssB, C)
        kLip = cb_up(C.cb(sub(one, C.mul(A, slB))))
        if kLip < ONE and aEw + ((kLip * rad) >> P) + 1 <= rad:
            return dict(rad=rad, A=A, aEw=aEw, kLip=kLip, envB=envB, zB=zB), "ok"
    return None, "kraw aEw %.2e" % (float(aEw) / float(ONE))
