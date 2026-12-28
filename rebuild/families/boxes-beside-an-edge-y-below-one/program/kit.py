import mpmath as mp
import tk_mirror as TK
from tra1_mirror import cb_up, cb_lo2, cb_nz, cb_imNz, cb_reNeg, cb_notNonnegReal
from size import K
P = 128; Kd = 3; ONE = 1 << P; TWO_P = mp.mpf(2) ** P
mp.mp.dps = 60

def fx(x): return int(mp.nint(mp.mpf(x) * TWO_P))
def ptc(z):
    z = mp.mpc(z); a = fx(mp.re(z)); b = fx(mp.im(z)); return (max(a, 0), max(-a, 0), max(b, 0), max(-b, 0))
def ptr(x):
    a = fx(mp.mpf(x)); return (max(a, 0), max(-a, 0), 0, 0)
def cst(z): return TK.tk_ofPt(ptc(z))
add, sub, neg = TK.tk_add, TK.tk_sub, TK.tk_neg
ZERO = TK.TK0
def tk_conj(f): return TK.tk_conjData(f)
def tk_re(f): return ([[(a[0], a[1], 0, 0) for a in A] for A in f[0]], [(a[0], a[1], 0, 0) for a in f[1]], f[2])
def isqrt(n):
    x = int(mp.sqrt(n)) + 2
    while x * x > n: x -= 1
    return x
Q3 = isqrt(3 * (1 << (2 * (P - 1))))
OMG = TK.tk_ball((0, 1 << (P - 1), Q3, 0), 1)
OMG2 = TK.tk_ball((0, 1 << (P - 1), 0, Q3), 1)
TKI = TK.tk_ofPt((0, 0, 1 << P, 0))
W3 = mp.exp(2j * mp.pi / 3)

class Ctx:
    def __init__(s, D, Kv): s.D = D; s.Kv = Kv
    def mul(s, f, g): return TK.tk_mul(P, s.Kv, s.D, f, g)
    def cb(s, f): return TK.tk_toCB(P, s.D, f)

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

def ew_sign(S, f, sg):

    acc = f['P'] if sg[0] > 0 else S.neg(f['P'])
    acc = S.add(acc, f['Q'] if sg[1] > 0 else S.neg(f['Q']))
    return S.add(acc, f['R'] if sg[2] > 0 else S.neg(f['R']))

SIGNS = [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1)]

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

def cert_steps(Cx, steps, env, cands):
    env = list(env)
    for (kind, R), cand in zip(steps, cands):
        x = cert_step(Cx, kind, ev_tk(R.t, env, Cx), cand)
        if x is None: return None
        env.append(x)
    return env

def slope_steps(Cx, steps, envT, ssEnv):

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

