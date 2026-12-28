"""end_kit.py: the parts that all four kinds of boxes share.  The parameters of a box are t and g (a2 = 1 - t^4 + i g t^2), or two other ones that give them.
E: expressions as in the Lean files (TTR41CX.T1.Ex), evaluated on numbers (ev_c), on Taylor models (ev_tk) and with their slopes (ev_ss).
base_tk: the quantities that depend on the parameters only.  PROGS: for each family of solutions the unknown z, the steps that give s, v and the u's from it, and the equation F = 0.
newton, track: a solution at the centre and at 81 points of the box, polynomials of degree 6 through them.  krawczyk: the radius of a tube in which there is exactly one solution."""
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

# ---------------- base program ----------------
# env0: 0 t, 1 g, 2 ii, 3 om, 4 om2; base steps 5 n3, 6 in1, 7 in3, 8 iS, 9 iden, 10 imu2A2, 11 rA, 12 r3
bt, bg, bii, bom, bom2 = V(0), V(1), V(2), V(3), V(4)
bn3, bin1, bin3, biS, biden, bimu, brA, br3 = (V(i) for i in range(5, 13))
bt2 = bt * bt; bt4 = bt2 * bt2; bg2 = bg * bg
ba2 = 1 - bt4 + bii * bg * bt2
bA2 = ba2 * ba2
bn1 = (2 * bg2 - 3) + bt4 * ((bg2 * bg2 - 4 * bg2 + 6) + bt4 * ((2 * bg2 - 4) + bt4))
bn2 = (3 - bg2) + bt4 * ((-(bg2 * bg2) + 6 * bg2 - 9) + bt4 * ((bg2 * bg2 - 6 * bg2 + 10) + bt4 * ((2 * bg2 - 5) + bt4)))
bqq = bg2 + bt4 * ((3 * (bg2 * bg2) - 10 * bg2 + 9) + bt4 * ((bg2 * bg2 * bg2 - 6 * (bg2 * bg2) + 18 * bg2 - 18)
      + bt4 * ((3 * (bg2 * bg2) - 12 * bg2 + 15) + bt4 * ((3 * bg2 - 6) + bt4))))
brad3 = (1 - bt4) * bg2 * bqq * bqq
bmu2 = bn2 * bin1
bA3 = -((bn1 + bn2 * bA2) * bin3)

# ---- polynomials in (T, G) = (t^4, g^2) with integer coefficients: {(i, j): c} = sum c T^i G^j ----
def pmul(a, b):
    out = {}
    for (i1, j1), c1 in a.items():
        for (i2, j2), c2 in b.items():
            k = (i1 + i2, j1 + j2); out[k] = out.get(k, 0) + c1 * c2
    return {k: c for k, c in out.items() if c != 0}
def padd(a, b, sb=1):
    out = dict(a)
    for k, c in b.items(): out[k] = out.get(k, 0) + sb * c
    return {k: c for k, c in out.items() if c != 0}
PN1 = {(0, 1): 2, (0, 0): -3, (1, 2): 1, (1, 1): -4, (1, 0): 6, (2, 1): 2, (2, 0): -4, (3, 0): 1}
PN2 = {(0, 0): 3, (0, 1): -1, (1, 2): -1, (1, 1): 6, (1, 0): -9, (2, 2): 1, (2, 1): -6, (2, 0): 10, (3, 1): 2, (3, 0): -5, (4, 0): 1}
PQQ = {(0, 1): 1, (1, 2): 3, (1, 1): -10, (1, 0): 9, (2, 3): 1, (2, 2): -6, (2, 1): 18, (2, 0): -18, (3, 2): 3, (3, 1): -12,
       (3, 0): 15, (4, 1): 3, (4, 0): -6, (5, 0): 1}
PN12 = padd(PN1, PN2)
PRAD = pmul(pmul({(0, 0): 1, (1, 0): -1}, {(0, 1): 1}), pmul(PQQ, PQQ))          # n3^3 = (1 - T) G q^2
PDIFF = padd(PRAD, pmul(pmul(PN12, PN12), PN12), -1)                             # n3^3 - (n1 + n2)^3
assert all(i >= 1 for (i, j) in PDIFF), "n3^3 - (n1+n2)^3 not divisible by T"
PXI = {(i - 1, j): c for (i, j), c in PDIFF.items()}                              # Xi = (n3^3 - (n1+n2)^3) / T
def ex_of_poly(pd, T, G):
    """Horner in T, inner Horner in G (integer coefficients)."""
    imax = max(i for i, j in pd)
    def inner(i):
        cs = {j: c for (ii, j), c in pd.items() if ii == i}
        if not cs: return _e(0)
        jmax = max(cs); acc = _e(cs.get(jmax, 0))
        for j in range(jmax - 1, -1, -1): acc = acc * G + cs.get(j, 0)
        return acc
    acc = inner(imax)
    for i in range(imax - 1, -1, -1): acc = acc * T + inner(i)
    return acc
bXi = ex_of_poly(PXI, bt4, bg2)
biD = V(13)
BASE_STEPS = [('cbrt', brad3), ('inv', bn1), ('inv', bn3), ('inv', bn1 + bn2 + bn3), ('inv', bn1 * ba2 + bn2),
              ('inv', bmu2 * bA2), ('rsqrt', bA2 * bA3), ('rsqrt', bA3), ('inv', bn3 * bn3 + bn3 * (bn1 + bn2) + (bn1 + bn2) * (bn1 + bn2))]
bma2 = bt2 - bii * bg                       # (1 - a2) = t^2 ma2
beh = bma2 * (1 + ba2)                      # (1 - A2) = t^2 eh
be2 = -beh                                  # A2 - 1 = t^2 e2
be3 = (bt2 * bXi * biD + bn2 * beh) * bin3   # A3 + 1 = t^2 e3
bXq = bXi * biD * bin3                      # n3 - n1 - n2 = t^4 Xi iD;  (n3 - n1 - n2) / n3 = t^4 bXq
bB1 = 3 * (-(beh * (bA2 + 1) * be3) + (1 + bmu2) * bXq - beh * bmu2 * bt2 * bXq)
bPsh = bB1 + bA2 * bA2 * be3 * (-(3 * be3) + bt2 * be3 * be3) \
       + bmu2 * (be2 + be3) * (3 * (be2 - be3) + bt2 * (be2 * be2 - be2 * be3 + be3 * be3))   # Psi = t^4 Psh
NAMES = ['t', 't2', 't3', 't4', 't6', 'g', 'a2', 'A2', 'eh', 'mu2', 'mu3', 'w1', 'w2', 'w3', 'A3', 'a3', 'imu2A2',
         'sMp', 'sMm', 'vUp', 'vUm', 'om', 'om2', 'ma2', 'Psh']
BASE_EX = [bt, bt2, bt * bt2, bt4, bt2 * bt4, bg, ba2, bA2, beh, bmu2, bn3 * bin1,
           bn1 * biS, bn2 * biS, bn3 * biS, bA3, -((bn3 * ba2) * biden), bimu, bA3 * brA, -(bA3 * brA), bA3 * br3,
           -(bA3 * br3), bom, bom2, bma2, bPsh]

def base_pt(t, g):
    t2 = t * t; t4 = t2 * t2
    a2 = mp.mpc(1 - t4, g * t2); A2 = a2 * a2
    env0 = [t, g, mp.mpc(0, 1), W3, W3 * W3]
    n1 = ev_c(bn1.t, env0); n2 = ev_c(bn2.t, env0); rad3 = ev_c(brad3.t, env0)
    n3 = mp.cbrt(mp.re(rad3))
    A3 = -(n1 + n2 * A2) / n3
    rA = 1 / mp.sqrt(A2 * A3); r3 = 1 / mp.sqrt(A3)
    xs = [n3, 1 / n1, 1 / n3, 1 / (n1 + n2 + n3), 1 / (n1 * a2 + n2), 1 / (n2 / n1 * A2), rA, r3,
          1 / (n3 * n3 + n3 * (n1 + n2) + (n1 + n2) ** 2)]
    env = env0 + xs
    b = {n: ev_c(e.t, env) for n, e in zip(NAMES, BASE_EX)}
    b['n1'] = n1; b['n3'] = n3; b['xs'] = xs
    mu2 = b['mu2']
    b['Psi'] = A2 ** 2 * (A3 ** 3 + 1) + mu2 * (A3 ** 3 + A2 ** 3)       # check value: Psi = t^4 Psh
    return b

def base_tk(tc, h, gc, hg):
    """TK base env (23 models) on |X| <= h, |Y| <= h with t = tc + X, g = gc + (hg/h) Y; plus the base step candidates."""
    D = (fx(h), fx(h), []); C = Ctx(D, K)
    t = add(cst(tc), ([[(0, 0, 0, 0)], [(ONE, 0, 0, 0), (0, 0, 0, 0)]], [], 0))
    g = add(cst(gc), ([[(0, 0, 0, 0)], [(0, 0, 0, 0), ptr(mp.mpf(hg) / h)]], [], 0))
    env = [t, g, TKI, OMG, OMG2]
    # candidates: real cube root by a grid fit, inverses by invCand, rsqrt by a grid fit
    pts = [base_pt(mp.mpf(tc) + h * a, mp.mpf(gc) + hg * c) for a, c in GRID]
    cands = []
    for k, (kind, R) in enumerate(BASE_STEPS):
        Rv = ev_tk(R.t, env, C)
        if kind == 'inv': cand = inv_cand(C, Rv)
        else: cand = fit([q['xs'][k] for q in pts], h, real=(kind == 'cbrt'))
        x = cert_step(C, kind, Rv, cand)
        if x is None: return None, "base_step_%d" % k
        cands.append(cand); env.append(x)
    benv = [ev_tk(e.t, env, C) for e in BASE_EX]
    return dict(D=D, C=C, env=benv, cands=cands, b0=base_pt(mp.mpf(tc), mp.mpf(gc))), "ok"

# ---------------- cluster programs (env: 0 = z, 1..23 = base, then steps) ----------------
IX = {n: i + 1 for i, n in enumerate(NAMES)}
B = {n: V(i) for n, i in IX.items()}
z = V(0)
t, t2, t3, t4, t6, g, a2, A2, eh, mu2, mu3, w1, w2, w3, A3, a3, imu2A2, sMp, sMm, vUp, vUm, om, om2, ma2, Psh = (B[n] for n in NAMES)
NB = len(NAMES) + 1
OMS = {1: om, 2: om2}

def T13r(v): return -((1 - A3) * (A3 - v * v))
def T23r(s): return -((A2 - A3) * (A3 - A2 * s * s))

def prog(kind):
    """returns dict: steps (primary), F, rot (extra steps for k = 1, 2), sv (SV entry builder), sexp (s as Ex), comps."""
    if kind == 'S':
        s = t3 * z
        steps = [('cbrt', -(mu2 * A2 * s ** 3 + mu3 * A3))]
        v = V(NB)
        steps += [('rsqrt', eh * (A2 * s ** 2 - v ** 2)), ('rsqrt', T13r(v)), ('rsqrt', T23r(s))]
        U12, u13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = a3 * z * v ** 3 * (A2 * A2 * s ** 2 - v ** 2) * U12 ** 3 - a2 * v ** 3 * (A3 * A3 - v ** 2) * u13 ** 3 \
            + s * v ** 2 * (A3 * A3 - A2 * A2 * s ** 2) * u23 ** 3
        nx = NB + 4
        rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', eh * (A2 * s ** 2 - vk ** 2)), ('rsqrt', T13r(vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, U, u = (v, U12, u13) if k == 0 else rv[k]
            return dict(s=(z, 3), v=(vk, 0), u12=(U, -1), u13=(u, 0), u23=(u23, 0), D12=(A2 * A2 * t6 * z ** 2 - vk ** 2, 0),
                        D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - A2 * A2 * t6 * z ** 2, 0), N3h=(-(A2 * (v ** 3 - s ** 3)), 0))
        comps = dict(v=v, U12=U12, u13=u13, u23=u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=s, comps=comps, refs=['v', 'U12', 'u13', 'u23'])
    if kind == 'V0':
        v = t3 * z
        steps = [('cbrt', -((v ** 3 + mu3 * A3) * imu2A2))]
        s = V(NB)
        steps += [('rsqrt', eh * (A2 * s ** 2 - v ** 2)), ('rsqrt', T13r(v)), ('rsqrt', T23r(s))]
        U12, u13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = a3 * s * z ** 3 * (A2 * A2 * s ** 2 - v ** 2) * U12 ** 3 - t3 * a2 * z ** 3 * (A3 * A3 - v ** 2) * u13 ** 3 \
            + s * z ** 2 * (A3 * A3 - A2 * A2 * s ** 2) * u23 ** 3
        nx = NB + 4
        rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', eh * (A2 * s ** 2 - vk ** 2)), ('rsqrt', T13r(vk))]
            rv[k] = (OMS[k] * z, vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            zk, vk, U, u = (z, v, U12, u13) if k == 0 else rv[k]
            return dict(s=(s, 0), v=(zk, 3), u12=(U, -1), u13=(u, 0), u23=(u23, 0), D12=(A2 * A2 * s ** 2 - vk ** 2, 0),
                        D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - A2 * A2 * s ** 2, 0), N3h=(-(A2 * (v ** 3 - s ** 3)), 0))
        comps = dict(s=s, U12=U12, u13=u13, u23=u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=s, comps=comps, refs=['s', 'U12', 'u13', 'u23'])
    if kind in ('Mp', 'Mm'):
        sM = sMp if kind == 'Mp' else sMm
        s = sM + t2 * z
        steps = [('cbrt', -(mu2 * A2 * s ** 3 + mu3 * A3))]
        v = V(NB)
        steps += [('rsqrt', eh * (A2 * s ** 2 - v ** 2)), ('rsqrt', T13r(v)), ('rsqrt', (A2 - A3) * A2 * z * (2 * sM + t2 * z))]
        U12, u13, U23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = a3 * s * v ** 3 * (A2 * A2 * s ** 2 - v ** 2) * U12 ** 3 - t3 * a2 * v ** 3 * (A3 * A3 - v ** 2) * u13 ** 3 \
            + s * v ** 2 * (A3 * A3 - A2 * A2 * s ** 2) * U23 ** 3
        nx = NB + 4
        rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', eh * (A2 * s ** 2 - vk ** 2)), ('rsqrt', T13r(vk))]
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            vk, U, u = (v, U12, u13) if k == 0 else rv[k]
            return dict(s=(s, 0), v=(vk, 0), u12=(U, -1), u13=(u, 0), u23=(U23, -1), D12=(A2 * A2 * s ** 2 - vk ** 2, 0),
                        D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - A2 * A2 * s ** 2, 0), N3h=(-(A2 * (v ** 3 - s ** 3)), 0))
        comps = dict(v=v, U12=U12, u13=u13, U23=U23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=s, comps=comps, refs=['v', 'U12', 'u13', 'U23'])
    if kind in ('Up', 'Um'):
        vU = vUp if kind == 'Up' else vUm
        v = vU + t2 * z
        steps = [('cbrt', -((v ** 3 + mu3 * A3) * imu2A2))]
        s = V(NB)
        steps += [('rsqrt', eh * (A2 * s ** 2 - v ** 2)), ('rsqrt', (1 - A3) * z * (2 * vU + t2 * z)), ('rsqrt', T23r(s))]
        U12, U13, u23 = V(NB + 1), V(NB + 2), V(NB + 3)
        F = a3 * s * v ** 3 * (A2 * A2 * s ** 2 - v ** 2) * U12 ** 3 - a2 * v ** 3 * (A3 * A3 - v ** 2) * U13 ** 3 \
            + t3 * s * v ** 2 * (A3 * A3 - A2 * A2 * s ** 2) * u23 ** 3
        nx = NB + 4
        rot = []; rv = {}
        for k in (1, 2):
            vk = OMS[k] * v
            rot += [('rsqrt', eh * (A2 * s ** 2 - vk ** 2)), ('rsqrt', T13r(vk))]       # u13' unscaled
            rv[k] = (vk, V(nx), V(nx + 1)); nx += 2
        def sv(k):
            if k == 0:
                return dict(s=(s, 0), v=(v, 0), u12=(U12, -1), u13=(U13, -1), u23=(u23, 0), D12=(A2 * A2 * s ** 2 - v ** 2, 0),
                            D13=(A3 * A3 - v ** 2, 0), D23=(A3 * A3 - A2 * A2 * s ** 2, 0), N3h=(-(A2 * (v ** 3 - s ** 3)), 0))
            vk, U, u = rv[k]
            return dict(s=(s, 0), v=(vk, 0), u12=(U, -1), u13=(u, 0), u23=(u23, 0), D12=(A2 * A2 * s ** 2 - vk ** 2, 0),
                        D13=(A3 * A3 - vk ** 2, 0), D23=(A3 * A3 - A2 * A2 * s ** 2, 0), N3h=(-(A2 * (v ** 3 - s ** 3)), 0))
        comps = dict(s=s, U12=U12, U13=U13, u23=u23)
        return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=s, comps=comps, refs=['s', 'U12', 'U13', 'u23'])
    if kind in LKINDS:
        return progL(*LKINDS[kind])
    raise ValueError(kind)

def tp(n):
    """t^n as a product of the base powers t6, t4, t3, t2, t."""
    if n == 0: return _e(1)
    parts = []
    while n >= 6: parts.append(t6); n -= 6
    for e, b in ((4, t4), (3, t3), (2, t2), (1, t)):
        if n >= e: parts.append(b); n -= e
    acc = parts[0]
    for b in parts[1:]: acc = acc * b
    return acc

def progL(lam, m, mode):
    """L charts: r = v / s = lam A2 + t^m z, s^3 = -mu3 A3 / (r^3 + mu2 A2), U12 = t^2 u12.
    mode 'gen' (m = 6): EwClean = F.  mode 'd' (m = 8; class u13 = lam u23): EwClean = t^2 F, with
      u13 - lam u23 = t^2 dh (dh = Nh iw, T23 - T13 = t^2 Nh) and lam Q + R = t^2 v^2 s H0.
    mode 'om' (lam = 1, m = 10; s -> 1, class u13 = -u23): EwClean = t^4 F with D23 = t^4 Kh (Psi = t^4 Psh).
    mode 'op' (lam = 1, m = 12; s -> 1, class u13 = u23): EwClean = t^6 F."""
    tm = tp(m); tm2 = tp(m - 2)
    r = lam * A2 + tm * z
    w = z * (2 * lam * A2 + tm * z)                      # r^2 - A2^2 = t^m w
    steps = [('inv', r ** 3 + mu2 * A2)]
    ir = V(NB)
    steps += [('cbrt', -(mu3 * A3 * ir))]
    s = V(NB + 1); v = r * s
    steps += [('rsqrt', eh * s ** 2 * (A2 * eh - tm2 * w)), ('rsqrt', T13r(v)), ('rsqrt', T23r(s))]
    U12, u13, u23 = V(NB + 2), V(NB + 3), V(NB + 4)
    nx = NB + 5
    refs = ['ir', 's', 'U12', 'u13', 'u23']
    iq = iw = None
    if mode in ('om', 'op'):
        steps += [('inv', A3 * A3 - A3 * A2 * s + A2 * A2 * s ** 2)]; iq = V(nx); nx += 1; refs.append('iq')
    if mode in ('d', 'op'):
        steps += [('inv', T13r(v) * T23r(s) * (u13 + lam * u23))]; iw = V(nx); nx += 1; refs.append('iw')
    K = A3 * A3 - A2 * A2 * s ** 2
    Phat = -(a3 * s ** 3 * v ** 3 * w * U12 ** 3)            # P u12^3 = t^(m-6) Phat
    Qf = -(a2 * v ** 3 * (A3 * A3 - v ** 2))
    if mode in ('om', 'op'):
        rho = ir * (A3 ** 3 * tp(m - 4) * z * (3 * A2 * A2 + 3 * A2 * tm * z + tm * tm * z ** 2) + A2 * Psh)   # A3^3 + A2^3 s^3 = t^4 rho
        Kh = (A3 - A2 * s) * rho * iq                                                                     # D23 = t^4 Kh
        D13h = Kh - tp(m - 4) * w * s ** 2                                                                # D13 = t^4 D13h
    if mode in ('d', 'op'):
        Nh = eh * A3 * (1 - A2 * s ** 2) - (1 - A3) * s ** 2 * tm2 * w                                    # T23 - T13 = t^2 Nh
        dh = Nh * iw                                                                                      # u13 - lam u23 = t^2 dh
        qsum = u13 ** 2 + lam * u13 * u23 + u23 ** 2
    if mode == 'gen':
        F = Phat + Qf * u13 ** 3 + s * v ** 2 * K * u23 ** 3
        d13sv, d23sv = (A3 * A3 - v ** 2, 0), (K, 0)
    elif mode == 'd':
        H0 = K * ma2 * (1 + a2 + a2 ** 2) - lam * a2 * tm2 * z * K + (a2 ** 3 + lam * a2 * tm * z) * tm2 * w * s ** 2
        F = Phat + Qf * dh * qsum + v ** 2 * s * H0 * u23 ** 3
        d13sv, d23sv = (A3 * A3 - v ** 2, 0), (K, 0)
    elif mode == 'om':
        F = Phat - a2 * v ** 3 * D13h * u13 ** 3 + s * v ** 2 * Kh * u23 ** 3
        d13sv, d23sv = (D13h, 4), (Kh, 4)
    else:
        H1 = Kh * ma2 * (1 + a2 + a2 ** 2) - a2 * tm2 * z * Kh + (a2 ** 3 + a2 * tm * z) * tp(m - 6) * w * s ** 2
        F = Phat - a2 * v ** 3 * D13h * dh * qsum + v ** 2 * s * H1 * u23 ** 3
        d13sv, d23sv = (D13h, 4), (Kh, 4)
    rot = []; rv = {}
    for k in (1, 2):
        vk = OMS[k] * v
        rk2 = OMS[3 - k] * r * r                         # (om^k r)^2 = om^(2k) r^2
        rot += [('rsqrt', eh * s ** 2 * (A2 - rk2)), ('rsqrt', T13r(vk))]          # U12' = t u12'
        rv[k] = (vk, rk2, V(nx), V(nx + 1)); nx += 2
    if lam == 1:
        n3sv = (-(A2 * s ** 3 * (tm2 * (3 * A2 * A2 * z + 3 * A2 * tm * z ** 2 + tm * tm * z ** 3) - eh * (A2 * A2 + A2 + 1))), 2)
    else:
        n3sv = (-(A2 * (v ** 3 - s ** 3)), 0)
    def sv(k):
        if k == 0:
            return dict(s=(s, 0), v=(v, 0), u12=(U12, -2), u13=(u13, 0), u23=(u23, 0), D12=(-(s ** 2 * w), m),
                        D13=d13sv, D23=d23sv, N3h=n3sv)
        vk, rk2, U, u = rv[k]
        return dict(s=(s, 0), v=(vk, 0), u12=(U, -1), u13=(u, 0), u23=(u23, 0), D12=(s ** 2 * (A2 * A2 - rk2), 0),
                    D13=(A3 * A3 - vk ** 2, 0), D23=d23sv, N3h=n3sv)
    comps = dict(s=s, U12=U12, u13=u13, u23=u23)
    return dict(steps=steps, F=F, rot=rot, sv=sv, sexp=s, comps=comps, refs=refs, lam=lam, m=m, mode=mode)

LKINDS = {'L1': (1, 6, 'gen'), 'L2': (-1, 6, 'gen'), 'L1d': (1, 8, 'd'), 'L2d': (-1, 8, 'd'),
          'L1om': (1, 10, 'om'), 'L1op': (1, 12, 'op')}
KINDS = ['S', 'V0', 'Mp', 'Mm', 'Up', 'Um'] + list(LKINDS)
PROGS = {k: prog(k) for k in KINDS}

# ---------------- values with a scale: (x, e) = t^e x ----------------
class SVC:
    def __init__(s, C, tT): s.C = C; s.tT = tT; s.pw = {0: TK.tk_cst(P, False, 1), 1: tT}
    def tpow(s, n):
        if n not in s.pw: s.pw[n] = s.C.mul(s.tT, s.tpow(n - 1))
        return s.pw[n]
    def add(s, a, b):
        if a[1] <= b[1]: return (add(a[0], s.C.mul(s.tpow(b[1] - a[1]), b[0])), a[1])
        return (add(s.C.mul(s.tpow(a[1] - b[1]), a[0]), b[0]), b[1])
    def neg(s, a): return (neg(a[0]), a[1])
    def sub(s, a, b): return s.add(a, s.neg(b))
    def mul(s, a, b): return (s.C.mul(a[0], b[0]), a[1] + b[1])
    def pow(s, a, n):
        if n == 0: return (TK.tk_cst(P, False, 1), 0)
        if n == 1: return a
        return s.mul(a, s.pow(a, n - 1))
    def cst(s, n): return (TK.tk_cst(P, n < 0, abs(n)), 0)
    def conj(s, a): return (tk_conj(a[0]), a[1])
    def re(s, a): return (tk_re(a[0]), a[1])

class Kills:
    """the four quantities whose sign or argument excludes a true point: N5 conj(N3) (not real, or negative) and E3 (not real and >= 0), Hol (negative); q: values a2 a3 A2 A3 w1 w2 w3 omA2 omA3 s v u12 u13 u23 N3h; computed when they are asked for"""
    def __init__(s, S, q):
        M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow; s.S = S; s.q = q; ss, v = q['s'], q['v']
        s.W12 = M(M(Pw(q['a2'], 3), Pw(ss, 3)), Pw(q['u12'], 3)); s.W13 = M(Pw(q['a3'], 3), Pw(q['u13'], 3)); s.W23 = M(M(M(Pw(q['a2'], 3), Pw(q['a3'], 3)), Pw(ss, 3)), Pw(q['u23'], 3)); s.v3 = Pw(v, 3); s._e3 = s._n = s._h = None
    def n5n3c(s):
        if s._n is None:
            S = s.S; M = S.mul; Ad = S.add; q = s.q
            N5 = Ad(Ad(S.neg(M(M(M(q['A3'], q['omA2']), s.v3), s.W12)), M(M(M(q['A2'], q['omA3']), s.v3), s.W13)), M(S.sub(q['A3'], q['A2']), s.W23)); s._n = M(N5, S.conj(q['N3h']))
        return s._n
    def e3(s):
        if s._e3 is None:
            S = s.S; M = S.mul; Ad = S.add; Sb = S.sub; Pw = S.pow; q = s.q; x, v, N3 = q['s'], q['v'], q['N3h']
            Z1 = Ad(Ad(M(M(q['omA2'], s.W12), Sb(M(q['w2'], N3), M(M(q['w3'], q['A3']), s.v3))), M(M(M(M(q['w3'], q['A2']), q['omA3']), Pw(x, 3)), s.W13)), M(M(q['w3'], Sb(q['A3'], q['A2'])), s.W23))
            C1 = Ad(Ad(M(q['w1'], Pw(x, 2)), M(q['w2'], Pw(v, 2))), M(q['w3'], M(Pw(x, 2), Pw(v, 2)))) if 'C1' not in q else q['C1']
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

def base_env_pt(b): return [b[n] for n in NAMES]

def resid_pt(pr, b, zval, refs):
    env = [zval] + base_env_pt(b)
    xs = run_steps_pt(pr['steps'], env, refs)
    return ev_c(pr['F'].t, env), xs, env

def newton(pr, b, zval, refs, it=80):
    for _ in range(it):
        Fv, xs, _ = resid_pt(pr, b, zval, refs)
        hh = mp.mpf(10) ** -25 * max(1, abs(zval))
        F1, _, _ = resid_pt(pr, b, zval + hh, xs); F0, _, _ = resid_pt(pr, b, zval - hh, xs)
        dz = Fv / ((F1 - F0) / (2 * hh)); zval -= dz; refs = xs
        if abs(dz) < mp.mpf(10) ** -45 * max(1, abs(zval)): break
    return zval, refs

def full_pt(pr, b, zval, refs, rrefs):
    env = [zval] + base_env_pt(b)
    xs = run_steps_pt(pr['steps'], env, refs)
    rx = run_steps_pt(pr['rot'], env, rrefs)
    return xs, rx

def track(pr, tc, h, gc, hg, z0, refs0, rrefs0):
    pts = sorted(range(len(GRID)), key=lambda i: GRID[i][0] ** 2 + GRID[i][1] ** 2)
    sol = {}
    for i in pts:
        a, c = GRID[i]; b = base_pt(tc + h * a, gc + hg * c)
        if sol:
            j = min(sol, key=lambda j: (GRID[j][0] - a) ** 2 + (GRID[j][1] - c) ** 2); zs, rs, rr = sol[j]
        else:
            zs, rs, rr = z0, refs0, rrefs0
        zn, xs = newton(pr, b, zs, rs)
        _, rx = full_pt(pr, b, zn, xs, rr)
        sol[i] = (zn, xs, rx)
    zf = fit([sol[i][0] for i in range(len(GRID))], h)
    xf = [fit([sol[i][1][j] for i in range(len(GRID))], h) for j in range(len(pr['steps']))]
    rf = [fit([sol[i][2][j] for i in range(len(GRID))], h) for j in range(len(pr['rot']))]
    return zf, xf, rf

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

def class_kills(pr, BT, envD):
    """which of the four tests excludes the solution, for both signs of the u's"""
    C = BT['C']; S = SVC(C, BT['env'][0]); q = {n: (BT['env'][IX[n] - 1], 0) for n in ('a2', 'a3', 'A2', 'A3', 'w1', 'w2', 'w3')}
    q['omA2'] = (BT['env'][IX['eh'] - 1], 2); q['omA3'] = (sub(TK.tk_cst(P, False, 1), BT['env'][IX['A3'] - 1]), 0)
    for n, (ex, e) in pr['sv'](0).items(): q[n] = (ev_tk(ex.t, envD, C), e)
    return Kills(S, q).first(('e3d', 'holder', 'imNz', 'reNeg'))
