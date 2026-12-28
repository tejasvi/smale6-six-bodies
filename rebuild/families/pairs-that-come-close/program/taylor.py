"""taylor.py: Taylor models in three variables with whole number coefficients, exactly as the Lean library computes them (namespaces MixTM4, MixTM5, MixTMC6).

A real model PM(v, e, bd) is a polynomial, all its coefficients (at 2^-S) packed into one integer v with a slot of w bits for every monomial, a bound e of the error, and a bound bd of
the sum of the coefficients that guards the slots; a complex model is a pair (real part, imaginary part). Every operation gives, digit by digit, the number that the kernel gets."""
from collections import namedtuple
try: from flint import fmpz as Z          # python-flint, if it is there: the same numbers, two to three times faster
except ImportError: Z = int

PM = namedtuple('PM', 'v e bd')
WEIGHTS = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}
_MONOS, _KITS, _SUMS = {}, {}, {}

def monos(D):
    """the monomials up to degree D in the order of the library"""
    if D not in _MONOS: _MONOS[D] = [(d - i, i - j, j) for d in range(D + 1) for i in range(d + 1) for j in range(i + 1)]
    return _MONOS[D]

def nmon(D): return (D + 1) * (D + 2) * (D + 3) // 6

class Kit:
    """degree D, scale 2^-S, slots of w bits, the places of the monomials and the masks that go with them"""
    def __init__(s, D, S, w):
        s.D, s.S, s.w = D, S, w; s.w2, s.w3 = WEIGHTS[D]; s.at = [w * (a + s.w2 * b + s.w3 * c) for a, b, c in monos(D)]; one = (1 << w) - 1; n = D * s.w3 + 1; s.unit = one; s.one = Z(one)
        upto = [sum(1 << p for p, t in zip(s.at, monos(D)) if sum(t) <= d) for d in range(D + 1)]; ones = upto[D]; low = ((1 << w * n) - 1) // one; s.low = Z(low); s.o = Z(low << (w - 1)); s.wide = Z((((1 << w * (2 * n - 1)) - 1) // one) << (w - 1))
        s.degs = [Z((upto[d] - (upto[d - 1] if d else 0)) * one) for d in range(D + 1)]; s.below = [Z(u * one) for u in upto]; s.half = [Z(u << (w - 1)) for u in upto]
        s.kmask, s.koff = Z(ones * ((1 << (w - S)) - 1)), Z(ones << (w - 1 - S)); s.limit = 1 << (w - 1); s.san = Z(low << (w - 11)), Z(ones * ((1 << (w - 10)) - 1)), Z(ones << (w - 11)); s.rows = {}

def kit(D, S, w):
    if (D, S, w) not in _KITS: _KITS[D, S, w] = Kit(D, S, w)
    return _KITS[D, S, w]

def pos(n): return n if n > 0 else 0

def absolute(K, v):
    """the packed polynomial with every coefficient replaced by its absolute value"""
    z = pos(v + K.o) ^ K.o; g = (z >> (K.w - 1)) & K.low
    return (z ^ ((g << K.w) - g)) + g

def n1(K, x):
    """the sum of the absolute coefficients"""
    return int(absolute(K, x.v) % K.one)

def sums(K, x):
    """the same for every degree 0 .. D, and for all degrees from m = 0 .. D on (kept for factors that come again)"""
    key = (K.D, K.w, x.v); r = _SUMS.get(key)
    if r is None:
        a, q = absolute(K, x.v), K.one; g = [int((a & m) % q) for m in K.degs]; h = g[:]
        for d in range(K.D - 1, -1, -1): h[d] += h[d + 1]
        if len(_SUMS) > 500: _SUMS.clear()
        _SUMS[key] = r = (g, h)
    return r

def mag1(K, x): return n1(K, x) + x.e
def model(K, v, e): x = PM(v, e, 0); return PM(v, e, n1(K, x))
pzero = PM(Z(0), 0, 0); czero = (pzero, pzero)
def failed(e): return PM(Z(0), e, 0)
def pconst(K, v): return PM(Z(v), 0, abs(v)) if abs(v) < K.limit else failed(abs(v))

def plin(K, c, h, i):
    """c + h x_i"""
    b = abs(c) + abs(h)
    if K.D == 0: return PM(c, abs(h), abs(c)) if abs(c) < K.limit else failed(b)
    return PM(Z(c + (h << K.w * (1, K.w2, K.w3)[i])), 0, b) if b < K.limit else failed(b)

def padd(K, x, y): return PM(x.v + y.v, x.e + y.e, x.bd + y.bd) if x.bd + y.bd < K.limit else failed(mag1(K, x) + mag1(K, y))
def pneg(x): return PM(-x.v, x.e, x.bd)
def cadd(K, x, y): return (padd(K, x[0], y[0]), padd(K, x[1], y[1]))
def csub(K, x, y): return (padd(K, x[0], pneg(y[0])), padd(K, x[1], pneg(y[1])))
def cneg(x): return (pneg(x[0]), pneg(x[1]))
def caddErr(x, a, b): return (PM(x[0].v, x[0].e + a, x[0].bd), PM(x[1].v, x[1].e + b, x[1].bd))

def cmulC(K, x, y):
    """the product: three products of packed integers, every coefficient cut to 2^-S, the degrees above D and the cuts in the error"""
    (a, b), (c, d) = x, y; D = K.D; up = lambda z: (z + (1 << K.S) - 1) >> K.S
    if 2 * ((a.bd + b.bd) * (c.bd + d.bd)) >= K.limit:
        e = up((mag1(K, a) + mag1(K, b)) * (mag1(K, c) + mag1(K, d))); return (failed(e), failed(e))
    keep = lambda V: ((pos(V + K.wide) >> K.S) & K.kmask) - K.koff; A, B, C, E = sums(K, a), sums(K, b), sums(K, c), sums(K, d); na, nb, nc, nd = A[1][0], B[1][0], C[1][0], E[1][0]; high = lambda p, q: sum(p[0][i + 1] * q[1][D - i] for i in range(D))
    k = keep(c.v * (a.v + b.v)); cut = 2 * nmon(D)
    re = up(na * c.e + nc * a.e + nb * d.e + nd * b.e + a.e * c.e + b.e * d.e + high(A, C) + high(B, E)) + cut
    im = up(na * d.e + nd * a.e + nb * c.e + nc * b.e + a.e * d.e + b.e * c.e + high(A, E) + high(B, C)) + cut
    return (model(K, k - keep(b.v * (c.v + d.v)), re), model(K, k + keep(a.v * (d.v - c.v)), im))

def ccst(K, a, b): return (pconst(K, a << K.S), pconst(K, b << K.S))

def pcstD(K, k, e):
    """the constant k / 2^e"""
    if e <= K.S: return pconst(K, k << (K.S - e))
    r = pconst(K, (k << K.S) >> e); return PM(r.v, r.e + 1, r.bd)

def ccstD(K, a, b, e): return (pcstD(K, a, e), pcstD(K, b, e))

def csan(K, x):
    """the polynomial without its error, coefficients cut to their slots"""
    a, m, o = K.san; return tuple(model(K, (pos(p.v + a) & m) - o, 0) for p in x)

def pcast(F, T, x):
    """from kit F to kit T: the coefficients of the higher degrees go into the error"""
    if not (F.w == T.w and F.S == T.S and x.bd < T.limit): return failed(mag1(F, x))
    D = min(F.D, T.D)
    if T.D not in F.rows: F.rows[T.D] = [(F.w * (F.w2 * b + F.w3 * c), Z((1 << F.w * (D - b - c + 1)) - 1), T.w * (T.w2 * b + T.w3 * c)) for c in range(D + 1) for b in range(D - c + 1)]
    z = pos(x.v + F.o); v = sum(((z >> p) & m) << q for p, m, q in F.rows[T.D]) - T.half[D]; a = absolute(F, x.v)
    return PM(v, x.e + (int(a % F.one - (a & F.below[T.D]) % F.one) if F.D > T.D else 0), x.bd)

def ccast(F, T, x): return (pcast(F, T, x[0]), pcast(F, T, x[1]))
def coefficients(K, x): z, m, h = int(pos(x.v + K.o)), K.unit, 1 << (K.w - 1); return [((z >> p) & m) - h for p in K.at]
def middle0(K, x): return int(pos(x.v + K.o) & K.one) - (1 << (K.w - 1))

def run(K, env, rows):
    """all registers of a small program: ('v', i) variable, ('c', a, b) constant a + b i, ('a' | 's' | 'm', i, j) sum, difference, product of registers, ('n', i) negative"""
    R = []
    for r in rows:
        t = r[0]; R.append(env[r[1]] if t == 'v' else ccst(K, r[1], r[2]) if t == 'c' else cadd(K, R[r[1]], R[r[2]]) if t == 'a' else csub(K, R[r[1]], R[r[2]]) if t == 's' else cmulC(K, R[r[1]], R[r[2]]) if t == 'm' else cneg(R[r[1]]))
    return R

def hull(K, z):
    """the box round a model: middle (cr, ci) and radii (rr, ri) at 2^-S, as (cr, ci, S, rr, ri)"""
    a, b = middle0(K, z[0]), middle0(K, z[1]); d = csub(K, z, (pconst(K, a), pconst(K, b)))
    return (a, b, K.S, mag1(K, d[0]), mag1(K, d[1]))

def poly(K, x, s=0):
    """a complex polynomial from its two lists of coefficients, times 2^s"""
    return tuple(PM(Z(sum(a << p for a, p in zip(c, K.at)) << s), 0, sum(map(abs, c)) << s) for c in x)

def environment(c):
    """the 14 models of a certificate c in the kit of its slope check: the three parameters and the 11 unknowns with their radii (computed once)"""
    if '_env' not in c:
        gR, gM, cd, _ = c['cfg']; KR, KM, KC = (kit(g, c['S'], c['W']) for g in (gR, gM, cd)); X = [csan(KR, ccast(KC, KR, poly(KC, x, c['SX']))) for x in c['X']]
        c['_env'] = KM, [(plin(KM, c['pc'][t], c['h'][t], t), pzero) for t in range(3)] + [caddErr(ccast(KR, KM, X[j]), c['rad'][j], c['rad'][j + 11]) for j in range(11)]
    return c['_env']
