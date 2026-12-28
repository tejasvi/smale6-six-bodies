"""The certificate of a pair of zeros that lie close together on one box, all numbers but the radii.

Unknowns: the mean c of the two zeros (10 complex numbers), their direction v (10, one component is 1) and D = the square of
half their distance; the two zeros are c + h v and c - h v with h^2 = D.  On the box these 20 unknowns are fitted by
polynomials of degree 6 in three variables from their values at 8 x 8 x 8 nodes, and the inverse of the Jacobian by
polynomials of degree 1.  The last digits depend on numpy and on the kernels that its libraries choose (see README.md).

Three rules were in use (a letter in the table names them):  5 the usual one;  6 on an axis that begins at 0, where masses go to infinity, the
values are computed for masses up to 1e12 and carried on from there by the exact end powers;  4 Newton's method makes all its steps, without a stop,
and the best of all choices of the powers is taken, not the first good one."""
import itertools, json, math, os
import numpy as np
from long_product import long_product
LONG = long_product if os.environ.get('OPENBLAS_L2_SIZE') == '1024' else np.matmul      # setting a: sums in pieces of 256 terms also on Intel processors, whose library takes pieces of 128 in any setting
PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]; Q = {}
for q, (i, j) in enumerate(PAIRS): Q[i, j] = Q[j, i] = 4 + q


class Dual:      # a + b h with h^2 = D, and the derivatives p, r of a, b with respect to D
    __slots__ = ('a', 'b', 'p', 'r')
    def __init__(s, a, b, p=0.0, r=0.0): s.a, s.b, s.p, s.r = a, b, p, r


def mul(x, y, D): return Dual(x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a, x.p * y.a + x.a * y.p + x.b * y.b + D * (x.r * y.b + x.b * y.r), x.p * y.b + x.a * y.r + x.r * y.a + x.b * y.p)
def add(x, y): return Dual(x.a + y.a, x.b + y.b, x.p + y.p, x.r + y.r)
def sca(t, x): return Dual(t * x.a, t * x.b, t * x.p, t * x.r)


def rows(c, v, D, m):
    """the 20 equations and their Jacobian (columns c, v, D) at N points; c, v: (N, 10), D: (N,), masses m: (N, 4)"""
    N = len(D); z = [Dual(c[:, j], v[:, j]) for j in range(10)]; one = Dual(1.0, 0.0); E = np.zeros((N, 20), complex); J = np.zeros((N, 20, 21), complex)
    def put(row, f, part):
        E[:, row] = f.a; E[:, 10 + row] = f.b; J[:, row, 20] = f.p; J[:, 10 + row, 20] = f.r
        for j, g in part.items(): J[:, row, j] += g.a; J[:, 10 + row, j] += g.b; J[:, row, 10 + j] += D * g.b; J[:, 10 + row, 10 + j] += g.a
    for q, (i, j) in enumerate(PAIRS):
        r = 4 + q; O = add(one, mul(z[i], z[j], D)); R2 = mul(z[r], z[r], D); R3 = mul(R2, z[r], D); O2 = mul(O, O, D); f = add(mul(R3, O2, D), Dual(-1.0, 0.0)); g = sca(2.0, mul(R3, O, D))
        put(1 + q, f, {i: mul(g, z[j], D), j: mul(g, z[i], D), r: sca(3.0, mul(R2, O2, D))})
    f = Dual(0.0, 0.0)
    for a in range(4): f = add(f, sca(m[:, a], z[a]))
    put(0, f, {a: Dual(m[:, a] + 0j, 0 * m[:, a]) for a in range(4)})
    for n, (k, l, w) in enumerate([(1, 2, 3), (2, 1, 3), (3, 1, 2)]):
        f = Dual(0.0, 0.0); part = {}
        for sg, i, r in [(1, 0, Q[0, k]), (-1, k, Q[0, k]), (1, l, Q[k, l]), (-1, l, Q[0, l]), (1, w, Q[k, w]), (-1, w, Q[0, w])]:
            t = sg * m[:, i]; f = add(f, sca(t, mul(z[i], z[r], D))); part[i] = add(part.get(i, Dual(0.0, 0.0)), sca(t, z[r])); part[r] = add(part.get(r, Dual(0.0, 0.0)), sca(t, z[i]))
        put(7 + n, f, part)
    return E, J


X8 = np.cos((2 * np.arange(8) + 1) * math.pi / 16); NODES = np.array(list(itertools.product(X8, X8, X8)))
monomials = lambda d: [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]
values = lambda T, M: np.stack([T[:, 0] ** e[0] * T[:, 1] ** e[1] * T[:, 2] ** e[2] for e in M], 1)
M6, M1 = monomials(6), monomials(1); V6, V1 = values(NODES, M6), values(NODES, M1); FIT6, FIT1 = np.linalg.pinv(V6), np.linalg.pinv(V1)
TRIPLES = [(0, 1, 4), (0, 2, 5), (0, 3, 6), (1, 2, 7), (1, 3, 8), (2, 3, 9)]
TERMS = [[(0, 0, [0]), (0, 1, [1]), (0, 2, [2]), (0, 3, [3])], [(0, 0, [0, 4]), (0, 2, [2, 7]), (0, 3, [3, 8]), (1, 1, [1, 4]), (1, 2, [2, 5]), (1, 3, [3, 6])],
         [(0, 0, [0, 5]), (0, 1, [1, 7]), (0, 3, [3, 9]), (1, 1, [1, 4]), (1, 2, [2, 5]), (1, 3, [3, 6])], [(0, 0, [0, 6]), (0, 1, [1, 8]), (0, 2, [2, 9]), (1, 1, [1, 4]), (1, 2, [2, 5]), (1, 3, [3, 6])]]
FLOOR = 1 / 32
CLIP = 1e12


def whole(x, s): return int(round(math.ldexp(float(x), s)))
def pack(co, M, s, width):
    cur = off = 0
    for t, v in zip(M, co):
        b = width(sum(t)); q = whole(v, s); m = abs(q)
        if m >= 1 << (b - 1): raise OverflowError('field')
        cur |= ((m << 1) | (q < 0)) << off; off += b
    return cur
pack6 = lambda co: pack(co, M6, 64, lambda d: 96 if d <= 1 else 80)
pack1 = lambda co: pack(co, M1, 32, lambda d: 64)
def norm(E, q): i, j, R = TRIPLES[q]; e = E[i] + E[j]; m = np.minimum(0, e); n = 3 * E[R] + 2 * m; return -np.minimum(0, n), m
def power(G, E, t): return (np.zeros(3, int) if t[1] == 0 else G[t[1] - 1]) + sum(E[j] for j in t[2])


def newton(x, jf, m, it, stop=True):
    """Newton steps for (c, v, D) with v[jf] = 1 fixed; returns the last step relative to the size of the unknowns"""
    keep = [j for j in range(21) if j != 10 + jf]; e = np.zeros(len(x))
    for _ in range(it):
        E, J = rows(x[:, :10], x[:, 10:20], x[:, 20], m); ac = np.abs(x[:, :10]) + 1e-300; rv = (np.abs(x[:, 10:20]) / ac).max(1)[:, None]
        cs = np.concatenate([ac, np.maximum(np.abs(x[:, 10:20]), FLOOR * ac * rv), np.maximum(np.abs(x[:, 20]), 1e-6 / rv[:, 0] ** 2)[:, None]], 1)[:, keep]
        A = J[:, :, keep] * cs[:, None, :]; r = 1 / np.maximum(np.abs(A).max(2), 1e-300)
        try: dz = np.linalg.solve(A * r[:, :, None], -(E * r)[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError: return x * np.nan, e + 9e9
        x = x.copy(); x[:, keep] += dz * cs; e = np.abs(dz).max(1)
        if not np.isfinite(e).all(): break
        if stop and e.max() < 1e-12: break
    return x, e


def follow(xc, jf, lo, hi, masses, rule='5'):
    """from the centre of the box to all nodes, along power laws; returns values at the nodes, at the centre, and the powers (only used on an axis that begins at 0)"""
    al, be = (lo + hi) / 2, (hi - lo) / 2
    if rule == '4': newton = lambda *a: globals()['newton'](*a, stop=False)
    else: newton = globals()['newton']
    X0, e = newton(xc[None], jf, masses(al[None]), 8); X0 = X0[0]; El = np.zeros((10, 3), int); px = al + NODES * be
    if not np.isfinite(X0).all(): return None
    sc = lambda E, lr: np.concatenate([np.exp(lr @ E.T), np.exp(lr @ (E - E[jf]).T), np.exp(2 * lr @ E[jf].astype(float))[:, None]], 1)
    for k in range(3):
        a0 = al.copy(); x0 = X0; e1 = np.zeros((10, 3), int)
        for f in ((1, .7, .5, .35, .25, .17, .12, .08, .05, .03, .02) if lo[k] == 0 else (1,)):
            b = al.copy(); b[k] *= f; lr = np.log(b / a0)[None]; y, e = newton(x0[None] * sc(e1, lr), jf, masses(b[None]), 10)
            if not np.isfinite(y).all() or e.max() > 1e-6: break
            q = np.repeat(b[None], 2, 0); d = min(.2 * be[k], (.0005 if rule == '6' else .02) * b[k]); q[0, k] += d; q[1, k] -= d; z, _ = newton(np.repeat(y[:1], 2, 0), jf, masses(q), 8)
            with np.errstate(all='ignore'): e1[:, k] = np.nan_to_num(np.round((np.log(np.abs(z[0, :10])) - np.log(np.abs(z[1, :10]))) / (2 * d) * b[k]), nan=0, posinf=0, neginf=0).astype(int).clip(-18, 18)
            a0, x0 = b, y[0]
        El[:, k] = e1[:, k]
    full = px
    if rule == '6' and (np.asarray(lo) <= 0).any():
        px = full.copy(); mm = masses(full).max(1)
        for k in range(3):
            if lo[k] > 0: continue
            g = np.log(masses((al * np.where(np.arange(3) == k, .5, 1))[None]).max() / masses(al[None]).max()) / np.log(.5)      # power of the largest mass in x_k
            if g < -1e-9: px[:, k] = np.where(mm > CLIP, full[:, k] * np.minimum((mm / CLIP) ** (-1 / g), al[k] / full[:, k]), full[:, k]); mm = masses(px).max(1)
    lr = np.log(px / al); n = max(4, int(np.ceil(np.abs(lr).max() / .4)))
    def run(lq, nn, law):      # nn steps along log x, with the power laws as prediction or without
        x = np.repeat(X0[None], len(lq), 0); st = sc(El, lq / nn) if law else 1.0; e = np.full(len(lq), 9.0)
        for s in range(1, nn + 1):
            x, e = newton(x * st, jf, masses(al * np.exp(lq * s / nn)), 8 if s == nn else (4 if law else 3))
            if not np.isfinite(x).all(): return x, e + 9
        return x, e
    x, e = run(lr, n, True)
    if not (np.isfinite(x).all() and e.max() < 1e-8):      # more steps, tried at the eight corners first
        for more in (4, 16):
            xq, eq = run(lr[[0, 7, 56, 63, 448, 455, 504, 511]], n * more, False)
            if np.isfinite(xq).all() and eq.max() < 1e-8:
                x, e = run(lr, n * more, False)
                if np.isfinite(x).all() and e.max() < 1e-8: break
    if not (np.isfinite(x).all() and e.max() < 1e-8): return None
    if (full != px).any(): x = x * sc(El, np.log(full / px))
    return x, X0, El


def certificates(nd, lo, hi, RHO, G, masses, lims=(.5, .12, 1.2, 0)):
    """the certificates for several choices of the powers, one after the other"""
    x, X0, El = nd; al, be = (lo + hi) / 2, (hi - lo) / 2; px = al + NODES * be
    r = [be[k] / al[k] * max(1, np.abs(El[:, k]).max()) if lo[k] > 0 else 9e9 for k in range(3)]; done = set(); lx = np.log(px); m = masses(px)
    for lim in lims:
        E = El.copy()
        for k in range(3):
            if r[k] <= lim: E[:, k] = 0
        key = tuple(E.flatten())
        if key in done: continue
        done.add(key); xe = np.exp(lx @ E.T); ae = np.exp(np.log(al) @ E.T); uc = X0[:10] / ae; wr = X0[10:20] / X0[:10]; J = int(np.abs(wr).argmax()); w = np.maximum(np.abs(wr / wr[J]), FLOOR); w[J] = 1.0
        eta = x[:, :10] / (uc * xe); kap = 1 / (x[:, 10 + J] / (uc[J] * xe[:, J])); vv = x[:, 10:20] * kap[:, None]; zeta = vv / (uc * xe * w); Dn = x[:, 20] / kap ** 2; D0 = float(np.abs(Dn).max()) * 1.01 + 1e-300; ls = [l for l in range(10) if l != J]
        U = np.concatenate([eta, zeta[:, ls], (Dn / D0)[:, None]], 1); C = LONG(FIT6, U); uI = [(whole(z.real, 64), whole(z.imag, 64)) for z in uc]; ucd = np.array([complex(a, b) for a, b in uI]) / 2.0 ** 64; rh = [1.0] + [t / 2.0 ** 64 for t in RHO]; la = []
        if (np.abs(ucd) == 0).any() or D0 < 2.0 ** -40 or D0 > 2.0 ** 100: continue
        mex = [np.min([power(G, E, t) for t in ts], 0) for ts in TERMS]; lc = np.log(al)
        for ts, me in zip(TERMS, mex): la.append(1 / max(abs(np.prod([ucd[j] for j in t[2]])) * rh[t[1]] * math.exp(float(lc @ (power(G, E, t) - me))) for t in ts))
        kP = []
        for q, (i, j, R) in enumerate(TRIPLES):
            pm, mm = norm(E, q); v = max(abs(ucd[i] * ucd[j]) * math.exp(float(lc @ (E[i] + E[j] - mm))), math.exp(float(lc @ -mm))); kP.append(min(64, max(0, int(round(math.log2(v))))) if v > 1 else 0)
        Uc = V6 @ C; ze = np.ones((len(NODES), 10), complex); ze[:, ls] = Uc[:, 10:19]; _, JJ = rows(uc * xe * Uc[:, :10], uc * xe * w * ze, Uc[:, 19] * D0, m); mu = np.empty((len(NODES), 10))
        for ro, q in ((0, 0), (7, 1), (8, 2), (9, 3)): mu[:, ro] = la[q] * np.exp(-(lx @ mex[q].astype(float)))
        for q in range(6): mu[:, 1 + q] = np.exp(lx @ norm(E, q)[0].astype(float))
        col = np.concatenate([uc * xe, (uc * xe * w)[:, ls], np.full((len(NODES), 1), D0)], 1); Jc = np.concatenate([JJ[:, :, :10], JJ[:, :, [10 + l for l in ls]], JJ[:, :, 20:]], 2) * np.concatenate([mu, mu], 1)[:, :, None] * col[:, None, :]
        try: CY = LONG(FIT1, np.linalg.inv(Jc).reshape(len(NODES), -1))
        except np.linalg.LinAlgError: continue
        try:
            d = dict(G=[int(t) for q in G for t in q], E=[int(t) for q in E for t in q], rhoC=[int(t) for t in RHO], ucR=[a for a, b in uI], ucI=[b for a, b in uI], xA=[whole(t, 64) for t in al], xB=[whole(t, 64) for t in be], lam=[whole(t, 64) for t in la], degUsed=6, kP=kP,
                     wR=[whole(t, 64) for t in w], wI=[0] * 10, J=J, D0R=whole(D0, 64), D0I=0, uPolys=[z for j in range(20) for z in (pack6(C[:, j].real), pack6(C[:, j].imag))], ys=[z for i in range(400) for z in (pack1(CY[:, i].real), pack1(CY[:, i].imag))])
        except (OverflowError, ValueError): continue
        if min(d['lam']) > 0 and min(d['wR']) > 0: yield d


def pair(ask, G, RHO, x64, jf, start, rule='5'):
    """ask(line) -> answer of the program 'certificate'; x64: the box, six whole numbers / 2^64; start: 42 numbers c, v, D at its centre"""
    G = np.array(G).reshape(3, 3); T = 2.0 ** 64; LR = np.log(np.array([t / T for t in RHO])); Gf = G.astype(float)
    masses = lambda x: np.concatenate([np.ones((len(x), 1)), np.exp(LR + np.log(np.asarray(x)) @ Gf.T)], 1)
    lo, hi = np.array([x64[2 * k] / T for k in range(3)]), np.array([x64[2 * k + 1] / T for k in range(3)]); xc = np.array([complex(start[2 * i], start[2 * i + 1]) for i in range(21)])
    nd = follow(xc, jf, lo, hi, masses, rule)
    if nd is None: return None
    best = None
    for d in certificates(nd, lo, hi, RHO, G, masses):
        a = ask('pair ' + json.dumps(d)).split()
        if a[0] == '1':
            sp = float(a[1])
            if best is None or sp < best[0]: best = (sp, d)
            if sp < .3 and rule != '4': break
    if best is None: return None
    a = ask('radii ' + json.dumps(best[1]))
    return None if a.startswith('none') else dict(best[1], **json.loads(a))
