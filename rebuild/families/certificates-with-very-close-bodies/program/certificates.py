"""certificates.py: one certificate of a file FarE6C1.B70.<name>_c<number>: the numbers out of a box of masses and the solution at its centre, and the text

Far out two or three bodies are very close to each other. The box has three coordinates w, s, q, each a power of a variable x1, x2, x3 that runs through an interval;
the ten unknowns are written as c_j x^E_j (1 + ..), so that they stay bounded up to the ends s = 0 and q = 0. The solution is followed by Newton steps from the
centre to 343 points of the box, a least squares fit gives polynomials of degree six, a second one the inverse of the linear part. All is rounded to whole numbers;
the rows of the equations with these constants are then worked out exactly."""
import itertools, math
import numpy as np

try:
    fma = math.fma
except AttributeError:                              # before Python 3.13
    from fractions import Fraction
    fma = lambda a, b, c: float(Fraction(a) * Fraction(b) + Fraction(c))

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
MON = sorted([e for e in itertools.product(range(7), repeat=3) if sum(e) <= 6], key=lambda e: (sum(e), e))
_c = [math.cos((2 * k + 1) * math.pi / 14) for k in range(7)]
NODES = np.array(list(itertools.product(_c, repeat=3)))
FIT = np.linalg.pinv(np.array([[x[0] ** e[0] * x[1] ** e[1] * x[2] ** e[2] for e in MON] for x in NODES]))
# the two systems of coordinates: exponents of x1, x2, x3 in w, s, q; masses at (s, q, w)
FORM = {'N1': (2.0, 1.0, 1.0), 'N3': (2.0, 1.0, 3.0), 'C': (2.0, 0.5, 3.0)}


def masses(form, s, q, w):
    if form == 'C':
        m1, m2 = s ** -2.0, s ** -6.0 * q ** -2.0
    else:
        m1 = s ** -2
        m2 = m1 / q ** 2
    return np.stack([m1, m2, m2 / w], 1)


# ---- the equations in the chart of the close bodies: body r close to the bodies in Q, sums of coefficient x product of factors^power ----------------------
def mon(c, m=(0, 0, 0), **k):
    u = [0] * 10
    for j, p in k.items():
        u[int(j[1:])] = p
    return [(complex(c), tuple(m), tuple(u))]


def times(a, b):
    return [(x[0] * y[0], tuple(p + q for p, q in zip(x[1], y[1])), tuple(p + q for p, q in zip(x[2], y[2]))) for x in a for y in b]


def simple(a):
    d = {}
    for c, m, u in a:
        d[(m, u)] = d.get((m, u), 0) + c
    return [(c, m, u) for (m, u), c in d.items() if abs(c) > 1e-14]


ONE = mon(1)
U = lambda j, p=1: mon(1, **{'u%d' % j: p})
MASS = lambda i: mon(1) if i == 0 else mon(1, tuple(int(k == i - 1) for k in range(3)))
minus = lambda a: [(-t[0], t[1], t[2]) for t in a]
SYSTEM = {}


def system(form, r, Q):
    """the ten equations; in the forms N the last two are differences to the one before them, where a large common part drops out"""
    if (form == 'C', r, Q) in SYSTEM:
        return SYSTEM[form == 'C', r, Q]
    D, at = U(r), lambda x, z: 4 + PAIRS.index((min(x, z), max(x, z)))
    D2, num = simple(times(D, D)), lambda j: (U(j) + minus(ONE)) if j in Q else U(j)
    W = [times(MASS(i), num(i)) if i in Q else simple(times(MASS(i), D2)) if i == r else times(times(MASS(i), num(i)), D) for i in range(4)]
    R = [[(1, [(w, 1)]) for w in W]]
    for q, (i, j) in enumerate(PAIRS):
        d = lambda j: D if j == r else num(j)
        P, k = times(d(i), d(j)), 0
        if i in Q and j in Q:
            O, k = simple(D2 + P), 4
        elif i == r and j in Q or j == r and i in Q:
            O = U(j if i == r else i)
        elif i in Q or j in Q:
            O, k = D + P, 2
        else:
            O = simple(ONE + P)
        R.append([(1, [(U(4 + q), 3), (O, 2)]), (-1, [(D, k)] if k else [])])
    for k, l, m in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
        R.append([(1, [(W[0], 1), (U(at(0, k)), 1)]), (-1, [(W[k], 1), (U(at(0, k)), 1)]), (1, [(W[l], 1), (U(at(k, l)), 1)]), (-1, [(W[l], 1), (U(at(0, l)), 1)]),
                  (1, [(W[m], 1), (U(at(k, m)), 1)]), (-1, [(W[m], 1), (U(at(0, m)), 1)])])
    if form != 'C':
        plus = lambda k: [t for t in R[k] if t[0] == 1]
        first = [(-1, fs) for _, fs in plus(7)]
        R = R[:8] + [plus(8) + first, plus(9) + first]
    SYSTEM[form == 'C', r, Q] = R
    return R


def values(S, y, m):
    """rows and Jacobian at n points, each row divided by its largest term"""
    n = len(y)
    one, lm, seen = np.ones(n, complex), np.log(m), {}

    def factor(fm):
        k = id(fm)
        if k not in seen:
            v, d, b = np.zeros(n, complex), {}, np.zeros(n)
            for c, me, u in fm:
                w = c * np.exp(lm @ np.array(me, float)) if any(me) else c * one
                t = w.copy()
                for j in range(10):
                    if u[j]:
                        t = t * y[:, j] ** u[j]
                v += t
                b = np.maximum(b, np.abs(t))
                for l in range(10):
                    if u[l]:
                        z = w * u[l]
                        for j in range(10):
                            q = u[j] - (j == l)
                            if q:
                                z = z * y[:, j] ** q
                        d[l] = d.get(l, 0) + z
            seen[k] = v, d, b
        return seen[k]
    F, J, B = np.zeros((n, 10), complex), np.zeros((n, 10, 10), complex), np.zeros((n, 10))
    for a, row in enumerate(S):
        for co, fs in row:
            V, t = [factor(fm) for fm, _ in fs], co * one
            for (v, _, _), (_, p) in zip(V, fs):
                t = t * v ** p
            F[:, a] += t
            B[:, a] = np.maximum(B[:, a], np.abs(t))
            for q, ((v, d, _), (_, p)) in enumerate(zip(V, fs)):
                z = co * p * v ** (p - 1) if p > 1 else co * p * one
                for r, ((v2, _, _), (_, p2)) in enumerate(zip(V, fs)):
                    if r != q:
                        z = z * v2 ** p2
                for l, dv in d.items():
                    J[:, a, l] += z * dv
    B = np.maximum(B, 1e-300)
    return F / B, J / B[:, :, None]


# ---- following the solution ----------------------------------------------------------------------------------------------------------------------------
def newton(form, S, y, s, q, w):
    m, ok = masses(form, s, q, w), np.zeros(len(y), bool)
    for z in range(16):
        with np.errstate(all='ignore'):
            F, J = values(S, y, m)
            Js = J * y[:, None, :]
            bad = ~(np.all(np.isfinite(Js), (1, 2)) & np.all(np.isfinite(F), 1))
            Js[bad], F[bad] = np.eye(10), 9
            try:
                d = np.linalg.solve(Js, -F[:, :, None])[:, :, 0]
            except np.linalg.LinAlgError:
                return y, ok & False
            r = np.max(np.abs(d), 1)
            d = np.where(np.abs(d) > .5, d * .5 / np.maximum(np.abs(d), 1e-300), d)
            y = y * (1 + d)
            ok = (r < (1e-12 if z < 11 else 1e-8)) & ~bad
        if ok.all():
            break
    return y, ok


def root(p, q):
    """the root of p p + q q for p >= q >= 0 by the formula of C. F. Borges (An improved algorithm for hypot(a, b), 2019) with one fused step"""
    if q <= p * 2.0 ** -54:
        return p + q
    return math.sqrt(fma(2 * q, p, (p - q) * (p - q)) if 2 * q >= p else fma(p, p, q * q))


def log(z):
    """np.log of complex numbers with the last digits that a C library built with fused multiply-add gives, whatever library the reader has"""
    w, x, y = np.log(z), np.abs(z.real), np.abs(z.imag)
    a, b, r = np.maximum(x, y), np.minimum(x, y), w.real.copy()
    above, below = (a > 1) & (a < 2) & (b < 1), (a < 1) & (a >= .5) & ((b < 2.0 ** -53) | (a * a + b * b >= .5))
    k = np.nonzero(above & (b >= 2.0 ** -52))
    r[k] = [math.log1p(fma(q, q, (p - 1) * (p + 1))) / 2 for p, q in zip(a[k].tolist(), b[k].tolist())]
    k = np.nonzero(~(above | below | (a == 1)) & (a > 0) & (a < 1e150) & np.isfinite(w.real))
    r[k] = [math.log(root(p, q)) for p, q in zip(a[k].tolist(), b[k].tolist())]
    return r + 1j * w.imag


def follow(form, S, y, A0, B0, tol):
    """from the masses A = (s, q, w) to B in steps of the logarithms, all points with the same step"""
    A0, B0 = np.asarray(A0, float), np.asarray(B0, float)
    L, t, h, yo, to, n = np.log(B0 / A0), 0.0, .1, None, 0.0, 0
    while t < 1 - 1e-13:
        h = min(h, 1 - t)
        c = A0 * np.exp((t + h) * L)
        pr = y if yo is None else y * np.exp(log(y / yo) * h / (t - to))
        yn, ok = newton(form, S, pr.copy(), c[0], c[1], c[2])
        n += 1
        if ok.all() and np.max(np.abs(yn / pr - 1)) < tol:
            yo, to, y, t, h = y, t, yn, t + h, h * 1.7
        else:
            h /= 2
            if h < 1e-5 or n > 1500:
                return None
    return y


def single(form, S, y, A, B):
    one = lambda y, A, B: (lambda z: None if z is None else z[0])(follow(form, S, y[None], np.array(A)[:, None], np.array(B)[:, None], .08))
    z = one(y, A, B)
    if z is None and form != 'C':                           # sixteen shorter ways
        way, z = [tuple(a * (b / a) ** (i / 16) for a, b in zip(A, B)) for i in range(17)], y
        for i in range(16):
            z = one(z, way[i], way[i + 1])
            if z is None:
                break
    return z


def at(form, box, X):
    """s, q, w at the points X of the cube"""
    a = FORM[form]
    r = [(lambda l, h: .5 * (l + h) + .5 * (h - l) * X[:, k])(max(box[k][0], 0) ** (1 / a[k]), box[k][1] ** (1 / a[k])) ** a[k] for k in range(3)]
    return r[1], r[2], r[0]


def solution(form, chart, E, scale, box, z):
    """middle and half width of x1, x2, x3; the masses and the unknowns at the scaling point; the polynomials of the ten unknowns"""
    r, Q = chart[0], tuple(chart[1])
    S, a = system(form, r, Q), FORM[form]
    c = np.array(at(form, box, np.zeros((343, 3))))
    b = np.array(at(form, box, NODES))
    ys = follow(form, S, np.repeat(z[None], 343, 0), c, b, .25)
    if ys is None:
        raise RuntimeError('the solution is lost')
    sc = [scale[0], scale[1], scale[2] ** .5]
    iv = [((max(box[k][0], 0) / sc[k]) ** (1 / a[k]), (box[k][1] / sc[k]) ** (1 / a[k])) for k in range(3)]
    al, be = [.5 * (l + h) for l, h in iv], [.5 * (h - l) for l, h in iv]
    v = [al[k] + be[k] * NODES[:, k] for k in range(3)]
    wc, s_, ac = sc[0], sc[1], sc[2] ** 2
    mc = masses(form, np.array([s_]), np.array([ac ** .5]), np.array([wc]))[0]
    m = at(form, box, np.zeros((1, 3)))
    m = float(m[2][0]), float(m[0][0]), float(m[1][0])
    y1 = z
    if max(abs(m[1] / s_ - 1), abs(m[2] / ac ** .5 - 1), abs(m[0] / wc - 1)) > 1e-12:
        y1 = single(form, S, z, (m[1], m[2], m[0]), (s_, ac ** .5, wc))
    et = np.stack([ys[:, j] / (y1[j] * v[0] ** float(E[j][0]) * v[1] ** float(E[j][1]) * v[2] ** float(E[j][2])) for j in range(10)], 1)
    return al, be, mc, y1, FIT @ et


# ---- whole numbers -------------------------------------------------------------------------------------------------------------------------------------
def rnd(x, S=64):
    return int(round(x * (1 << S)))


def short(x, p):
    """x with p bits, in units of 2^-64"""
    if x == 0:
        return 0
    s = min(p - math.frexp(abs(x))[1], 64)
    return int(round(math.ldexp(x, s))) << (64 - s)


def shortc(z, p):
    s = min(p - math.frexp(max(abs(z.real), abs(z.imag)))[1], 64)
    return int(round(math.ldexp(z.real, s))) << (64 - s), int(round(math.ldexp(z.imag, s))) << (64 - s)


def order(d):
    return [(a, b, g - a - b) for g in range(d + 1) for a in range(g + 1) for b in range(g - a + 1)]


def packed(coef, monos, part, width, S):
    """the coefficients of a polynomial as fields of one number, sign in the lowest bit"""
    cur = off = 0
    for t in monos:
        w, v = width(sum(t)), coef.get(t, 0.0)
        V = rnd((v.real if part == 0 else v.imag) if v else 0.0, S)
        if abs(V) >= 1 << (w - 1):
            raise ValueError('a field is too small')
        cur |= ((abs(V) << 1) | (V < 0)) << off
        off += w
    return cur


add3 = lambda a, b: tuple(x + y for x, y in zip(a, b))
gm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0], a[2] + b[2])      # numbers (re, im, s) = (re + i im) / 2^s
gv = lambda g: complex(g[0] / 2 ** g[2], g[1] / 2 ** g[2])


def gpow(a, n):
    r = 1, 0, 0
    for _ in range(n):
        r = gm(r, a)
    return r


def list_rows(form, r, Q):
    """the same equations as lists of terms ((re, im), powers of the masses, unknowns), in the order of the Lean file"""
    Z, e_ = (0, 0, 0), lambda j: tuple(int(j == k) for k in (1, 2, 3))
    T0 = lambda a, e: ((a, 0), Z, list(e))

    def W(sg, j, e):
        if j == r:
            return [((sg, 0), e_(j), [r, r] + e)]
        return [((sg, 0), e_(j), [j] + e), ((-sg, 0), e_(j), list(e))] if j in Q else [((sg, 0), e_(j), [r, j] + e)]

    def left(i, j):
        if i == r and j in Q or j == r and i in Q:
            return [T0(1, [j if i == r else i])]
        if i in Q and j in Q:
            return [T0(1, [r, r]), T0(1, []), T0(-1, [i]), T0(-1, [j]), T0(1, [i, j])]
        if i in Q or j in Q:
            return [T0(1, [r]), T0(1, [i, j]), T0(-1, [j if i in Q else i])]
        return [T0(1, []), T0(1, [r, j if i == r else i]) if r in (i, j) else T0(1, [i, j])]

    def right(i, j):
        if r in (i, j):
            return [T0(1, [])]
        return [T0(1, [r, r])] if i in Q and j in Q else [T0(1, [r])] if i in Q or j in Q else [T0(1, [])]
    S = lambda *l: ('S', [t for a in l for t in W(*a)])
    neg = [(-1, 1, [4]), (-1, 2, [5]), (-1, 3, [6])]
    R = [S((1, 0, []), (1, 1, []), (1, 2, []), (1, 3, []))] + [('P', 4 + q, left(i, j), right(i, j)) for q, (i, j) in enumerate(PAIRS)]
    R += [S((1, 0, [4]), (1, 2, [7]), (1, 3, [8]), *neg), S((1, 0, [5]), (1, 1, [7]), (1, 3, [9]), *neg), S((1, 0, [6]), (1, 1, [8]), (1, 2, [9]), *neg)]
    if form != 'C':
        a, b, c, n = R[7][1], R[8][1], R[9][1], 0
        while a[-1 - n] == b[-1 - n] == c[-1 - n]:
            n += 1
        m = [((-t[0][0], -t[0][1]), t[1], t[2]) for t in a[:-n]]
        R[8:] = [('S', b[:-n] + m), ('S', c[:-n] + m)]
    return R


def scaled(G, E, rho, uc, rows):
    """the rows with the constants of the box, every power of x1, x2, x3 collected; each row brought near 1 by powers of two"""
    mass = lambda m: gm(gm(gpow((rho[0], 0, 64), m[0]), gpow((rho[1], 0, 64), m[1])), gpow((rho[2], 0, 64), m[2]))
    unk = lambda e: gm((uc[e[0]][0], uc[e[0]][1], 64), unk(e[1:])) if e else (1, 0, 0)

    def expo(t):
        r = tuple(sum(t[1][i] * G[i][k] for i in range(3)) for k in range(3))
        for j in t[2]:
            r = add3(E[j], r)
        return r
    low = lambda ts: tuple(min(expo(t)[k] for t in ts) for k in range(3))
    term = lambda f, mn, t: (gm(gm((t[0][0], t[0][1], 0), f), gm(mass(t[1]), unk(t[2]))), tuple(max(a - b, 0) for a, b in zip(expo(t), mn)), list(t[2]))
    big = lambda ts: max(abs(gv(term((1, 0, 0), (0, 0, 0), t)[0])) for t in ts)
    F, out = [], []
    for w in rows:
        if w[0] == 'S':
            f = (1 << (64 - math.frexp(big(w[1]))[1]), 0, 0, 0, 0)
            out.append(('S', [term((f[0], 0, 64), low(w[1]), t) for t in w[1]]))
        else:
            _, R, ts, zs = w
            e1, e2 = math.frexp(big(ts))[1], math.frexp(big(zs))[1]
            u = abs(complex(*uc[R]) / 2.0 ** 64)
            e = math.frexp(max(u ** 3 * 4.0 ** e1, 4.0 ** e2))[1]
            f = (1 << (64 - e), max(-e1, 0), max(e1, 0), max(-e2, 0), max(e2, 0))
            mo, mz = low(ts), low(zs)
            q0, zE = tuple(3 * E[R][k] + 2 * mo[k] for k in range(3)), tuple(2 * mz[k] for k in range(3))
            M = tuple(map(min, q0, zE))
            out.append(('P', gm((f[0] * 4 ** f[2], 0, 64 + 2 * f[1]), gpow((*uc[R], 64), 3)), tuple(a - b for a, b in zip(q0, M)), R, [term((2 ** f[1], 0, f[2]), mo, t) for t in ts],
                        (f[0] * 4 ** f[4], 0, 64 + 2 * f[3]), tuple(a - b for a, b in zip(zE, M)), [term((2 ** f[3], 0, f[4]), mz, t) for t in zs]))
        F.append(f)
    return F, out


def slopes(rows, x, z):
    """the Jacobian of the scaled rows in the unknowns, as plain numbers"""
    J = np.zeros((10, 10), complex)
    power = lambda s: x[0] ** s[0] * x[1] ** s[1] * x[2] ** s[2]

    def total(ts):
        v, d = 0, np.zeros(10, complex)
        for g, s, e in ts:
            a = g * x[0] ** s[0] * x[1] ** s[1] * x[2] ** s[2]
            p = a
            for j in e:
                p = p * z[j]
            v += p
            for i, j in enumerate(e):
                q = a
                for k, l in enumerate(e):
                    if k != i:
                        q = q * z[l]
                d[j] += q
        return v, d
    for a, r in enumerate(rows):
        if r[0] == 'S':
            J[a] = total(r[1])[1]
            continue
        _, cR, q, R, ts, cz, zq, zs = r
        (O, dO), (Z, dZ) = total(ts), total(zs)
        A, B = cR * power(q), cz * power(zq)
        J[a] = 2 * A * z[R] ** 3 * O * dO - 2 * B * Z * dZ
        J[a, R] += 3 * A * z[R] ** 2 * O * O
    return J


def numbers(G, E, chart, form, rho_c, y1, al, be, C, bits, wide):
    """all fields of the certificate"""
    r, Q, y1 = chart[0], tuple(chart[1]), [complex(z) for z in y1]
    uc, rho = [shortc(z, bits[0]) for z in y1], [short(float(v), bits[1]) for v in rho_c]
    F, rows = scaled(G, E, rho, uc, list_rows(form, r, Q))
    d = dict(G=[v for q in G for v in q], E=[v for q in E for v in q], rhoC=rho, ucR=[z[0] for z in uc], ucI=[z[1] for z in uc], xA=[rnd(v) for v in al], xB=list(wide) if isinstance(wide, (list, tuple)) else [rnd(v * (1 + wide)) for v in be], lam=[1] * 4)
    ucf = [complex(*z) / 2.0 ** 64 for z in uc]
    eta = [{t: complex(C[i, j]) * (y1[j] / ucf[j]) for i, t in enumerate(MON)} for j in range(10)]
    d['uPolys'] = [packed(eta[j], order(6), p, lambda g: 96 if g <= 1 else 80, 64) for j in range(10) for p in (0, 1)]
    plain = lambda ts: [(gv(t[0]), t[1], t[2]) for t in ts]
    fr = [('S', plain(q[1])) if q[0] == 'S' else ('P', gv(q[1]), q[2], q[3], plain(q[4]), gv(q[5]), q[6], plain(q[7])) for q in rows]
    a, b = [v / 2.0 ** 64 for v in d['xA']], [v / 2.0 ** 64 for v in d['xB']]
    N = [(p, q, s) for p in (-.9, 0, .9) for q in (-.9, 0, .9) for s in (-.9, 0, .9)]
    PM = np.array([[t[0] ** m[0] * t[1] ** m[1] * t[2] ** m[2] for m in MON] for t in N])
    EC = np.array([[eta[j][t] for t in MON] for j in range(10)])
    I = [np.linalg.inv(slopes(fr, [p + q * s for p, q, s in zip(a, b, t)], EC @ pm)).ravel() for t, pm in zip(N, PM)]
    YC = np.linalg.lstsq(np.array([[1, *t] for t in N], float), np.array(I), rcond=None)[0]
    ax = {(0, 0, 0): 0, (1, 0, 0): 1, (0, 1, 0): 2, (0, 0, 1): 3}
    d['ys'] = [packed({t: YC[k][10 * i + j] for t, k in ax.items()}, order(1), p, lambda g: 64, 32) for i in range(10) for j in range(10) for p in (0, 1)]
    ex = [t[1] for q in rows for l in ((q[1],) if q[0] == 'S' else (q[4], q[7])) for t in l] + [p for q in rows if q[0] == 'P' for p in (q[2], q[6])]
    d['ls'], d['mx'], d['rows'] = F, tuple(max(e[k] for e in ex) for k in range(3)), rows
    return d


# ---- the text ------------------------------------------------------------------------------------------------------------------------------------------
li = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
g_ = lambda g: '⟨%d, %d, %d⟩' % g
t_ = lambda t: '⟨%s, (%d, %d, %d), %s⟩' % (g_(t[0]), *t[1], li(t[2]))
SWAP = 0, 1, 3, 2, 4, 6, 5, 8, 7, 9                         # the ten unknowns when the bodies 2 and 3 are exchanged


def row_text(r):
    if r[0] == 'S':
        return '.S [%s]' % ', '.join(map(t_, r[1]))
    return '.P %s (%d, %d, %d) %d [%s] %s (%d, %d, %d) [%s]' % (g_(r[1]), *r[2], r[3], ', '.join(map(t_, r[4])), g_(r[5]), *r[6], ', '.join(map(t_, r[7])))


def text(space, form, chart, E, scale, box, z, bits, wide, exchange, rd, ell):
    al, be, mc, y1, C = solution(form, chart, E, scale, box, z)
    a = FORM[form]
    n = lambda x: -int(round(x))
    G = [(0, n(2 * a[1]), 0), (0, n((6 if form == 'C' else 2) * a[1]), n(2 * a[2])), (n(a[0]), n((6 if form == 'C' else 2) * a[1]), n(2 * a[2]))]
    E = [tuple(e) for e in E]
    if exchange:                                            # the masses in the other order
        G, mc, y1, E, C = [G[0], G[2], G[1]], [mc[0], mc[2], mc[1]], [y1[j] for j in SWAP], [E[j] for j in SWAP], C[:, list(SWAP)]
        sw = {0: 0, 1: 1, 2: 3, 3: 2}
        chart = sw[chart[0]], sorted(sw[j] for j in chart[1]), chart[2]
    d = numbers(G, E, chart, form, mc, y1, al, be, C, bits, wide)
    d.update(rd=rd, ell=ell)
    o = ['namespace ' + space, '', 'open EBC1S.V2', '', 'noncomputable def cert : SCert where', '  base := {'] + ['    %s := %s' % (k, li(d[k])) for k in ('G', 'E', 'rhoC', 'ucR', 'ucI', 'xA', 'xB', 'lam', 'rd', 'ell')]
    o += ['    degUsed := 6', '    uPolys := ' + li(d['uPolys']), '    ys := %s }' % li(d['ys']), '  ls := [%s]' % ', '.join('⟨%d, %d, %d, %d, %d⟩' % f for f in d['ls']), '  mx := (%d, %d, %d)' % d['mx'],
          '  srows := [' + ',\n    '.join(map(row_text, d['rows'])) + ']', '',
          'theorem cert_ok : checkS (%s (NKDSharp3.CloseRows.mk %d [%s] (%d))) cert = true := by decide +kernel' % (
              'NKDSharp3.CloseRows.rowsD' if form == 'C' else 'NKDSharp3.CloseAny.rowsDiff', chart[0], ', '.join(map(str, chart[1])), chart[2]), '', 'end ' + space, '']
    return '\n'.join(o)
