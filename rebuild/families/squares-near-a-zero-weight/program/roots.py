"""The 120 solutions over a box in floating point: followed from tau1 = 0 to the centre, then to 7 x 7 points, and turned into polynomials.

Every number of these polynomials gets lowest digits from a small generator, so that the Lean kernel meets numbers of full length everywhere. In the first run a process
wrote many boxes one after the other: the generator ran on from box to box, and the solutions were followed from the nearest place over the same x that the process had reached
before, because that is quicker. Both decide the last digits. The table of the squares says for each box how many polynomials the process had written before it, and at
which places it had been; `prepare` brings both back."""
import math
import mpmath as mp
import floating
from steps import power
W = floating.number(-0.5, math.sqrt(3.0) / 2)      # cube root of 1
P = 128; N = 7; NODES = [float.fromhex(h) for h in '0x1.f329c0558e969p-1 0x1.904c37505de4bp-1 0x1.bc4c04d71abc2p-2 0x1.1a62633145c07p-54 -0x1.bc4c04d71abc0p-2 -0x1.904c37505de48p-1 -0x1.f329c0558e96ap-1'.split()]      # cos((2 i + 1) pi / 14)
def base(x, t1):
    """the quantities of the chart at a point (x, tau1); None where the square root under v or 1 - u R2 is not positive"""
    m2 = power(t1, 3.0); aQ = 1 + m2 * x; R2 = (m2 + math.sqrt(m2 * m2 + 4 * x * aQ)) / (2 * aQ); vs = R2 - x * x
    if vs <= 0 or x * R2 >= 1: return None
    r2, r3 = power(R2, 2.0), power(R2, 3.0); v = math.sqrt(vs); a2 = floating.number(x, v); a2p = 1 / a2; A2p = a2p * a2p; N2 = R2 * (1 - x * R2); N1 = m2 * N2; Qf = 1 - 2 * x * R2 + r3; N3 = power(x * vs * Qf * Qf, 1 / 3.); m3 = N3 / N2
    d3 = 1 + m2 * a2; a3p = -m3 / d3; A3p = -(a3p * a3p); Aq = 1 - r3
    q = (power(Aq, 2.0) * R2 * (4 * r3 - 1) + N1 * (Aq * r2 * (16 * r3 - 7) + N1 * (24 * power(R2, 6.0) - 18 * r3 + 1 + N1 * (4 * R2 * (1 - 4 * r3) + N1 * 4 * r2))))
    h = q / (power(N2, 2.0) * (m3 * m3 + m3 + 1)); f4 = (h - a2) * (power(m3, 3.0) + power(m3, 2.0) * d3 + m3 * d3 ** 2 + d3 ** 3) / d3 ** 4; rb = ((3 * h - 2 * a2) + m2 * (3 * h * h - a2 * a2) + m2 * m2 * power(h, 3.0)) / d3 ** 2
    return dict(A2=A2p, A3=A3p, a2=a2p, a3=a3p, m2=m2, m3=m3, f4=f4, rb=rb, t1=t1, t2=t1 * t1, v=v, N1=N1, R2=R2)
def near(c, z): return min(c, key=lambda w: floating.size(w - z))
def inverse_root(t, o): r = 1 / floating.sqrt(t); return r if floating.size(r - o) <= floating.size(r + o) else -r
def newton_s(b, st, s12, s13, it=12):
    """Newton's method for a solution in the unknown s; the state is (s, v, u12, u13, u23)"""
    s, v, a, c, d = st; A2, A3, a2, a3, m2, m3 = b['A2'], b['A3'], b['a2'], b['a3'], b['m2'], b['m3']
    for k in range(it):
        rho = floating.cube_root(-(m2 * A2 * s ** 3 + m3 * A3)); v = near((rho, rho * W, rho * W * W), v); t12 = (1 - A2) * (A2 * s * s - v * v); t13 = -(1 - A3) * (A3 - v * v); t23 = -(A2 - A3) * (A3 - A2 * s * s)
        a = inverse_root(t12, a); c = inverse_root(t13, c); d = inverse_root(t23, d); x, y = s12 * a, s13 * c
        f1 = v ** 3 * x ** 3 - a3 ** 3 * d ** 3; f2 = A2 * A2 * s * s - v * v; f3 = v ** 3 * y ** 3 - s ** 3 * a2 ** 3 * d ** 3; f4 = a3 ** 4 - v * v; ew = a3 * s * f1 * f2 - a2 * f3 * f4
        dv = -m2 * A2 * s * s / (v * v); dx = -3 * x ** 5 * (1 - A2) * (A2 * s - v * dv); dy = -3 * y ** 5 * (1 - A3) * v * dv; dd = -3 * d ** 5 * (A2 - A3) * A2 * s
        g1 = 3 * v * v * dv * x ** 3 + v ** 3 * dx - a3 ** 3 * dd; g2 = 2 * A2 * A2 * s - 2 * v * dv; g3 = 3 * v * v * dv * y ** 3 + v ** 3 * dy - (3 * s * s * a2 ** 3 * d ** 3 + s ** 3 * a2 ** 3 * dd); g4 = -2 * v * dv
        dw = a3 * (f1 * f2 + s * (g1 * f2 + f1 * g2)) - a2 * (g3 * f4 + f3 * g4); p = ew / dw; ms = max(.02, .15 * floating.size(s))
        if floating.size(p) > ms: p *= ms / floating.size(p)
        s -= p
        if floating.size(p) < 1e-13 * (1 + floating.size(s)): break
    return (s, v, a, c, d), floating.size(p)
def newton_r(b, st, it=12):
    """the same for the four small solutions, s = mu2 r, with a difference for the derivative"""
    r, v, a, c, d = st; A2, A3, a2, a3, m2, m3 = b['A2'], b['A3'], b['a2'], b['a3'], b['m2'], b['m3']
    for k in range(it):
        s = m2 * r; rho = floating.cube_root(-(m2 * A2 * s ** 3 + m3 * A3)); v = near((rho, rho * W, rho * W * W), v); a = inverse_root((1 - A2) * (A2 * s * s - v * v), a); c = inverse_root(-(1 - A3) * (A3 - v * v), c); d = inverse_root(-(A2 - A3) * (A3 - A2 * s * s), d)
        def ew(r):
            s = m2 * r; q = floating.cube_root(-(m2 * A2 * s ** 3 + m3 * A3)); w = near((q, q * W, q * W * W), v); aa = inverse_root((1 - A2) * (A2 * s * s - w * w), a); cc = inverse_root(-(1 - A3) * (A3 - w * w), c); dd = inverse_root(-(A2 - A3) * (A3 - A2 * s * s), d)
            f4h = b['f4'] - (w + 1) * (b['rb'] - A2 * s ** 3) / (w * w + w + 1); return a3 * r * (w ** 3 * aa ** 3 - a3 ** 3 * dd ** 3) * (A2 * A2 * s * s - w * w) - a2 * (w ** 3 * cc ** 3 - s ** 3 * a2 ** 3 * dd ** 3) * f4h
        h = 1e-6 * (1 + floating.size(r)); e0 = ew(r); p = e0 / ((ew(r + h) - ew(r - h)) / (2 * h)); ms = max(.05, .15 * floating.size(r))
        if floating.size(p) > ms: p *= ms / floating.size(p)
        r -= p
        if floating.size(p) < 1e-12 * (1 + floating.size(r)): break
    return (r, v, a, c, d), floating.size(p)
def newton_z(b, st, it=12):
    """the same in the unknown z = tau1 s, for the solutions that go to infinity"""
    z, v, a, c, d = st; A2, A3, a2, a3, m3, t2 = b['A2'], b['A3'], b['a2'], b['a3'], b['m3'], b['t2']
    for k in range(it):
        rho = floating.cube_root(-(A2 * z ** 3 + m3 * A3)); v = near((rho, rho * W, rho * W * W), v); a = inverse_root((1 - A2) * (A2 * z * z - t2 * v * v), a); c = inverse_root(-(1 - A3) * (A3 - v * v), c); d = inverse_root(-(A2 - A3) * (t2 * A3 - A2 * z * z), d)
        f1 = v ** 3 * a ** 3 - a3 ** 3 * d ** 3; f2 = A2 * A2 * z * z - t2 * v * v; f3 = v ** 3 * c ** 3 - z ** 3 * a2 ** 3 * d ** 3; f4 = a3 ** 4 - v * v; ew = a3 * z * f1 * f2 - a2 * f3 * f4
        dv = -A2 * z * z / (v * v); da = -3 * a ** 5 * (1 - A2) * (A2 * z - t2 * v * dv); dc = -3 * c ** 5 * (1 - A3) * v * dv; dd = -3 * d ** 5 * (A2 - A3) * A2 * z
        g1 = 3 * v * v * dv * a ** 3 + v ** 3 * da - a3 ** 3 * dd; g2 = 2 * A2 * A2 * z - 2 * t2 * v * dv; g3 = 3 * v * v * dv * c ** 3 + v ** 3 * dc - (3 * z * z * a2 ** 3 * d ** 3 + z ** 3 * a2 ** 3 * dd); g4 = -2 * v * dv
        dw = a3 * (f1 * f2 + z * (g1 * f2 + f1 * g2)) - a2 * (g3 * f4 + f3 * g4); p = ew / dw; ms = max(.02, .15 * floating.size(z))
        if floating.size(p) > ms: p *= ms / floating.size(p)
        z -= p
        if floating.size(p) < 1e-13 * (1 + floating.size(z)): break
    return (z, v, a, c, d), floating.size(p)
def start(x):
    """the 120 solutions at tau1 = 0: name, chart, two signs, state"""
    from box import start_solutions
    S, D, C, M, B = start_solutions(mp.mpf(x)); c = lambda d, k: tuple(floating.number(z.real, z.imag) for z in (complex(d[n]) for n in k)); L = []; A = ('sp', 'vp', 'u12', 'u13', 'u23')
    for i, r in enumerate(S): L.append(['s%d' % i, 'A', 1, 1, c(r, A)])
    for i, r in enumerate(D):
        for q, s13 in (('P', 1), ('M', -1)): L.append(['p%d%s' % (i, q), 'A', 1, s13, c(r, A)])
    for i, r in enumerate(C):
        for q, (a, b) in enumerate(((1, 1), (1, -1), (-1, 1), (-1, -1))): L.append(['c%d_%d' % (i, q), 'A', a, b, c(r, A)])
    for i, r in enumerate(M): L.append(['r%d' % i, 'S', 1, 1, c(r, ('r', 'vp', 'u12', 'u13', 'u23'))])
    for i, r in enumerate(B): L.append(['b%d' % i, 'B', 1, 1, c(r, ('z', 'vp', 'u12h', 'u13', 'u23h'))])
    assert len(L) == 120; return L
def step(b, L, st):
    """all solutions at the point b, from the states st next to it; None for one that does not settle"""
    out = []
    for (n, k, s12, s13, _), s in zip(L, st):
        r, e = newton_s(b, s, s12, s13) if k == 'A' else newton_r(b, s) if k == 'S' else newton_z(b, s); out.append(r if e < 1e-6 * (1 + floating.size(r[0])) else None)
    return out
def common(b, L, st): return [s[0] if k == 'A' else b['m2'] * s[0] if k == 'S' else s[0] / b['t1'] for (n, k, _, _, _), s in zip(L, st)]
def meet(b, L, st):
    """two solutions that have become the same one, or None"""
    S = common(b, L, st); o = sorted(range(120), key=lambda i: S[i].real)
    for x in range(120):
        i = o[x]
        for y in range(x + 1, 120):
            j = o[y]
            if S[j].real - S[i].real > 1e-7 * (1 + floating.size(S[i])): break
            if floating.size(S[i] - S[j]) < 1e-7 * (1 + floating.size(S[i])) and floating.size(st[i][1] - st[j][1]) < 1e-6 * (1 + floating.size(st[i][1])):
                a, c = L[i], L[j]; si = (a[2] * st[i][2] * (1 if a[1] != 'B' else b['t1']), a[3] * st[i][3]); sj = (c[2] * st[j][2] * (1 if c[1] != 'B' else b['t1']), c[3] * st[j][3])
                if floating.size(si[0] - sj[0]) < 1e-4 * floating.size(si[0]) and floating.size(si[1] - sj[1]) < 1e-4 * floating.size(si[1]): return (L[i][0], L[j][0])
    return None
def go(bf, L, st, p0, p1, depth=0):
    """from p0 to p1; the way is halved where a solution moves too far"""
    b = bf(p1)
    if b is None: return None
    r = step(b, L, st)
    if all(s is not None for s in r) and meet(b, L, r) is None:
        S0, S1 = common(bf(p0), L, st), common(b, L, r)
        if depth >= 9 or all(floating.size(x - y) < .06 * (floating.size(x) + floating.size(y) + .2) for x, y in zip(S0, S1)): return r
    if depth >= 9: return None
    m = (p0 + p1) / 2; h = go(bf, L, st, p0, m, depth + 1); return None if h is None else go(bf, L, h, m, p1, depth + 1)
REACHED = {}                            # x: the solutions at tau1 = 0, and the states at every tau1 reached so far
def states_at(x, t):
    """the solutions at (x, t), followed in steps of .005 from the nearest place below that has been reached"""
    if x not in REACHED: L = start(x); REACHED[x] = [L, {1e-3: step(base(x, 1e-3), L, [l[4] for l in L])}]
    L, H = REACHED[x]; p = max(q for q in H if q <= t); st = H[p]; bf = lambda q: base(x, q)
    while p < t - 1e-15:
        q = min(p + .005, t); st = go(bf, L, st, p, q)
        if st is None: return L, None
        p = q; H[p] = st
    return L, st
# the lowest digits: a generator of Marsaglia's kind (shifts by 13, 7, 17) with 64 bits; every process began with the same number
FULL = 0xFFFFFFFFFFFFFFFF; GENERATOR = [0]
def low_digits():
    x = GENERATOR[0]; x ^= (x << 13) & FULL; x ^= x >> 7; x ^= (x << 17) & FULL; GENERATOR[0] = x; return x >> 4
def prepare(way, x, before, stops):
    """as the process stood in front of a box: `before` polynomials of 56 numbers written, the solutions over x followed to each of `stops` in turn"""
    floating.choose(way); REACHED.clear(); GENERATOR[0] = 0x9E3779B97F4A7C15
    for t in stops: states_at(x, t)
    for _ in range(56 * before): low_digits()
_INVERSE = None
def inverse():
    """from the values at the 7 points to the coefficients"""
    global _INVERSE
    if _INVERSE is None: c = [mp.cos(mp.pi * (2 * i + 1) / (2 * N)) for i in range(N)]; V = mp.matrix([[c[i] ** k for k in range(N)] for i in range(N)]) ** -1; _INVERSE = [[float(V[k, i]) for i in range(N)] for k in range(N)]
    return _INVERSE
def polynomial(F, dx, dY):
    """the polynomial of order 6 through the values F at the 7 x 7 points, in whole numbers"""
    V = inverse(); T = [[floating.sum(V[a][i] * F[i][j] for i in range(N)) for j in range(N)] for a in range(N)]; S = float(2 ** P); rows = []
    for d in range(N):
        row = []
        for j in range(d + 1):
            a = d - j; z = floating.sum(T[a][q] * V[j][q] for q in range(N)) / (power(dx, float(a)) * power(dY, float(j))); re, im = int(round(z.real * S)) + low_digits(), int(round(z.imag * S)) + low_digits(); row.append((max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)))
        rows.append(row)
    return (rows, [], 0)
class Grid:
    """all solutions at the 7 x 7 points of a box; ok: every one could be followed; touching: two of them come too near to each other for discs"""
    def __init__(s, x0, t0, dx, dY, sy):
        s.ok = False; s.touching = None; L, st = states_at(x0, t0); s.dx, s.dY = dx, dY
        if st is None: return
        c = N // 2; sc = 1 << sy; G = [[None] * N for _ in range(N)]; B = [[base(x0 + dx * NODES[i], t0 + sc * dY * NODES[j]) for j in range(N)] for i in range(N)]
        if any(b is None or b['t1'] <= 0 for r in B for b in r): return
        def nxt(i, j, a, b):
            r = step(B[i][j], L, G[a][b])
            if any(q is None for q in r) or meet(B[i][j], L, r) is not None: return False
            G[i][j] = r; return True
        G[c][c] = st
        for rg in (range(c - 1, -1, -1), range(c + 1, N)):
            for i in rg:
                if not nxt(i, c, i + 1 if i < c else i - 1, c): return
        for i in range(N):
            for rg in (range(c - 1, -1, -1), range(c + 1, N)):
                for j in rg:
                    if not nxt(i, j, i, j + 1 if j < c else j - 1): return
        s.L = {l[0]: k for k, l in enumerate(L)}; s.G = G; s.st = st; s.ok = True; s.touching = s.overlap(L, B, G, c)
    def get(s, name):
        k = s.L[name]; return polynomial([[s.G[i][j][k][0] for j in range(N)] for i in range(N)], s.dx, s.dY), s.st[k]
    def overlap(s, L, B, G, c):
        nd = [(i, j) for i in range(N) for j in range(N)]; grp = [l[0].rstrip('PM').split('_')[0] for l in L]; A = [k for k, l in enumerate(L) if l[1] == 'A']; Z = [k for k, l in enumerate(L) if l[1] == 'B']; inf = lambda z: max(abs(z.real), abs(z.imag))
        U = {k: [G[i][j][k][0] for i, j in nd] for k in A + Z}; m = nd.index((c, c)); TA = {k: [B[i][j]['t1'] * G[i][j][k][0] for i, j in nd] for k in A}
        def test(X, Y, K1, K2, tag):
            vX = {k: max(floating.size(z - X[k][m]) for z in X[k]) for k in K1}; vY = vX if K2 is K1 else {k: max(floating.size(z - Y[k][m]) for z in Y[k]) for k in K2}
            for n1, a in enumerate(K1):
                za = X[a][m]; va = vX[a]
                for b in (K2[:n1] if K2 is K1 else K2):
                    d = inf(za - Y[b][m])
                    if d < va + vY[b] and grp[a] != grp[b]:
                        e = za - Y[b][m]
                        if max(floating.size(x - y - e) for x, y in zip(X[a], Y[b])) >= d: return '%s_%s/%s' % (tag, L[a][0], L[b][0])
            return None
        return test(U, U, A, A, 'A') or test(U, U, Z, Z, 'B') or test(TA, U, A, Z, 'AB')
