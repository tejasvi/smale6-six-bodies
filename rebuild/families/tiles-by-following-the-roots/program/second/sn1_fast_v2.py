import cmath, math
import mpmath as mp
W = complex(-0.5, math.sqrt(3) / 2); CU = (1, W, W * W)
def cb(z): return cmath.exp(cmath.log(z) / 3) if z != 0 else 0j
def base(x, t1, tv):
    u = x ** 3 if tv else x; m2 = t1 ** 3; aQ = 1 + m2 * u; R2 = (m2 + math.sqrt(m2 * m2 + 4 * u * aQ)) / (2 * aQ); vs = R2 - u * u
    if vs <= 0 or u * R2 >= 1: return None
    v = math.sqrt(vs); a2 = complex(u, v); a2p = 1 / a2; A2p = a2p * a2p; N2 = R2 * (1 - u * R2); N1 = m2 * N2; Qf = 1 - 2 * u * R2 + R2 ** 3; N3 = (u * vs * Qf * Qf) ** (1 / 3.); m3 = N3 / N2
    d3 = 1 + m2 * a2; a3p = -m3 / d3; A3p = -(a3p * a3p); Aq = 1 - R2 ** 3
    q = (Aq ** 2 * R2 * (4 * R2 ** 3 - 1) + N1 * (Aq * R2 ** 2 * (16 * R2 ** 3 - 7) + N1 * (24 * R2 ** 6 - 18 * R2 ** 3 + 1 + N1 * (4 * R2 * (1 - 4 * R2 ** 3) + N1 * 4 * R2 ** 2))))
    h = q / (N2 ** 2 * (m3 * m3 + m3 + 1)); f4 = (h - a2) * (m3 ** 3 + m3 ** 2 * d3 + m3 * d3 ** 2 + d3 ** 3) / d3 ** 4; rb = ((3 * h - 2 * a2) + m2 * (3 * h * h - a2 * a2) + m2 * m2 * h ** 3) / d3 ** 2
    return dict(A2=A2p, A3=A3p, a2=a2p, a3=a3p, m2=m2, m3=m3, f4=f4, rb=rb, t1=t1, t2=t1 * t1, v=v, N1=N1, R2=R2)
def near(c, z): return min(c, key=lambda w: abs(w - z))
def rs(t, o): r = 1 / cmath.sqrt(t); return r if abs(r - o) <= abs(r + o) else -r
def nA(b, st, s12, s13, it=12):
    s, v, a, c, d = st; A2, A3, a2, a3, m2, m3 = b['A2'], b['A3'], b['a2'], b['a3'], b['m2'], b['m3']; q = None
    for k in range(it):
        rho = cb(-(m2 * A2 * s ** 3 + m3 * A3)); v = near((rho, rho * W, rho * W * W), v); t12 = (1 - A2) * (A2 * s * s - v * v); t13 = -(1 - A3) * (A3 - v * v); t23 = -(A2 - A3) * (A3 - A2 * s * s)
        a = rs(t12, a); c = rs(t13, c); d = rs(t23, d); x, y = s12 * a, s13 * c
        f1 = v ** 3 * x ** 3 - a3 ** 3 * d ** 3; f2 = A2 * A2 * s * s - v * v; f3 = v ** 3 * y ** 3 - s ** 3 * a2 ** 3 * d ** 3; f4 = a3 ** 4 - v * v; ew = a3 * s * f1 * f2 - a2 * f3 * f4
        dv = -m2 * A2 * s * s / (v * v); dx = -3 * x ** 5 * (1 - A2) * (A2 * s - v * dv); dy = -3 * y ** 5 * (1 - A3) * v * dv; dd = -3 * d ** 5 * (A2 - A3) * A2 * s
        g1 = 3 * v * v * dv * x ** 3 + v ** 3 * dx - a3 ** 3 * dd; g2 = 2 * A2 * A2 * s - 2 * v * dv; g3 = 3 * v * v * dv * y ** 3 + v ** 3 * dy - (3 * s * s * a2 ** 3 * d ** 3 + s ** 3 * a2 ** 3 * dd); g4 = -2 * v * dv
        dw = a3 * (f1 * f2 + s * (g1 * f2 + f1 * g2)) - a2 * (g3 * f4 + f3 * g4); p = ew / dw; ms = max(.02, .15 * abs(s))
        if abs(p) > ms: p *= ms / abs(p)
        s -= p
        if abs(p) < 1e-13 * (1 + abs(s)): break
    return (s, v, a, c, d), abs(p)
def nS(b, st, it=12):
    r, v, a, c, d = st; A2, A3, a2, a3, m2, m3 = b['A2'], b['A3'], b['a2'], b['a3'], b['m2'], b['m3']
    for k in range(it):
        s = m2 * r; rho = cb(-(m2 * A2 * s ** 3 + m3 * A3)); v = near((rho, rho * W, rho * W * W), v); a = rs((1 - A2) * (A2 * s * s - v * v), a); c = rs(-(1 - A3) * (A3 - v * v), c); d = rs(-(A2 - A3) * (A3 - A2 * s * s), d)
        def ew(r):
            s = m2 * r; q = cb(-(m2 * A2 * s ** 3 + m3 * A3)); w = near((q, q * W, q * W * W), v); aa = rs((1 - A2) * (A2 * s * s - w * w), a); cc = rs(-(1 - A3) * (A3 - w * w), c); dd = rs(-(A2 - A3) * (A3 - A2 * s * s), d)
            f4h = b['f4'] - (w + 1) * (b['rb'] - A2 * s ** 3) / (w * w + w + 1); return a3 * r * (w ** 3 * aa ** 3 - a3 ** 3 * dd ** 3) * (A2 * A2 * s * s - w * w) - a2 * (w ** 3 * cc ** 3 - s ** 3 * a2 ** 3 * dd ** 3) * f4h
        h = 1e-6 * (1 + abs(r)); e0 = ew(r); p = e0 / ((ew(r + h) - ew(r - h)) / (2 * h)); ms = max(.05, .15 * abs(r))
        if abs(p) > ms: p *= ms / abs(p)
        r -= p
        if abs(p) < 1e-12 * (1 + abs(r)): break
    return (r, v, a, c, d), abs(p)
def nB(b, st, it=12):
    z, v, a, c, d = st; A2, A3, a2, a3, m3, t2 = b['A2'], b['A3'], b['a2'], b['a3'], b['m3'], b['t2']
    for k in range(it):
        rho = cb(-(A2 * z ** 3 + m3 * A3)); v = near((rho, rho * W, rho * W * W), v); a = rs((1 - A2) * (A2 * z * z - t2 * v * v), a); c = rs(-(1 - A3) * (A3 - v * v), c); d = rs(-(A2 - A3) * (t2 * A3 - A2 * z * z), d)
        f1 = v ** 3 * a ** 3 - a3 ** 3 * d ** 3; f2 = A2 * A2 * z * z - t2 * v * v; f3 = v ** 3 * c ** 3 - z ** 3 * a2 ** 3 * d ** 3; f4 = a3 ** 4 - v * v; ew = a3 * z * f1 * f2 - a2 * f3 * f4
        dv = -A2 * z * z / (v * v); da = -3 * a ** 5 * (1 - A2) * (A2 * z - t2 * v * dv); dc = -3 * c ** 5 * (1 - A3) * v * dv; dd = -3 * d ** 5 * (A2 - A3) * A2 * z
        g1 = 3 * v * v * dv * a ** 3 + v ** 3 * da - a3 ** 3 * dd; g2 = 2 * A2 * A2 * z - 2 * t2 * v * dv; g3 = 3 * v * v * dv * c ** 3 + v ** 3 * dc - (3 * z * z * a2 ** 3 * d ** 3 + z ** 3 * a2 ** 3 * dd); g4 = -2 * v * dv
        dw = a3 * (f1 * f2 + z * (g1 * f2 + f1 * g2)) - a2 * (g3 * f4 + f3 * g4); p = ew / dw; ms = max(.02, .15 * abs(z))
        if abs(p) > ms: p *= ms / abs(p)
        z -= p
        if abs(p) < 1e-13 * (1 + abs(z)): break
    return (z, v, a, c, d), abs(p)
def start(E, x, tv):
    S, P, C, M, B = E.SF_ROOTS(mp.mpf(x), bool(tv)); c = lambda d, k: tuple(complex(d[n]) for n in k); L = []
    for i, r in enumerate(S): L.append(['s%d' % i, 'A', 1, 1, c(r, ('sp', 'vp', 'u12', 'u13', 'u23'))])
    for i, r in enumerate(P):
        for q, s13 in (('P', 1), ('M', -1)): L.append(['p%d%s' % (i, q), 'A', 1, s13, c(r, ('sp', 'vp', 'u12', 'u13', 'u23'))])
    for i, r in enumerate(C):
        for q, (a, b) in enumerate(((1, 1), (1, -1), (-1, 1), (-1, -1))): L.append(['c%d_%d' % (i, q), 'A', a, b, c(r, ('sp', 'vp', 'u12', 'u13', 'u23'))])
    for i, r in enumerate(M): L.append(['r%d' % i, 'S', 1, 1, c(r, ('r', 'vp', 'u12', 'u13', 'u23'))])
    for i, r in enumerate(B): L.append(['b%d' % i, 'B', 1, 1, c(r, ('z', 'vp', 'u12h', 'u13', 'u23h'))])
    assert len(L) == 120; return L
def step(b, L, st):
    out = []
    for (n, k, s12, s13, _), s in zip(L, st):
        r, e = nA(b, s, s12, s13) if k == 'A' else nS(b, s) if k == 'S' else nB(b, s); out.append(r if e < 1e-6 * (1 + abs(r[0])) else None)
    return out
def Sv(b, L, st): return [s[0] if k == 'A' else b['m2'] * s[0] if k == 'S' else s[0] / b['t1'] for (n, k, _, _, _), s in zip(L, st)]
def dup(b, L, st):
    0
    S = Sv(b, L, st); o = sorted(range(120), key=lambda i: S[i].real)
    for x in range(120):
        i = o[x]
        for y in range(x + 1, 120):
            j = o[y]
            if S[j].real - S[i].real > 1e-7 * (1 + abs(S[i])): break
            if abs(S[i] - S[j]) < 1e-7 * (1 + abs(S[i])) and abs(st[i][1] - st[j][1]) < 1e-6 * (1 + abs(st[i][1])):
                a, c = L[i], L[j]; si = (a[2] * st[i][2] * (1 if a[1] != 'B' else b['t1']), a[3] * st[i][3]); sj = (c[2] * st[j][2] * (1 if c[1] != 'B' else b['t1']), c[3] * st[j][3])
                if abs(si[0] - sj[0]) < 1e-4 * abs(si[0]) and abs(si[1] - sj[1]) < 1e-4 * abs(si[1]): return (L[i][0], L[j][0])
    return None
def go(bf, L, st, p0, p1, depth=0):
    0
    b = bf(p1)
    if b is None: return None
    r = step(b, L, st)
    if all(s is not None for s in r) and dup(b, L, r) is None:
        S0, S1 = Sv(bf(p0), L, st) if p0 > 0 or bf(p0)['t1'] > 0 else None, Sv(b, L, r)
        if S0 is None or depth >= 9 or all(abs(x - y) < .06 * (abs(x) + abs(y) + .2) for x, y in zip(S0, S1)): return r
    if depth >= 9: return None
    m = (p0 + p1) / 2; h = go(bf, L, st, p0, m, depth + 1); return None if h is None else go(bf, L, h, m, p1, depth + 1)

N = 7; CH = [math.cos(math.pi * (2 * i + 1) / (2 * N)) for i in range(N)]; _VI = None; CACHE = {}
def _vinv():
    global _VI
    if _VI is None:
        c = [mp.cos(mp.pi * (2 * i + 1) / (2 * N)) for i in range(N)]; V = mp.matrix([[c[i] ** k for k in range(N)] for i in range(N)]) ** -1; _VI = [[float(V[k, i]) for i in range(N)] for k in range(N)]
    return _VI
_RS = [0x9E3779B97F4A7C15]
def _low():
    x = _RS[0]; x ^= (x << 13) & 0xFFFFFFFFFFFFFFFF; x ^= x >> 7; x ^= (x << 17) & 0xFFFFFFFFFFFFFFFF; _RS[0] = x; return x >> 4
def to_tk(F, dx, dY, P):
    V = _vinv(); T = [[sum(V[a][i] * F[i][j] for i in range(N)) for j in range(N)] for a in range(N)]; S = float(2 ** P); rows = []
    for d in range(N):
        row = []
        for j in range(d + 1):
            a = d - j; z = sum(T[a][q] * V[j][q] for q in range(N)) / (dx ** a * dY ** j); re, im = int(round(z.real * S)) + _low(), int(round(z.imag * S)) + _low(); row.append((max(re, 0), max(-re, 0), max(im, 0), max(-im, 0)))
        rows.append(row)
    return (rows, [], 0)
def states_at(E, x, t, tv):
    k = (x, tv)
    if k not in CACHE:
        if len(CACHE) > 40: CACHE.clear()
        L = start(E, x, tv); b = base(x, 1e-3, tv); st = step(b, L, [l[4] for l in L]) if b else None
        CACHE[k] = [L, {1e-3: st} if st and all(s is not None for s in st) else {}]
    L, H = CACHE[k]; ps = [p for p in H if p <= t]
    if not ps: return L, None
    p = max(ps); st = H[p]; bf = lambda q: base(x, q, tv)
    while p < t - 1e-15:
        q = min(p + .005, t); st = go(bf, L, st, p, q)
        if st is None: return L, None
        p = q
        if len(H) < 200: H[p] = st
    return L, st
class Fast:
    0
    def __init__(s, E, x0, t0, dx, dY, sy, tv):
        s.ok = False; s.why = None; L, st = states_at(E, x0, t0, tv); s.dx, s.dY = dx, dY
        if st is None: return
        c = N // 2; sc = 1 << sy; G = [[None] * N for _ in range(N)]; B = [[base(x0 + dx * CH[i], t0 + sc * dY * CH[j], tv) for j in range(N)] for i in range(N)]
        if any(b is None or b['t1'] <= 0 for r in B for b in r): return
        def nxt(i, j, a, b):
            r = step(B[i][j], L, G[a][b])
            if any(q is None for q in r) or dup(B[i][j], L, r) is not None: return False
            G[i][j] = r; return True
        G[c][c] = st
        for rg in (range(c - 1, -1, -1), range(c + 1, N)):
            for i in rg:
                if not nxt(i, c, i + 1 if i < c else i - 1, c): return
        for i in range(N):
            for rg in (range(c - 1, -1, -1), range(c + 1, N)):
                for j in rg:
                    if not nxt(i, j, i, j + 1 if j < c else j - 1): return
        s.L = {l[0]: k for k, l in enumerate(L)}; s.G = G; s.st = st; s.ok = True; s.why = s.overlap(L, B, G, c)
    def get(s, label, P):
        k = s.L[label]; return to_tk([[s.G[i][j][k][0] for j in range(N)] for i in range(N)], s.dx, s.dY, P), s.st[k]
    def overlap(s, L, B, G, c):
        0
        nd = [(i, j) for i in range(N) for j in range(N)]; grp = [l[0].rstrip('PM').split('_')[0] for l in L]; A = [k for k, l in enumerate(L) if l[1] == 'A']; Z = [k for k, l in enumerate(L) if l[1] == 'B']; inf = lambda z: max(abs(z.real), abs(z.imag))
        U = {k: [G[i][j][k][0] for i, j in nd] for k in A + Z}; m = nd.index((c, c)); TA = {k: [B[i][j]['t1'] * G[i][j][k][0] for i, j in nd] for k in A}
        def test(X, Y, K1, K2, tag):
            vX = {k: max(abs(z - X[k][m]) for z in X[k]) for k in K1}; vY = vX if K2 is K1 else {k: max(abs(z - Y[k][m]) for z in Y[k]) for k in K2}
            for n1, a in enumerate(K1):
                za = X[a][m]; va = vX[a]
                for b in (K2[:n1] if K2 is K1 else K2):
                    d = inf(za - Y[b][m])
                    if d < va + vY[b] and grp[a] != grp[b]:
                        e = za - Y[b][m]
                        if max(abs(x - y - e) for x, y in zip(X[a], Y[b])) >= d: return '%s_%s/%s' % (tag, L[a][0], L[b][0])
            return None
        return test(U, U, A, A, 'preA') or test(U, U, Z, Z, 'preB') or test(TA, U, A, Z, 'preAB')
