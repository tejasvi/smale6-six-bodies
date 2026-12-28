"""tubes.py: the same computation as tubes.cpp, operation for operation, in plain Python (about 100 times slower), for places without a compiler."""
import math, os, re
def basis(g):
    m = [(d - b - c, b, c) for d in range(g + 1) for c in range(d + 1) for b in range(d - c + 1)]; ix = {q: i for i, q in enumerate(m)}
    return m, [(i, j, ix[tuple(p + q for p, q in zip(x, y))]) for i, x in enumerate(m) for j, y in enumerate(m) if sum(x) + sum(y) <= g], [ix.get(q, 0) for q in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
BS = [basis(g) for g in range(7)]
def programs():
    s = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'equations.inc')).read()
    return {k: ([(o, int(a), int(b)) for o, a, b in re.findall(r"\{'(\w)',(-?\d+),(-?\d+)\}", re.search(r'Ins %s\[\] = (.*);' % k, s).group(1))], [int(v) for v in re.search(r'int %s_OUT\[\] = \{(.*?)\}' % k, s).group(1).split(',')]) for k in ('ROOT', 'CLASS')}
PR = programs()
def zeros(n): return [0.0] * n, [0.0] * n
def add(x, y): return [p + q for p, q in zip(x[0], y[0])], [p + q for p, q in zip(x[1], y[1])]
def sub(x, y): return [p - q for p, q in zip(x[0], y[0])], [p - q for p, q in zip(x[1], y[1])]
def times(x, k): return [p * k for p in x[0]], [p * k for p in x[1]]
def mul(B, x, y):
    n = len(B[0]); a = [0.0] * n; b = [0.0] * n; xa, xb = x; ya, yb = y
    for i, j, t in B[1]: a[t] = a[t] + (xa[i] * ya[j] - xb[i] * yb[j]); b[t] = b[t] + (xa[i] * yb[j] + xb[i] * ya[j])
    return a, b
def run(P, n, B, par, x, slopes):
    N = len(B[0]); V = []; D = []
    for o, a, b in P[0]:
        if o == 'p': v = par[a]
        elif o == 'f': v = x[a]
        elif o == 'c': v = zeros(N); v[0][0] = a / 4.0; v[1][0] = b / 4.0
        elif o == 'k': v = times(V[a], float(b))
        elif o == 'a': v = add(V[a], V[b])
        elif o == 's': v = sub(V[a], V[b])
        else: v = mul(B, V[a], V[b])
        V.append(v)
        if not slopes: continue
        r = []
        for j in range(n):
            d = None
            if o == 'f':
                if a == j: d = zeros(N); d[0][0] = 1.0
            elif o == 'k': d = D[a][j] and times(D[a][j], float(b))
            elif o in 'as':
                p, q = D[a][j], D[b][j]
                if p and q: d = add(p, q) if o == 'a' else sub(p, q)
                elif p: d = p
                elif q: d = q if o == 'a' else sub(zeros(N), q)
            elif o == 'm':
                p, q = D[a][j], D[b][j]
                if q: d = mul(B, V[a], q)
                if p: u = mul(B, p, V[b]); d = add(d, u) if q else u
            r.append(d)
        D.append(r)
    return [V[i] for i in P[1]], [D[i][j] or zeros(N) for i in P[1] for j in range(n)] if slopes else None
def cm(p, q): return p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]
def inverse(n, J):
    M = [[(J[n * i + j][0][0], J[n * i + j][1][0]) if j < n else (1.0 if j - n == i else 0.0, 0.0) for j in range(2 * n)] for i in range(n)]
    for c in range(n):
        p, best = c, -1.0
        for i in range(c, n):
            q = abs(M[i][c][0]) + abs(M[i][c][1])
            if q > best: best = q; p = i
        M[c], M[p] = M[p], M[c]; q = M[c][c]; u = q[0] * q[0] + q[1] * q[1]; q = q[0] / u, (0.0 - q[1]) / u; M[c] = [cm(v, q) for v in M[c]]
        for i in range(n):
            if i != c: f = M[i][c]; M[i] = [(v[0] - w[0], v[1] - w[1]) for v, w in zip(M[i], (cm(f, k) for k in M[c]))]
    return [M[i][n + j] for i in range(n) for j in range(n)]
def cut(x, n): return x[0][:n], x[1][:n]
def tube(P, n, par, x, g):
    B0, B6, B2 = BS[0], BS[6], BS[g]; _, J = run(P, n, B0, [cut(s, 1) for s in par], [cut(s, 1) for s in x], True); Q = inverse(n, J)
    for _ in range(9):
        F, _j = run(P, n, B6, par, x, False)
        for i in range(n):
            for k in range(1, 84):
                a = b = 0.0
                for j in range(n): q = cm(Q[n * i + j], (F[j][0][k], F[j][1][k])); a = a + q[0]; b = b + q[1]
                x[i][0][k] = x[i][0][k] - a; x[i][1][k] = x[i][1][k] - b
    N = len(B2[0]); _, J = run(P, n, B2, [cut(s, N) for s in par], [cut(s, N) for s in x], True); Q = inverse(n, J); Y = []
    for q in Q: s = zeros(N); s[0][0] = q[0]; s[1][0] = q[1]; Y.append(s)
    for _ in range(4):
        Z = []
        for i in range(n):
            for j in range(n):
                a = zeros(N)
                for l in range(n): a = add(a, mul(B2, J[n * i + l], Y[n * l + j]))
                a = sub(zeros(N), a)
                if i == j: a[0][0] = a[0][0] + 2.0
                Z.append(a)
        M = []
        for i in range(n):
            for j in range(n):
                a = zeros(N)
                for l in range(n): a = add(a, mul(B2, Y[n * i + l], Z[n * l + j]))
                M.append(a)
        Y = M
    return x, Y
U60 = 2.0 ** 60
def out(s, e=0): return [int(round(math.ldexp(v, e) * U60)) for q in s for v in q]
class Tubes:
    """answers as the compiled program does"""
    def __init__(s): s.par = [zeros(84) for _ in range(5)]
    def say(s, k, v): s.par[3], s.par[4] = [([float(q) / U60 for q in v[168 * j:168 * j + 84]], [float(q) / U60 for q in v[168 * j + 84:168 * j + 168]]) for j in (0, 1)]
    def ask(s, k, v, n, m, w=0):
        if k == 'I':
            L = []
            for j in (3, 4):
                q = mul(BS[6], s.par[j], s.par[j]); u = q[0][0] * q[0][0] + q[1][0] * q[1][0]; x = zeros(84); x[0][0] = q[0][0] / u; x[1][0] = (0.0 - q[1][0]) / u
                for _ in range(4): t = sub(zeros(84), mul(BS[6], q, x)); t[0][0] = t[0][0] + 2.0; x = mul(BS[6], x, t)
                L += out(x)
        elif k == 'R':
            g, v = v[0], [float(q) / U60 for q in v[1:]]
            for t in range(3): s.par[t] = zeros(84); s.par[t][0][0] = v[2 * t]; s.par[t][0][BS[6][2][t]] = v[2 * t + 1]
            x = [zeros(84), zeros(84)]
            for j in (0, 1): x[j][0][0] = v[6 + 2 * j]; x[j][1][0] = v[7 + 2 * j]
            x, Y = tube(PR['ROOT'], 2, s.par[:3], x, g); L = [q for z in x + Y for q in out(z)]
        else:
            g, r, c, v = v[0], v[1:6], v[6:11], [float(q) / U60 for q in v[11:]]; x = [zeros(84) for _ in range(5)]
            for j in range(5): x[j][0][0] = math.ldexp(v[2 * j], c[j]); x[j][1][0] = math.ldexp(v[2 * j + 1], c[j])
            x, Y = tube(PR['CLASS'], 5, s.par, x, g); L = [q for j in range(5) for q in out(x[j], -c[j])] + [q for j in range(5) for i in range(5) for q in out(Y[5 * j + i], -c[j] - r[i])]
        assert len(L) == n * 84 + m * w; return [L[84 * i:84 * i + 84] for i in range(n)], [L[84 * n + w * i:84 * n + w * i + w] for i in range(m)]
