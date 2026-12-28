"""numbers_.py: centre and approximate inverse of a certificate out of the box centre and a coarse start, in whole numbers only.
A complex number is a pair (re, im) of integers in units of 2^-B.  System of equations: a list of steps (systems.json); derivatives by the chain rule."""
import json, math, os
B = 256; ONE = 1 << 64; H = 1 << (B - 1)
def mul(a, b): return ((a[0] * b[0] - a[1] * b[1] + H) >> B, (a[0] * b[1] + a[1] * b[0] + H) >> B)
def div(a, b):
    n = b[0] * b[0] + b[1] * b[1]; return (((a[0] * b[0] + a[1] * b[1]) << B) // n, ((a[1] * b[0] - a[0] * b[1]) << B) // n)
Z = (0, 0)
def run(P, pc, z):
    """values and derivatives after the 7 unknowns of the outputs"""
    V, D = [], []; n = len(z); I = (1 << B, 0)
    for t in P['ins']:
        o = t[0]
        if o == 'v': V.append((pc[t[1]] << (B - 64), 0) if t[1] < 3 else z[t[1] - 3]); D.append({} if t[1] < 3 else {t[1] - 3: I})
        elif o == 'c': V.append((int(t[1] * 1) << B, int(t[2] * 1) << B)); D.append({})
        elif o == 'd': V.append((t[1] << (B - t[3]), t[2] << (B - t[3]))); D.append({})
        elif o in 'as':
            s = 1 if o == 'a' else -1; a, b = V[t[1]], V[t[2]]; V.append((a[0] + s * b[0], a[1] + s * b[1])); d = dict(D[t[1]])
            for k, v in D[t[2]].items(): w = d.get(k, Z); d[k] = (w[0] + s * v[0], w[1] + s * v[1])
            D.append(d)
        elif o == 'm':
            a, b = V[t[1]], V[t[2]]; V.append(mul(a, b)); d = {k: mul(v, b) for k, v in D[t[1]].items()}
            for k, v in D[t[2]].items(): w = d.get(k, Z); u = mul(v, a); d[k] = (w[0] + u[0], w[1] + u[1])
            D.append(d)
        elif o == 'n': V.append((-V[t[1]][0], -V[t[1]][1])); D.append({k: (-v[0], -v[1]) for k, v in D[t[1]].items()})
        elif o == 'k': c, e = int(t[2]), int(t[3]); g = lambda a: (c * a[0] - e * a[1], c * a[1] + e * a[0]); V.append(g(V[t[1]])); D.append({k: g(v) for k, v in D[t[1]].items()})
        elif o == 'p':
            a, m = V[t[1]], t[2]; q = I
            for _ in range(m - 1): q = mul(q, a)
            V.append(mul(q, a)); f = (m * q[0], m * q[1]); D.append({k: mul(v, f) for k, v in D[t[1]].items()})
        else: raise ValueError(o)
    return [V[i] for i in P['out']], [[D[i].get(j, Z) for j in range(n)] for i in P['out']]
def solve(M, R):
    """M X = R by elimination with the largest pivot; R a list of rows"""
    n = len(M); A = [list(M[i]) + list(R[i]) for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(A[i][c][0]) + abs(A[i][c][1])); A[c], A[p] = A[p], A[c]; q = div((1 << B, 0), A[c][c]); A[c] = [mul(v, q) for v in A[c]]
        for i in range(n):
            f = A[i][c]
            if i != c and (f[0] or f[1]): A[i] = [(v[0] - u[0], v[1] - u[1]) for v, u in ((v, mul(f, w)) for v, w in zip(A[i], A[c]))]
    return [r[n:] for r in A]
def flt(v):
    """the double next to v 2^-B, ties to even"""
    return v / (1 << B)
def newton(P, pc, z, steps=12):
    z = [(int(a * (1 << B)) if isinstance(a, float) else a, int(b * (1 << B)) if isinstance(b, float) else b) for a, b in z]
    for _ in range(steps):
        F, J = run(P, pc, z); d = solve(J, [[f] for f in F]); z = [(a[0] - b[0][0], a[1] - b[0][1]) for a, b in zip(z, d)]
        if max(abs(b[0][0]) + abs(b[0][1]) for b in d) < 1 << (B - 130): break
    return z
def rnd20(v):
    if v == 0: return 0
    q = 2.0 ** (math.frexp(abs(v))[1] - 20); return int(round(round(v / q) * q * ONE))
SYS = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'systems.json')))
