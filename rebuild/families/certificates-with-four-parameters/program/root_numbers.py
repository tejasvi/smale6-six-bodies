"""root_numbers.py: the numbers of a certificate with four parameters and six complex unknowns: the root of six equations at the middle of the box, its slopes in the parameters, the inverse of the
derivative and the derivative itself, all rounded to whole numbers. Fixed-point arithmetic with whole numbers (200 binary places), nothing else, so every machine gives the same numbers."""
import re
P = 200; ONE = 1 << P; H = 1 << (P - 1)
def parse(s):                              # (.add (.var 0) (.cst (a) (b))) .. -> nested tuples
    T = re.findall(r'\(|\)|\.[a-zA-Z]+|-?\d+', s); i = 0
    def num():
        nonlocal i
        if T[i] == '(': v = int(T[i + 1]); i += 3
        else: v = int(T[i]); i += 1
        return v
    def ex():
        nonlocal i
        op = T[i + 1]; i += 2
        if op == '.var': r = ('var', num())
        elif op == '.cst': a = num(); r = ('cst', a, num())
        elif op == '.neg': r = ('neg', ex())
        else: a = ex(); r = (op[1:], a, ex())
        assert T[i] == ')'; i += 1; return r
    return ex()
class System:
    """six equations as one list of steps, every step once"""
    def __init__(s, rows):
        s.L = []; ix = {}
        def put(e):
            if e in ix: return ix[e]
            k = (e[0],) + tuple(put(x) if isinstance(x, tuple) else x for x in e[1:]); ix[e] = len(s.L); s.L.append(k); return ix[e]
        s.out = [put(r) for r in rows]
    def run(s, x, slopes):
        """values at x (10 numbers (re, im)); slopes: with respect to all ten variables"""
        V = []; D = []
        for o in s.L:
            k = o[0]
            if k == 'var': V.append(x[o[1]]); d = {o[1]: (ONE, 0)}
            elif k == 'cst': V.append((o[1] << (P - 80), o[2] << (P - 80))); d = {}
            elif k == 'neg': a = V[o[1]]; V.append((-a[0], -a[1])); d = {j: (-q[0], -q[1]) for j, q in D[o[1]].items()} if slopes else None
            elif k in ('add', 'sub'):
                a, b = V[o[1]], V[o[2]]; g = 1 if k == 'add' else -1; V.append((a[0] + g * b[0], a[1] + g * b[1]))
                if slopes:
                    d = dict(D[o[1]])
                    for j, q in D[o[2]].items(): r = d.get(j, (0, 0)); d[j] = (r[0] + g * q[0], r[1] + g * q[1])
            else:
                (a, b), (c, e) = V[o[1]], V[o[2]]; V.append(((a * c - b * e) >> P, (a * e + b * c) >> P))
                if slopes:
                    d = {j: ((q[0] * c - q[1] * e) >> P, (q[0] * e + q[1] * c) >> P) for j, q in D[o[1]].items()}
                    for j, q in D[o[2]].items(): r = d.get(j, (0, 0)); d[j] = (r[0] + ((q[0] * a - q[1] * b) >> P), r[1] + ((q[0] * b + q[1] * a) >> P))
            if slopes: D.append(d)
        return [V[i] for i in s.out], ([D[i] for i in s.out] if slopes else None)
def mul(a, b): return (a[0] * b[0] - a[1] * b[1]) >> P, (a[0] * b[1] + a[1] * b[0]) >> P
def rec(a): n = a[0] * a[0] + a[1] * a[1]; return (a[0] << 2 * P) // n, (-a[1] << 2 * P) // n
def inverse(M):
    n = len(M); W = [list(r) + [(ONE if i == j else 0, 0) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(W[i][c][0]) + abs(W[i][c][1])); W[c], W[p] = W[p], W[c]; q = rec(W[c][c]); W[c] = [mul(x, q) for x in W[c]]
        for i in range(n):
            f = W[i][c]
            if i != c and f != (0, 0): W[i] = [(x[0] - t[0], x[1] - t[1]) for x, t in zip(W[i], (mul(f, y) for y in W[c]))]
    return [r[n:] for r in W]
def at(x, b): return (x + (1 << (P - b - 1))) >> (P - b)      # rounded to b binary places
def certificate(S, pc, start):
    """pc: middle of the box, unit 2^-80; start: (re, im) of the six unknowns, unit 2^-16. Gives cR, cI, V (12 x 4), Y (12 x 12) with unit 2^-80, and the derivative (6 x 6)"""
    p = [(x << (P - 80), 0) for x in pc]; z = [(a << (P - 16), b << (P - 16)) for a, b in start]
    for it in range(40):
        F, D = S.run(p + z, True); J = [[d.get(4 + j, (0, 0)) for j in range(6)] for d in D]; I = inverse(J); st = [tuple(sum(mul(I[i][j], F[j])[k] for j in range(6)) for k in (0, 1)) for i in range(6)]; z = [(a[0] - b[0], a[1] - b[1]) for a, b in zip(z, st)]
        if max(abs(v) for b in st for v in b) < 1 << (P - 125): break
    else: raise ValueError('no root')
    F, D = S.run(p + z, True); J = [[d.get(4 + j, (0, 0)) for j in range(6)] for d in D]; I = inverse(J); G = [[d.get(t, (0, 0)) for t in range(4)] for d in D]
    W = [[tuple(-sum(mul(I[i][j], G[j][t])[k] for j in range(6)) for k in (0, 1)) for t in range(4)] for i in range(6)]
    V = [[at(W[i % 6][t][i // 6], 80) for t in range(4)] for i in range(12)]; Y = [[at(I[i % 6][j % 6][0] if (i < 6) == (j < 6) else (-1 if i < 6 else 1) * I[i % 6][j % 6][1], 80) for j in range(12)] for i in range(12)]
    return [at(a, 80) for a, b in z], [at(b, 80) for a, b in z], V, Y, J
def back(Y):
    """the inverse of the 12 x 12 matrix Y (unit 2^-80), rounded, same unit"""
    Q = 300; n = len(Y); W = [[x << (Q - 80) for x in r] + [(1 << Q) if i == j else 0 for j in range(n)] for i, r in enumerate(Y)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(W[i][c])); W[c], W[p] = W[p], W[c]; q = (1 << 2 * Q) // W[c][c]; W[c] = [(x * q) >> Q for x in W[c]]; R = W[c]
        for i in range(n):
            f = W[i][c]
            if i != c and f: W[i] = [x - ((f * y) >> Q) for x, y in zip(W[i], R)]
    return [[(x + (1 << (Q - 81))) >> (Q - 80) for x in r[n:]] for r in W]
def systems(path):
    R = {}
    for l in open(path): q = re.match(r'noncomputable def rows(\w+)_R(\d) : CE := (.*)', l); R.setdefault(q.group(1), {})[int(q.group(2))] = parse(q.group(3))
    return {k: System([v[i] for i in range(6)]) for k, v in R.items()}
