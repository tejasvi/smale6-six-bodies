pass
ONE = 1 << 96
BASE = {'U': (1, 2), 'K0': (1, 2), 'Lb': (3, 2), 'Ls': (3, 2)}

def opt(P, O, chart, one=ONE, comp=None):
    pass
    comp = comp or {}
    P = [tuple(n) for n in P]; e1, e2 = BASE[chart]; mono = []; new = []; pos = []; cache = {}
    def rel(n):
        k = len(new); t = n[0]
        if t in ('add', 'sub', 'mul'): q = (t, k - n[1], k - n[2])
        elif t in ('neg', 'conj', 'norm'): q = (t, k - n[1]) + tuple(n[2:])
        elif t == 'smul': q = (t, n[1], k - n[2])
        else: q = n
        new.append(q); return k
    def pin(b):
        if ('p', b) not in cache: cache['p', b] = rel(('pv', b))
        return cache['p', b]
    def power(key, x, n):
        if n == 1: return x
        if (key, n) not in cache:
            if n % 2: cache[key, n] = None; y = power(key, x, n - 1); cache[key, n] = rel(('mul', y, x))
            else: y = power(key, x, n // 2); cache[key, n] = rel(('mul', y, y))
        return cache[key, n]
    def monomial(i, j):
        if (i, j) in cache: return cache[i, j]
        if (i, j) in comp:
            f = [monomial(*x) for x in sorted(comp[i, j], key=lambda x: x[0] - 9 * x[1])]; r = f[0]
            for g in f[1:]: r = rel(('mul', r, g))
            cache[i, j] = r; return r
        k = min(i // e1, j // e2); f = []
        if k: f.append(power('q', base(), k))
        if i - k * e1: f.append(power('a', pin(0), i - k * e1))
        if j - k * e2: f.append(power('b', pin(1), j - k * e2))
        r = f[0]
        for g in f[1:]: r = rel(('mul', r, g))
        if len(f) == 1 and i + j >= 12: n = new[r]; r = rel(('mul', r - n[1], r - n[2]))
        cache[i, j] = r; return r
    def base():
        if 'base' not in cache: a, b = power('a', pin(0), e1), power('b', pin(1), e2); cache['base'] = rel(('mul', a, b))
        return cache['base']
    for n in P:
        t, L = n[0], len(mono); g = lambda x: mono[L - x]; a = lambda x: pos[L - x]; m = None
        if t == 'pv' and n[1] < 2: m = (1, 0) if n[1] == 0 else (0, 1)
        elif t == 'cst' and n[1] == one and not (len(n) > 2 and n[2]): m = (0, 0)
        elif t == 'mul' and g(n[1]) is not None and g(n[2]) is not None: m = (g(n[1])[0] + g(n[2])[0], g(n[1])[1] + g(n[2])[1])
        elif t in ('norm',) and g(n[1]) is not None: m = g(n[1])
        mono.append(m)
        if m is not None and m != (0, 0): pos.append(('m', m))
        elif t in ('fv', 'pv', 'cst'): pos.append(('n', n))
        else: pos.append(('o', t, n, L))
    mem = {}
    def build(i):
        k = pos[i]
        if k[0] == 'm': return monomial(*k[1])
        if k[0] == 'n':
            if k[1] not in mem: mem[k[1]] = rel(k[1])
            return mem[k[1]]
        return mem[i]
    need = set(); st = list(O)
    while st:
        i = st.pop()
        if i in need: continue
        need.add(i); k = pos[i]
        if k[0] == 'o': n = k[2]; st += [i - n[1], i - n[2]] if n[0] in ('add', 'sub', 'mul') else [i - n[2]] if n[0] == 'smul' else [i - n[1]]
    for i in range(len(P)):
        if i in need and pos[i][0] == 'o':
            n = pos[i][2]; t = n[0]
            if t in ('add', 'sub'): mem[i] = rel((t, build(i - n[1]), build(i - n[2])))
            elif t == 'mul':

                x, y = i - n[1], i - n[2]
                if mono[x] == (0, 0): mem[i] = build(y)
                elif mono[y] == (0, 0): mem[i] = build(x)
                else: mem[i] = rel((t, build(x), build(y)))
            elif t == 'smul': mem[i] = rel((t, n[1], build(i - n[2])))
            else: mem[i] = rel((t, build(i - n[1])) + tuple(n[2:]))
    return new, [build(o) for o in O]

def evalp(P, xs, ps, one=ONE):
    from fractions import Fraction as F
    v = []
    for n in P:
        t = n[0]; g = lambda x: v[len(v) - x]
        v.append(xs[n[1]] if t == 'fv' else ps[n[1]] if t == 'pv' else (F(n[1], one), F(n[2], one) if len(n) > 2 else F(0)) if t == 'cst' else
                 tuple(a + b for a, b in zip(g(n[1]), g(n[2]))) if t == 'add' else tuple(a - b for a, b in zip(g(n[1]), g(n[2]))) if t == 'sub' else
                 (lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]))(g(n[1]), g(n[2])) if t == 'mul' else tuple(n[1] * a for a in g(n[2])) if t == 'smul' else tuple(-a for a in g(n[1])) if t == 'neg' else (g(n[1])[0], -g(n[1])[1]) if t == 'conj' else g(n[1]))
    return v

def same(P, O, Q, R, nx, n=3, seed=5):
    pass
    import random
    from fractions import Fraction as F
    rn = random.Random(seed); r = lambda: F(rn.randint(-50, 50), rn.randint(1, 9))
    for _ in range(n):
        xs = [(r(), r()) for _ in range(nx)]; ps = [(r(), F(0)) for _ in range(3)]; a, b = evalp(P, xs, ps), evalp(Q, xs, ps)
        if [a[o] for o in O] != [b[o] for o in R]: return False
    return True

if __name__ == '__main__':
    import json, os, sys
    J = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), 'data', 'charts')
    for ch in ('U', 'K0', 'Lb', 'Ls'):
        d = json.load(open(os.path.join(J, 'C5_JOINED_%s_S04_v2.json' % ch)))
        for a, b in (('FP_nonorm', 'FO_nonorm'), ('FU_nonorm', 'OU_nonorm')):
            P, O = d[a], d[b]; Q, R = opt(P, O, ch); print(ch, a, len(P), '->', len(Q), 'same', same([tuple(n) for n in P], O, Q, R, 8))
