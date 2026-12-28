import itertools, math
P = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
Q = lambda a, b: P.index((min(a, b), max(a, b)))
T64 = 1 << 64

def _psi(k):
    o = [b for b in range(4) if b != k]
    D = {(b, b, Q(k, b)): 1 for b in o}
    for b, c in itertools.combinations(o, 2):
        D[b, c, Q(k, b)] = 1
        D[b, c, Q(k, c)] = 1
        D[b, c, Q(b, c)] = -1
    return D

def _sig(k, d):
    D = dict(_psi(k))
    q = Q(k, d)
    for t, v in _psi(d).items():
        D[t] = D.get(t, 0) + v
    for a in range(4):
        for b in range(a, 4):
            D[a, b, q] = D.get((a, b, q), 0) - (1 if a == b else 2)
    return {t: v for t, v in D.items() if v}
order = lambda D: [(v,) + t for t, v in sorted(D.items(), key=lambda t: (t[0][2], t[0][0], t[0][1]))]
PSI = [order(_psi(k)) for k in range(4)]
SIG = {(k, d): order(_sig(k, d)) for k in range(4) for d in range(4) if k != d}
pwU = lambda b, e: T64 if e == 0 else (b ** e >> 64 * (e - 1)) + 1
mulU = lambda a, b: (a * b >> 64) + 1

class Phi:

    def __init__(s, D):
        s.D = D
        s.G, s.E = (D['G'], D['E'])
        s.memo = {}

    def row(s, l, j):
        return tuple(l[3 * j:3 * j + 3])

    def mc(s, a):
        return T64 if a == 0 else s.D['rhoC'][a - 1]

    def me(s, a):
        return (0, 0, 0) if a == 0 else s.row(s.G, a - 1)

    def te(s, t):
        return tuple((x + y + z for x, y, z in zip(s.me(t[1]), s.me(t[2]), s.row(s.E, 4 + t[3]))))

    def ax(s, k, e):
        h, l = (s.D['hi'][k], s.D['lo'][k])
        return pwU(h, e) if e >= 0 else pwU((1 << 128) // l + 1, -e) if l > 0 else None

    def sg(s, e):
        if e not in s.memo:
            a = [s.ax(k, e[k]) for k in range(3)]
            s.memo[e] = None if None in a else mulU(mulU(a[0], a[1]), a[2])
        return s.memo[e]

    def den(s, p):
        return s.mc(p[1]) * s.mc(p[2]) * s.D['rl'][p[3]]

    def tau(s, p, t):
        g = s.sg(tuple((x - y for x, y in zip(s.te(t), s.te(p)))))
        return None if g is None else s.mc(t[1]) * s.mc(t[2]) * s.D['rh'][t[3]] * g // s.den(p) + 1

    def tsum(s, p, l):
        v = [s.tau(p, t) for t in l]
        return None if None in v else sum((abs(t[0]) * x for t, x in zip(l, v)))

    def mtau(s, k, d):
        g = s.sg(tuple((x - y for x, y in zip(s.me(k), s.me(d)))))
        return None if g is None else s.mc(k) * g // s.mc(d) + 1

    def body(s, k, d):
        b = None
        for i, p in enumerate(PSI[k]):
            if s.den(p) <= 0:
                continue
            q = s.tsum(p, PSI[k])
            if q is None or q >= 2 * T64:
                continue
            S, R = (s.tsum(p, SIG[k, d]), s.tsum(p, PSI[d]))
            if S is None or R is None:
                continue
            L, Sf, Rf = ((2 * T64 - q) / T64, S / T64, R / T64)
            c = math.sqrt((Sf + math.sqrt(Sf * Sf + 4 * L * Rf)) / (2 * L))
            C = int(c * 1.0001 * T64) + 2
            if S * C ** 2 * (1 << 128) + R * (1 << 256) < C ** 4 * (2 * T64 - q) and (b is None or C < b[0]):
                b = (C, i)
        return b

    def search(s, dl=(3, 2, 1, 0)):
        best = None
        for d in dl:
            piv, c, tot, ok = ([0] * 4, [0] * 4, 0, True)
            for k in range(4):
                if k == d:
                    continue
                b = s.body(k, d)
                m = s.mtau(k, d)
                if b is None or m is None:
                    ok = False
                    break
                c[k], piv[k] = b
                tot += m * b[0]
            if ok and (best is None or tot < best[0]):
                best = (tot, d, piv, c)
            if ok and tot < 1 << 128:
                break
        if best is None:
            return None
        return (best[0] / (1 << 128), dict(s.D, d=best[1], piv=best[2], c=best[3]))

def check(D):
    s = Phi(D)
    d = D['d']
    tot = 1 << 128
    if not (d < 4 and s.mc(d) > 0):
        return False
    for k in range(4):
        if k == d:
            continue
        p = PSI[k][D['piv'][k]]
        if s.den(p) <= 0:
            return False
        q, S, R, m = (s.tsum(p, PSI[k]), s.tsum(p, SIG[k, d]), s.tsum(p, PSI[d]), s.mtau(k, d))
        C = D['c'][k]
        if None in (q, S, R, m) or not S * C ** 2 * (1 << 128) + R * (1 << 256) < C ** 4 * max(0, 2 * T64 - q):
            return False
        tot += m * C
    return tot < 2 << 128

def lean(D, name):
    L = lambda l: '[' + ', '.join(('(%d)' % x if x < 0 else '%d' % x for x in l)) + ']'
    return 'def %s : PhiD where\n' % name + ''.join(('  %s := %s\n' % (k, D[k] if k == 'd' else L(D[k])) for k in ('G', 'E', 'rhoC', 'rh', 'rl', 'hi', 'lo', 'd', 'piv', 'c')))
