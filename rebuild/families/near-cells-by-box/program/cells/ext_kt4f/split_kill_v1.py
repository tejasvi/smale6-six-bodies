import os as os_
ROOT_ = os_.path.abspath(__file__)
for _ in range(4):
    ROOT_ = os_.path.dirname(ROOT_)
import os, sys
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, 'pylib')] + [p for p in (ROOT_ + '/program/light', ROOT_ + '/program/models', ROOT_ + '/program/order') if os.path.isdir(p)]
SC = 1 << 80
OW = 1 << 191
MON = [(), (0,), (1,), (2,), (0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 0, 0), (0, 0, 1), (0, 1, 1), (0, 0, 2), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
MIX = {m: i for i, m in enumerate(MON)}
WPOS, C3POS = (MON[4:10], MON[10:])

def polys(DC):
    c = list(DC['cR']) + list(DC['cI'])
    return ([[c[a]] + list(DC['V'][a][:3]) + [DC['W'][a].get(p, 0) for p in WPOS] + [DC['C3'][a].get(p, 0) for p in C3POS] for a in range(14)], list(DC['rR']) + list(DC['rI']))

def shift(k, D):
    A = [0] * 20
    for i, m in enumerate(MON):
        if not k[i]:
            continue
        w = k[i] * SC ** (3 - len(m))
        for mask in range(1 << len(m)):
            d = 1
            for j in range(len(m)):
                if not mask >> j & 1:
                    d *= D[m[j]]
            A[MIX[tuple(sorted((m[j] for j in range(len(m)) if mask >> j & 1)))]] += w * d
    return A

def part(DC, lo, hi):
    import w_convert_v3 as WC
    pc = [(a + b) // 2 for a, b in zip(lo, hi)]
    h = [max(b - c, c - a) for a, b, c in zip(lo, hi, pc)]
    D = [pc[t] - DC['pc'][t] for t in range(3)]
    Z, r = polys(DC)
    Y, R = ([], [])
    for k, rr in zip(Z, r):
        A = shift(k, D)
        y = [(2 * A[i] + SC ** (3 - len(m))) // (2 * SC ** (3 - len(m))) for i, m in enumerate(MON)]
        e = rr * SC ** 3
        for i, m in enumerate(MON):
            w = abs(A[i] - y[i] * SC ** (3 - len(m)))
            for t in m:
                w *= h[t]
            e += w
        Y.append(y)
        R.append(-(-e // SC ** 3))
    C3 = [dict(zip(C3POS, y[10:])) for y in Y]
    return dict(n=7, pc=pc, h=h, cR=[y[0] for y in Y[:7]], cI=[y[0] for y in Y[7:]], V=[y[1:4] for y in Y], W=[dict(zip(WPOS, y[4:10])) for y in Y], C3=C3, rR=R[:7], rI=R[7:], cbnd=[WC.cbnd_of(c, h) for c in C3])

def ratio(DC, E):
    import kt4fast_guard_v2 as FG
    import w_convert_v3 as WC
    E = WC.KO.tup(E)
    dev, c = WC.killval(DC, E, WC.envX4W)
    if c <= 0:
        return (9.9, 0)
    q = dev / c
    return (q, FG.choose(E, lambda t: WC.envX4W(DC, t), DC['h']) if q < 0.998 else 384)

def box(DC):
    return ([a - b for a, b in zip(DC['pc'], DC['h'])], [a + b for a, b in zip(DC['pc'], DC['h'])])

def grid(DC, m):

    def go(lo, hi, m):
        t = next((t for t in range(3) if m[t] > 1), None)
        if t is None:
            return ('leaf', lo, hi)
        x = lo[t] + (hi[t] - lo[t]) // m[t]
        return ('cut', t, x, go(lo, [x if s == t else v for s, v in enumerate(hi)], [1 if s == t else v for s, v in enumerate(m)]), go([x if s == t else v for s, v in enumerate(lo)], hi, [v - 1 if s == t else v for s, v in enumerate(m)]))
    return go(*box(DC), list(m))

def leaves(T):
    return [T] if T[0] == 'leaf' else leaves(T[3]) + leaves(T[4])

def halves(lo, hi, t):
    x = (lo[t] + hi[t]) // 2
    return (x, (lo, [x if s == t else v for s, v in enumerate(hi)]), ([x if s == t else v for s, v in enumerate(lo)], hi))

def auto(DC, E, depth=6, lim=0.99, q0=None):

    def go(lo, hi, d, q):
        if q is None:
            q = ratio(part(DC, lo, hi), E)
        if q[0] < lim and q[1]:
            return (('leaf', lo, hi), 1, q[0])
        if d == 0:
            return None
        c = []
        for t in range(3):
            x, a, b = halves(lo, hi, t)
            qa, qb = (ratio(part(DC, *a), E), ratio(part(DC, *b), E))
            c.append((max(qa[0], qb[0]), t, x, a, b, qa, qb))
        _, t, x, a, b, qa, qb = min(c, key=lambda z: z[:2])
        A = go(*a, d - 1, qa)
        B = A and go(*b, d - 1, qb)
        return (('cut', t, x, A[0], B[0]), A[1] + B[1], max(A[2], B[2])) if B else None
    return go(*box(DC), depth, q0)

def best(DC, kills, depth=6, top=3):
    q = sorted((ratio(DC, E) + (n,) for n, E in kills.items()), key=lambda z: z[0])
    r = None
    for a, g, n in q[:top]:
        if a >= 9:
            break
        T = auto(DC, kills[n], depth if r is None else min(depth, 3), q0=(a, g))
        if T and (r is None or T[1] < r[2]):
            r = (n, T[0], T[1], T[2])
        if r and r[2] <= 2:
            break
    return r

def pk(xs, signed=True):
    r = 0
    for i, x in enumerate(xs):
        y = x + OW if signed else x
        assert 0 <= y < 1 << 192
        r |= y << 192 * i
    return r

def rec_text(DC):
    Z, r = polys(DC)
    return '⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (pk(DC['pc']), pk(DC['h'], False), ',\n  '.join(('nat_lit 0x%x' % (pk(z) | q << 3840) for z, q in zip(Z, r))))

def text(DC, T, name, label=0):
    L = []

    def go(T):
        if T[0] == 'leaf':
            L.append('noncomputable def %s%d : KT4L.Rec := %s\n' % (name, len(L), rec_text(part(DC, T[1], T[2]))))
            return '(.leaf %d %s%d)' % (label, name, len(L) - 1)
        a, b = (go(T[3]), go(T[4]))
        return '(.cut %d (nat_lit %d) %s %s)' % (T[1], T[2] + OW, a, b)
    t = go(T)
    return ''.join(L) + 'noncomputable def %s : KT4S.PT := %s\n' % (name, t)
