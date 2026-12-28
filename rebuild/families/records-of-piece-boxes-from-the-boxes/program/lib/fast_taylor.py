"""fast_taylor.py: parts() and the value of one tree of gk_tm2_v1.py by taylor.c, the same whole numbers a hundred times faster. The library is named by TAYLOR; without it, for another number of parameters and for numbers that are too long, Python does the work."""
import ctypes
import os

LIB = ctypes.CDLL(os.environ['TAYLOR']) if os.path.exists(os.environ.get('TAYLOR') or '') else None
OPS = {'cst': 0, 'var': 1, 'add': 2, 'sub': 3, 'mul': 4, 'neg': 5, 'conj': 6}
SQ = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
FLAT, LAST = {}, [None, None, None]


def pack(v):
    return b''.join([int(x).to_bytes(16, 'little', signed=True) for x in v])


def ints(v):
    return (ctypes.c_int * len(v))(*v)


def flat(key, trees, N, second=False):
    """the steps of some trees, each shared part once; the variables from N on are zero, or the first ones again (second)"""
    hit = FLAT.get(id(key))
    if hit is not None and hit[0] is key:
        return hit[1]
    op, x, y, cst, memo = [], [], [], [], {}

    def go(e):
        k = id(e)
        if k in memo:
            return memo[k]
        o, a, b = OPS[e[0]], 0, 0
        if o == 0:
            a = len(cst); b = a + 1; cst.extend((e[1], e[2]))
        elif o == 1:
            a = min(e[1] - N if second and e[1] >= N else e[1], N)
        else:
            a = go(e[1])
            if o < 5:
                b = go(e[2])
        op.append(o); x.append(a); y.append(b); memo[k] = len(op) - 1
        return memo[k]
    last = [go(e) for e in trees]
    r = (len(op), ints(op), ints(x), ints(y), pack(cst) or bytes(16), ints(last), last)
    if len(FLAT) > 400:
        FLAT.clear()
    FLAT[id(key)] = (key, r)
    return r


def variables(D, n, SC, radii, W):
    v = []
    for t in range(3):
        v += [D['pc'][t]] + [SC if s == t else 0 for s in range(3)] + [0] * 18
    for j in range(n):
        for c, r, i in ((D['cR'][j], D['rR'][j], j), (D['cI'][j], D['rI'][j], n + j)):
            q = dict(W[i]) if W else None
            v += [c] + list(D['V'][i][:3]) + ([q[p] for p in SQ] if q else [0] * 6) + [r if radii else 0]
    return pack(v + [0] * 22)


def install(TM):
    if LIB is None:
        return
    old, SC = TM.parts, TM.SC

    def half(h, X):
        return pack(h), pack([1 + X.hsum + X.qsum])

    def parts(D, slopes):
        k, n = D['k'], D['n']
        if k != 3 or SC != 1 << 80:
            return old(D, slopes)
        X, m = TM.Ctx(k, D['h']), 2 * n
        try:
            f, s = flat(D['F'], D['F'][:n], 3 + n), flat(slopes, [e for row in slopes[:n] for e in row[:n]], 3 + n, True)
            if LAST[0] is not D['Y'] or LAST[1] is not D['Y1']:
                LAST[:] = D['Y'], D['Y1'], (pack([v for r in D['Y'] for v in r[:m]]), pack([v for t in range(3) for r in D['Y1'][t] for v in r[:m]]))
            a, b = half(D['h'], X); out = ctypes.create_string_buffer(16 * (m + m * m)); c, r = variables(D, n, SC, False, D.get('W')), variables(D, n, SC, True, D.get('W'))
        except OverflowError:
            return old(D, slopes)
        if LIB.parts(a, b, n, f[0], f[1], f[2], f[3], f[4], 4 + n, c, f[5], s[0], s[1], s[2], s[3], s[4], 4 + n, r, s[5], LAST[2][0], LAST[2][1], out):
            return old(D, slopes)
        w = out.raw; z = [int.from_bytes(w[i:i + 16], 'little', signed=True) for i in range(0, len(w), 16)]
        return z[:m], [z[m + i * m:m + i * m + m] for i in range(m)]

    def real_value(e, D, X):
        """the model of the real part of one tree over the box with its radii, or None"""
        n = D['n']
        if X.k != 3 or SC != 1 << 80:
            return None
        try:
            f = flat(e, [e], 3 + n); a, b = half(X.h, X); out = ctypes.create_string_buffer(16 * 11); r = variables(D, n, SC, True, None)
        except OverflowError:
            return None
        if LIB.value(a, b, f[0], f[1], f[2], f[3], f[4], 4 + n, r, f[6][0], out):
            return None
        w = out.raw; z = [int.from_bytes(w[i:i + 16], 'little', signed=True) for i in range(0, 176, 16)]
        return z[0], z[1:4], dict(zip(SQ, z[4:10])), z[10]
    TM.parts, TM.real_value = parts, real_value
