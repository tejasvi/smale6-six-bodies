"""tube_core.py: the numbers of a tube (centre polynomials, matrix, reciprocal) from its box and its zero at the centre, the same bits on every processor (tube_numbers.c), and how the numbers of a text are packed and unpacked."""
import ctypes, json, os, re, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import ptmc1_base_v1 as B
import ptmc1_rb_v2 as RB2
import ptmc1_rb_v1 as RB
import ptmc1_fast_v1 as FAST
FAST.install(B, RB)
SC, ONE = 60, 1 << 60
LIB = ctypes.CDLL(os.environ.get('TUBE_NUMBERS', os.path.join(HERE, 'tube_numbers.so'))); LIB.tube.restype = LIB.follow.restype = ctypes.c_double
# cos and sin of 2 pi k / N as the nearest doubles, by whole-number arithmetic (no library function): halvings of the angle by exact fractions
def circle(N, _c={}):
    if N not in _c:
        from fractions import Fraction as F
        P = 200; one = 1 << P
        # pi by Machin's formula, sine and cosine by their series, all in whole numbers
        def atn(q):
            t = s = one // q; k = 1; q2 = q * q
            while t: t //= -q2; k += 2; s += t // k if t >= 0 else -((-t) // k)
            return s
        pi = 4 * (4 * atn(5) - atn(239)); C, S = [], []
        for k in range(N):
            x = 2 * pi * k // N; c = t = one; j = 0
            while t: j += 2; t = -(t * x // one * x // one) // (j * (j - 1)) if t > 0 else ((-t) * x // one * x // one) // (j * (j - 1)); c += t
            s = t = x; j = 1
            while t: j += 2; t = -(t * x // one * x // one) // (j * (j - 1)) if t > 0 else ((-t) * x // one * x // one) // (j * (j - 1)); s += t
            f = lambda v: 0.0 if abs(v) < one >> 150 else float(F(v, one))
            C.append(f(c)); S.append(f(s))
        _c[N] = (np.array(C), np.array(S))
    return _c[N]

OP = {'fv': 0, 'pv': 1, 'cst': 2, 'add': 3, 'sub': 4, 'neg': 5, 'mul': 6, 'smul': 7}
def flat(P):
    n = len(P); o, a, b = (np.zeros(n, np.int32) for _ in range(3)); r, i = np.zeros(n), np.zeros(n); at = lambda k, x: k - x if x >= 1 else k - 1
    for k, nd in enumerate(P):
        t = nd[0]; o[k] = OP[t]
        if t in ('fv', 'pv'): a[k] = nd[1]
        elif t == 'cst': r[k], i[k] = nd[1] / ONE, nd[2] / ONE
        elif t == 'smul': r[k] = float(nd[1]); b[k] = at(k, nd[2])
        else:
            a[k] = at(k, nd[1])
            if t != 'neg': b[k] = at(k, nd[2])
    return n, o, a, b, r, i
LAYS = {}
def layout(d, s=184):
    if (d, s) not in LAYS: ly = B.Lay(3, d, SC, s); D = 2 * d + 1; k = RB2.kept_of(ly); LAYS[d, s] = (ly, k, [(j % D, j // D % D, j // (D * D)) for j in k])
    return LAYS[d, s]
KINDS = {}
def kind(name):
    if name not in KINDS:
        J = json.load(open(os.path.join(HERE, 'kinds', name + '.json'))); tu = lambda P: [tuple(x) for x in P]
        ly = layout(8)[0]; K = RB.make_kind(ly, int(J['m']), tu(J['FP']), list(J['FO']), tu(J['KP']), list(J['KO']), tu(J['YP']), list(J['YO']), list(J.get('nzI') or [0, 1, 2, 3]))
        sp = [s['inv_prod'] for s in J.get('rcp_seeds') or []]
        KINDS[name] = dict(m=int(J['m']), K=K, F=flat(K['FP']), FO=np.array(K['FO'], np.int32), J=flat(K['JP']), JO=np.array([x for r in K['JO'] for x in r], np.int32), ns=len(sp), spec=np.array([y for s in sp for y in [len(s)] + list(s)] + [0], np.int32))
    return KINDS[name]
pt = lambda a: a.ctypes.data_as(ctypes.c_void_p)
def numbers(kd, d, dY, N, steps, box, z0):
    """float coefficients: cen (m, places), Y (m, m, places of degree dY), seed; last Newton step"""
    m = kd['m']; D, E = d + 1, dY + 1; cs, sn = circle(N); cen = np.zeros((m, D, D, D, 2)); Y = np.zeros((m * m, E, E, E, 2)); sd = np.zeros((max(1, kd['ns']), D, D, D, 2)); a = []
    for n, o, x, y, r, i in (kd['F'], kd['J']): a.append((n, pt(o), pt(x), pt(y), pt(r), pt(i)))
    e = LIB.tube(m, N, d, dY, steps, pt(cs), pt(sn), pt(box), pt(z0), *a[0], pt(kd['FO']), *a[1], pt(kd['JO']), kd['ns'], pt(kd['spec']), pt(cen), pt(Y), pt(sd))
    p, q = PL(d), PL(dY); return cen[:, p[0], p[1], p[2], :], Y[:, q[0], q[1], q[2], :], sd[:kd['ns'], p[0], p[1], p[2], :], e
def PL(d, _c={}):
    if d not in _c: _c[d] = tuple(np.array(x) for x in zip(*layout(d)[2]))
    return _c[d]
def rounded(c, keep):
    """nearest whole numbers of the 2^-60 scale (real, imaginary part, still as doubles, exact) and how many low bits the program cleared: it kept `keep` leading bits of the largest one"""
    x = np.rint(c * float(ONE)); big = float(np.max(np.abs(x))) if x.size else 0.0
    if not big < 2.0 ** 110: return None
    return x[:, 0], x[:, 1], max(0, max(1, int(big)).bit_length() - keep)
def cut(x, p):
    """x without its lowest p bits, in units of 2^p (exact)"""
    return np.floor(x / 2.0 ** p).astype(np.int64)
def unpack(x):
    """stored number of one component -> list of coefficients"""
    w = x % 128; c, r = RB2.natR_dec(x >> 7)
    if not c: return []
    h = 1 << (w - 1)
    if w > 62: m = (1 << w) - 1; return [((r >> (w * k)) & m) - h for k in range(c)]
    b = np.unpackbits(np.frombuffer(r.to_bytes((c * w + 7) // 8 + 1, 'little'), np.uint8), bitorder='little')[:c * w].reshape(c, w); return ((b.astype(np.int64) << np.arange(w, dtype=np.int64)).sum(1) - h).tolist()
def pack(v):
    c = len(v)
    while c and not v[c - 1]: c -= 1
    v = [int(t) for t in v[:c]]; mx = max([abs(t) for t in v] + [0]); w = mx.bit_length() + 1 if mx else 1; h = 1 << (w - 1); nb, nn = RB2.natR_enc(c); x = w | nb << 7; sh = 7 + nn
    if not c: return x
    if w > 62:
        acc = 0
        for t in reversed(v): acc = acc << w | (t + h)
    else: u = np.array(v, np.int64) + h; acc = int.from_bytes(np.packbits(((u[:, None] >> np.arange(w, dtype=np.int64)) & 1).astype(np.uint8).ravel(), bitorder='little').tobytes(), 'little')
    return x | acc << sh
def follow(kd, a, b, z, n=12):
    """the zero z at the parameters a, followed to b"""
    z, a, b = np.array(z, float), np.array(a, float), np.array(b, float); q = [[n_, pt(o), pt(x), pt(y), pt(r), pt(i)] for n_, o, x, y, r, i in (kd['F'], kd['J'])]
    e = LIB.follow(kd['m'], n, pt(a), pt(b), pt(z), *q[0], pt(kd['FO']), *q[1], pt(kd['JO'])); return z, e
