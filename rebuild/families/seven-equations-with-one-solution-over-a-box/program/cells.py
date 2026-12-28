"""cells.py: the records of a batch of certificates as bytes and back.

A record holds the box (pc, h), names and settings, the centre x0, the approximate inverse y0, the radii rR, rI and the ranges hs of the ten or nine quantities of the
chart.  Stored are the box, the names, a start of 8 bits for every number of the centre, the radii, and for every range its two half widths and the small difference of its
middle to the value at the solution.  The centre is found again by Newton's method in whole numbers (numbers_.py), the inverse from the equations' derivatives there."""
import json, math, struct
import mpmath as mp
import numbers_ as N
from small_inverse_v2 import inverse

ONE = 1 << 64
with mp.workdps(40): STEP = mp.mpf(10) ** -20
FAMS = ['B', 'C', 'D1_12', 'D1_13', 'D2_12', 'D2_13', 'Ewu']
CFGS = [[5, 3, 9, 5], [8, 4, 12, 7]]


# ---- the numbers that are worked out again

def evaluate(P, env):
    V = []
    for t in P['ins']:
        o = t[0]
        if o == 'v': V.append(env[t[1]])
        elif o == 'c': V.append(mp.mpc(t[1], t[2]))
        elif o == 'd': V.append(mp.mpc(t[1], t[2]) / (2 ** t[3]))
        elif o == 'a': V.append(V[t[1]] + V[t[2]])
        elif o == 's': V.append(V[t[1]] - V[t[2]])
        elif o == 'm': V.append(V[t[1]] * V[t[2]])
        elif o == 'n': V.append(-V[t[1]])
        elif o == 'k': V.append(mp.mpc(t[2], t[3]) * V[t[1]])
        elif o == 'p': V.append(V[t[1]] ** t[2])
    return [V[i] for i in P['out']]


def approximate_inverse(P, pc, zc, kind):
    """the inverse of the matrix of derivatives (differences of step 10^-20 with 40 digits), rounded to doubles, inverted in the steps of kind s or h, every number cut to 20 bits"""
    with mp.workdps(40):
        env = [mp.mpf(v) / ONE for v in pc] + [mp.mpc(complex(*v)) for v in zc]
        n = len(zc)
        J = [[None] * n for _ in range(n)]
        for j in range(n):
            e1 = list(env); e1[3 + j] += STEP
            e0 = list(env); e0[3 + j] -= STEP
            f1, f0 = evaluate(P, e1), evaluate(P, e0)
            for i in range(n):
                c = complex((f1[i] - f0[i]) / (2 * STEP)); J[i][j] = (c.real, c.imag)
    return [[[N.rnd20(v[0]), N.rnd20(v[1])] for v in r] for r in inverse(J, kind == 's')]


def quantities(fam, z):
    """the values of the ranges at the solution z (pairs in units 2^-B): 1/u, e, d35, d12, d13, d23, sigma, u and the one or two of the side conditions"""
    m, d, I = N.mul, N.div, (1 << N.B, 0)
    s, u, z1, z2, z3, z4, z5 = z
    if fam == 'C':
        s2 = m(s, s); s3 = m(s2, s); w = [z1, m(s3, z2), z3, m(s3, z4), m(s2, z5)]; side = [s, u, z1, z2]
    elif fam in ('D1_12', 'D2_12'): w = [z1, z2, d(z3, s), z4, d(z5, s)]; side = [s, u, z1, z2]
    elif fam in ('D1_13', 'D2_13'): w = [z1, z2, z3, d(z4, s), d(z5, s)]; side = [s, u, z1, z2]
    elif fam == 'B':
        s2 = m(s, s); q = m(s2, z2); d35 = (z1[0] + q[0], z1[1] + q[1]); w = [z1, d35, z3, z4, d(z5, s2)]; side = [s, u, m((z1[0], -z1[1]), d35)]
    else:
        s2 = m(s, s); q = m(s2, z2); w = [d(I, z1), d((q[0] - I[0], q[1]), z1), z3, z4, d(d(z5, z1), s2)]; side = [s, u, (I[0] - q[0], -q[1])]
    return [d(I, u)] + w + side


def nearest(v):
    return (v + (1 << (N.B - 65))) >> (N.B - 64)


def ulp_step(x, k):
    """the double k steps behind x"""
    v = struct.unpack('<Q', struct.pack('<d', x))[0]
    n = (v if v < 1 << 63 else (1 << 63) - v) + k          # doubles in their order as whole numbers
    return struct.unpack('<d', struct.pack('<Q', n if n >= 0 else (1 << 63) - n))[0]


# ---- bytes

class Out:
    """columns of whole numbers: a stream of lengths and a stream of bytes for each"""
    def __init__(o): o.c = {}
    def put(o, name, v):
        L, D = o.c.setdefault(name, (bytearray(), bytearray())); v = v * 2 if v >= 0 else -v * 2 - 1
        b = v.to_bytes((v.bit_length() + 7) // 8, 'big'); L.append(len(b)); D += b
    def bytes(o):
        h = json.dumps([[n, len(L), len(D)] for n, (L, D) in sorted(o.c.items())], separators=(',', ':')).encode(); r = bytearray(struct.pack('<I', len(h)) + h)
        for n, (L, D) in sorted(o.c.items()): r += L; r += D
        return bytes(r)


class In:
    def __init__(o, b):
        n = struct.unpack('<I', b[:4])[0]; k = 4 + n; o.c = {}
        for name, a, d in json.loads(b[4:k]): o.c[name] = [b[k:k + a], 0, b[k + a:k + a + d], 0]; k += a + d
    def get(o, name):
        c = o.c[name]; n = c[0][c[1]]; c[1] += 1; v = int.from_bytes(c[2][c[3]:c[3] + n], 'big'); c[3] += n
        return v >> 1 if not v & 1 else -(v + 1 >> 1)


def cut(x):
    """8 bits of a double: mantissa, exponent"""
    if x == 0: return 0, 0
    m, e = math.frexp(x); return int(round(m * 256)), e


def pack(recs, side):
    """recs: the records; side: for each [kind, exceptions of the inverse, bits, steps, ..]"""
    o = Out(); last = [0] * 6
    for r, (kind, ex, bits, dl, _) in zip(recs, side):
        assert bits == 8 and r['W'] in (160, 192) and r['form'] == 'F2R'
        f = FAMS.index(r['fam']); head = [int(x) for x in r['leaf'].split('_')] + r['grid'] + [r['root'], int(r['label']), f, r['depth'], CFGS.index(r['cfg']), r['W'] // 32 - 5]
        assert '_'.join(map(str, head[:4])) == r['leaf']
        for k, v in enumerate(head): o.put('n%02d' % k, v)
        for k in range(3): o.put('p%d' % k, r['pc'][k]); o.put('h%d' % k, r['h'][k])
        z = N.newton(N.SYS[r['fam']], r['pc'], [(cut(a)[0] / 256 * 2.0 ** cut(a)[1], cut(b)[0] / 256 * 2.0 ** cut(b)[1]) for a, b in r['zc']])
        for i, v in enumerate(r['zc']):
            for x in v: m, e = cut(x); o.put('m%d' % i, m); o.put('e%d' % i, e)
        o.put('steps', 1 if dl else 0)
        for v in dl or []: o.put('step', v)
        o.put('kind', 'sh'.index(kind)); o.put('ex', len(ex))
        for i, j, m, v in ex: o.put('exi', 14 * i + 2 * j + m); o.put('exv', v)
        for i in range(7): o.put('rR%d' % i, r['rR'][i]); o.put('rI%d' % i, r['rI'][i])
        q = quantities(r['fam'], z); assert len(q) == len(r['hs'])
        for i, (g, c) in enumerate(zip(r['hs'], q)):
            assert g[3] == 64; o.put('g%02d' % i, g[0]); o.put('a%02d' % i, g[1] - nearest(c[0])); o.put('b%02d' % i, g[2] - nearest(c[1])); o.put('u%02d' % i, g[4]); o.put('v%02d' % i, g[5])
    o.put('count', len(recs)); return o.bytes()


def unpack(b):
    o = In(b); out = []
    for _ in range(o.get('count')):
        head = [o.get('n%02d' % k) for k in range(12)]; fam = FAMS[head[8]]; P = N.SYS[fam]; pc, h = [], []
        for k in range(3): pc.append(o.get('p%d' % k)); h.append(o.get('h%d' % k))
        st = []
        for i in range(7):
            v = []
            for _ in (0, 1): m = o.get('m%d' % i); e = o.get('e%d' % i); v.append(m / 256 * 2.0 ** e)
            st.append(v)
        z = N.newton(P, pc, st); zc = [[N.flt(a), N.flt(c)] for a, c in z]
        if o.get('steps'): zc = [[ulp_step(x, o.get('step')) for x in v] for v in zc]
        y0 = approximate_inverse(P, pc, zc, 'sh'[o.get('kind')])
        for _ in range(o.get('ex')): k = o.get('exi'); y0[k // 14][k % 14 // 2][k % 2] = o.get('exv')
        rR, rI = [], []
        for i in range(7): rR.append(o.get('rR%d' % i)); rI.append(o.get('rI%d' % i))
        hs = [[o.get('g%02d' % i), nearest(c[0]) + o.get('a%02d' % i), nearest(c[1]) + o.get('b%02d' % i), 64, o.get('u%02d' % i), o.get('v%02d' % i)] for i, c in enumerate(quantities(fam, z))]
        out.append(dict(leaf='_'.join(map(str, head[:4])), grid=head[4:6], root=head[6], label=head[7], fam=fam, depth=head[9], cfg=CFGS[head[10]], W=(head[11] + 5) * 32, prog_sha16=P['sha'],
                        pc=pc, h=h, x0=[[int(round(a * ONE)), int(round(c * ONE))] for a, c in zc], y0=y0, rR=rR, rI=rI, hs=hs))
    return out
