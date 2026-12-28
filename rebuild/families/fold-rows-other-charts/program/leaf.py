"""FPK.E.R<row>.M<j>: certificates of single roots from other families (A2FL2.T0B, A2FL2.T0X, WT1LB.TL, WT1LB.T0L): polynomials of degree 4 and a tree of small boxes, on each of which the kernel sees that the root is not needed.
Three charts: 0 regular, 1 small outer mass (also with the factor of the outer mass divided out: killS), 2 large outer mass."""
import re

import forms as K
from certs import digits, ints, monos

ONE = K.ONE
W80, OFF = 80, 1 << 79
FLD = re.compile(r'^(?:noncomputable )?def c(\d+)_(X|rR|rI|pc|h) : List \w+ := \[(.*)\]$', re.M)
UNP = re.compile(r'A2FL2\.PK\.unpackCT K(\d+) (\d+) (\d+) (\d+)')


def certs(s):
    """number in the module -> dict pc, h, rR, rI and X (digits, real and imaginary part, for each unknown) with its degree"""
    R = {}
    for a, k, v in FLD.findall(s):
        c = R.setdefault(int(a), {})
        if k != 'X':
            c[k] = ints(v)
            continue
        q = UNP.findall(v)
        assert len(q) == 6 and v.count('unpackCT') == 6, 'form of the polynomials'
        c['deg'] = int(q[0][0])
        c['X'] = [[digits(int(n), int(b), len(monos(int(d)))) for n in (u, w)] for d, b, u, w in q]
    return R


def polys(c, gR, W):
    """digits of degree at most 4 at scale 2^64 and two distances (digits of higher degree, radius)"""
    top = len(monos(min(c['deg'], gR)))
    lim = 1 << (W - 11)
    P = []
    for j in range(6):
        q, r = [], []
        for k in (0, 1):
            d = c['X'][j][k]
            assert all(-lim <= a < lim for a in d), 'digit outside of the word'
            d = d[:top] + [0] * (35 - top)
            q.append(d[:35])
            r.append(sum(map(abs, d[35:])) + c['rI' if k else 'rR'][j])
        P.append((q[0], q[1], r[0], r[1]))
    return P


def nums(ch, pc, hh, P, B):
    F = K.mons(B)
    u = [K.cplf(p, F) for p in P]
    p0, p1 = K.parLF(1, pc[0], hh[0], B[0], B[1]), K.parLF(2, pc[1], hh[1], B[2], B[3])
    mul, sub, inv = K.mul, K.sub, K.inv
    A, iv = inv(u[0]), inv(u[1])
    if ch == 0:
        return p0, sub(ONE, mul(p0, p1)), A, iv, mul(u[2], iv), mul(u[3], iv), mul(u[5], iv), mul(u[4], iv)
    if ch == 1:
        r, y = mul(p0, mul(p0, p0)), mul(p0, u[1])
        return r, sub(ONE, mul(r, p1)), A, inv(y), mul(u[2], iv), mul(u[3], iv), mul(u[5], iv), mul(u[4], iv)
    e = mul(p0, iv)
    return p0, sub(ONE, mul(p0, p1)), A, e, K.add(ONE, mul(u[2], e)), mul(u[3], e), mul(u[5], iv), mul(u[4], e)


def scaled(pc, hh, P, B):
    """imaginary part of the outer mass, its small factor divided out, is not zero"""
    F = K.mons(B)
    u = [K.cplf(p, F) for p in P]
    p0, p1 = K.parLF(1, pc[0], hh[0], B[0], B[1]), K.parLF(2, pc[1], hh[1], B[2], B[3])
    mul, inv, add, sub = K.mul, K.inv, K.add, K.sub
    inv(u[1])
    a = mul(u[0], u[0])
    A2, r = inv(a), mul(p0, mul(p0, p0))
    R3, D = sub(ONE, mul(r, p1)), sub(ONE, mul(r, mul(mul(u[1], u[1]), u[1])))
    q3, q4, q5 = (mul(mul(u[i], u[i]), u[i]) for i in (3, 4, 5))
    t = add(q5, mul(sub(A2, ONE), q3))
    m = mul(add(sub(add(t, mul(R3, q5)), mul(add(A2, add(r, R3)), q4)), mul(r, mul(a, t))), inv(D))
    return K.low(u[2]) > 0 and K.sim(m) < abs(m[0][1])


def tree(ch, c, P):
    """ch = 0, 1, 2 or 'S' -> text of the tree"""
    pc, hh = c['pc'], c['h']

    def rec(B, dep):
        try:
            if ch == 'S':
                ok = scaled(pc, hh, P, B)
            else:
                r, R3, A, e, S, d1, d2, d3 = nums(ch, pc, hh, P, B)
                ok = K.lpt(r, R3, K.qf(r, R3, A, e, S, d1, d2, d3))
        except (K.Fail, ZeroDivisionError):
            ok = False
        if ok:
            return '(.leaf 0 0 0)'
        assert dep < 22, 'a small box stays open'
        F = K.mons(B)
        u = [K.cplf(p, F) for p in P]
        v = [sum(K.nU(f[1 + a]) / (K.nU(f[0]) + 1.) for f in u) for a in range(3)]
        a = max(range(3), key=lambda i: v[i])
        x, y = K.halves(B, a)
        return '(.n%d %s %s)' % (a + 1, rec(x, dep + 1), rec(y, dep + 1))
    return rec(K.FULL, 0)


def pack(L):
    assert len(L) == 35 and all(-OFF <= x < OFF for x in L), 'digit too large'
    return sum((x + OFF) << (W80 * i) for i, x in enumerate(L))


def module(name, row, place, version, sd, items):
    """items: (chart, prefix of the kits, three kit numbers, module of the certificate, number there, certificate); sd: with the import of the scaled test"""
    B, ax = [], []
    for i, (ch, px, kr, km, kc, md, k, c) in enumerate(items):
        assert c['deg'] == int(kc), 'degree of the polynomials'
        P = polys(c, int(kr), 192 if px.endswith('W192') else 160)
        q = ' '.join('%s.c%d_%s' % (md, k, x) for x in ('pc', 'h', 'rR', 'rI', 'X'))
        B += ['noncomputable def p%d : List CP := [%s]' % (i, ', '.join('cp 0x%x 0x%x %d %d' % (pack(p[0]), pack(p[1]), p[2], p[3]) for p in P)),
              'theorem k%d : FPK.K1.%s %s.K%s %s.K%s %s.K%s %s p%d %s = true := by decide +kernel' % (i, 'killS' if ch == 'S' else 'killK %d' % ch, px, kr, px, km, px, kc, q, i, tree(ch, c, P)), '']
        ax.append('#print axioms %s.k%d' % (name, i))
    return '\n'.join(['import FPK.K1D'] + (['import FPK.K1SD'] if sd else []) + ['import FPK.PackV1'] + ['import ' + m for m in sorted({x[5] for x in items})]
                     + ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
                        '/-! kills of the leaf certificates of fold row %s (%s; c143rc3L2 fkill/%s.py, test of hdPair1; input 3, hD) -/' % (row, place, version), '', 'namespace %s' % name, '', 'open HDP1.KL2 FPK', '']
                     + B + ['end %s' % name, ''] + ax) + '\n'
