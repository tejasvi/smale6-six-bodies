"""The short form of a record: digits of all coefficients with one width; and the atoms with strict sign."""
import models as B
import checks as RB


def reNegSB(ly, x):
    r0 = abs(B.dig0(ly, x[0]))
    i0 = abs(B.dig0(ly, x[1]))
    rest = B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), r0 + i0)
    return x[2] < ly.HALF and B.dig0(ly, x[0]) <= 0 and (rest + x[3] < r0)


def kaB(ly, outs, a):
    if a[0] == 'reNegS':
        m, g = RB.keval(ly, outs, a[1])
        return g and reNegSB(ly, m)
    if a[0] == 'ltQ':
        x, gx = RB.keval(ly, outs, a[1])
        y, gy = RB.keval(ly, outs, a[2])
        qn, qd, l = (a[3], a[4], a[5])
        return gx and gy and (x[2] < ly.HALF) and B.loOk(ly, y, l) and (qd * B.hiV(ly, x) < qn * l)
    return RB.kaB(ly, outs, a)


def natR_dec(x):
    L = x % 128
    y = x >> 7
    return (y % (1 << L), y >> L)


def natR_enc(v):
    L = v.bit_length()
    assert L < 128
    return (L | v << 7, 7 + L)


def kept_of(ly):
    return B.keptIdx(2 * ly.d + 1, ly.n, ly.d, 1)


def dec_comp(ly, kept, x):
    w = x % 128
    c, rest = natR_dec(x >> 7)
    js = kept[:c]
    acc = 0
    for j in js:
        acc += rest % (1 << w) << ly.s * j
        rest >>= w
    bias = B.slots(ly.s, js, 1 << w - 1) if w >= 1 else 0
    return acc - bias


def dec_tube(ly, r):
    kept = kept_of(ly)

    def pr(p):
        return (dec_comp(ly, kept, p[0]), dec_comp(ly, kept, p[1]))
    return {'kind': r['kind'], 'cen': [pr(p) for p in r['cen']], 'rad': list(r['rad']), 'Y': [[pr(p) for p in row] for row in r['Y']], 'seed': [pr(p) for p in r['seed']], 'atoms': list(r['atoms']), 'keys': [(dec_comp(ly, kept, k[0]), dec_comp(ly, kept, k[1]), k[2], k[3]) for k in r['keys']]}
