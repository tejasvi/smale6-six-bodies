





from fractions import Fraction as Fr

D = 1152921504606846976


def log2(n):
    return n.bit_length() - 1 if n > 0 else 0


def nstep(n, x):
    return (x + n // x) // 2 + 1


def root(n):
    return nstep(n, nstep(n, nstep(n, 2 ** (log2(n) // 2 + 1))))


def nsq(a, b):
    return abs(a) * abs(a) + abs(b) * abs(b)


def up(a, b):
    n = nsq(a, b)
    rt = root(n)
    return rt if n <= rt * rt else abs(a) + abs(b)


def low(a, b):
    return nsq(a, b) // up(a, b)


def linL(g):
    return sum(up(g['a'][q], g['b'][q]) for q in (1, 2, 3))


def linQ(g):
    return sum(up(g['a'][q], g['b'][q]) for q in (4, 5, 6, 7, 8, 9))


def U(g):
    return up(g['a'][0], g['b'][0]) + linL(g) + linQ(g)


def lowA(g):
    return Fr(low(g['a'][0], g['b'][0]) - linL(g) - linQ(g) - g['r'], D)


def upA(g):
    return Fr(U(g) + g['r'], D)


def reL(d, g):
    return Fr(d[0] * g['a'][0] - d[1] * g['b'][0] - (abs(d[0]) + abs(d[1])) * (linL(g) + linQ(g) + g['r']), D)


def pos(x):
    return x if x > 0 else 0


def bnum(E, i, j, k):
    return E['h1'] ** pos(i) * E['h2'] ** pos(j) * E['h3'] ** pos(k) * 2 ** (30 * (pos(-i) + pos(-j) + pos(-k)))


def bden(E, i, j, k):
    return E['l1'] ** pos(-i) * E['l2'] ** pos(-j) * E['l3'] ** pos(-k) * 2 ** (30 * (pos(i) + pos(j) + pos(k)))


def bdQ(E, i, j, k):
    bd = bden(E, i, j, k)
    q = (bnum(E, i, j, k) * 2 ** 60 // bd) if bd > 0 else 0
    return Fr(q + 1, 2 ** 60)


def loR(E, i, j, k):
    return Fr(1) / bdQ(E, -i, -j, -k) if bden(E, -i, -j, -k) > 0 else Fr(0)


def mul(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] * b[3])


def mpow(a, n):
    r = (0, 0, 0, Fr(1))
    for _ in range(n):
        r = mul(r, a)
    return r


def mo(F, q):
    return (F['i'], F['j'], F['k'], q)


def nnQ(E, x, y, z, p):
    return all(a[3] >= 0 and bden(E, a[0] - x, a[1] - y, a[2] - z) > 0 for a in p)


def topQ(E, x, y, z, p):
    return sum((a[3] * bdQ(E, a[0] - x, a[1] - y, a[2] - z) for a in p), Fr(0))


def ex(ti, tj, tk, n, xe, R):
    return (ti + n * xe[0] - R[0], tj + n * xe[1] - R[1], tk + n * xe[2] - R[2])


def tb(E, l, ti, tj, tk, n, xe, R):
    m = ex(ti, tj, tk, n, xe, R)
    return l * xe[3] ** n * (loR(E, *m) if l >= 0 else bdQ(E, *m))


def tbOK(E, l, ti, tj, tk, n, xe, R):
    m = ex(ti, tj, tk, n, xe, R)
    return l >= 0 or bden(E, *m) > 0


def tm(E, l, ti, tj, tk, n, s):
    return min(tb(E, l, ti, tj, tk, n, s['lo'], s['R']), tb(E, l, ti, tj, tk, n, s['hi'], s['R']))


def tmOK(E, l, ti, tj, tk, n, s):
    return tbOK(E, l, ti, tj, tk, n, s['lo'], s['R']) and tbOK(E, l, ti, tj, tk, n, s['hi'], s['R'])


def segB(I, s, colt):
    E = I['E']
    Ts = [I['T0F'], I['T1F'], I['T2F'], I['T3F']]
    if not colt and not (Ts[0]['k'] == Ts[1]['k'] == Ts[2]['k'] == Ts[3]['k']):
        return False
    tot = Fr(0)
    for n, T in enumerate(Ts):
        l = reL(s['d'], T['g'])
        tk = T['k'] if colt else 0
        if not tmOK(E, l, T['i'], T['j'], tk, n, s):
            return False
        tot += tm(E, l, T['i'], T['j'], tk, n, s)
    return tot > 0


def segOK(I, s, colt):
    if not (s['lo'][3] > 0 and s['hi'][3] > 0):
        return False
    return segB(I, s, colt) if s['isB'] else None


def moEq(a, b):
    return a[0] == b[0] and a[1] == b[1] and a[2] == b[2] and a[3] == b[3]


def chainOK(I, a, segs, colt):
    for idx, s in enumerate(segs):
        if not moEq(s['lo'], a):
            return False
        ok = segOK(I, s, colt)
        if ok is not True:
            return ok
        if moEq(s['hi'], I['x4']):
            return True
        a = s['hi']
    return False


def parts(I):
    E, bF, V3F, V4F, x1, x4 = I['E'], I['bF'], I['V3F'], I['V4F'], I['x1'], I['x4']
    pA = [mul(mo(V3F, upA(V3F['g'])), mpow(x1, 3)), mul(mo(V4F, upA(V4F['g'])), mpow(x1, 4))]
    pC = [mpow(mo(bF, upA(bF['g'])), 3), mul(mo(V3F, upA(V3F['g'])), mpow(x4, 3))]
    mC = mul(mo(V4F, lowA(V4F['g'])), mpow(x4, 4))
    return pA, pC, mC


def chk3(I, segs, colt):
    E, bF = I['E'], I['bF']
    pA, pC, mC = parts(I)
    r = dict(x1pos=I['x1'][3] > 0, x4pos=I['x4'][3] > 0, bl0=lowA(bF['g']) >= 0,
             nA=nnQ(E, 3 * bF['i'], 3 * bF['j'], 3 * bF['k'], pA),
             tA=topQ(E, 3 * bF['i'], 3 * bF['j'], 3 * bF['k'], pA) < lowA(bF['g']) ** 3,
             v4=lowA(I['V4F']['g']) > 0, nC=nnQ(E, mC[0], mC[1], mC[2], pC),
             tC=topQ(E, mC[0], mC[1], mC[2], pC) < mC[3], chain=chainOK(I, I['x1'], segs, colt))
    ok = all(v is True for v in r.values())
    return ok, r


def gq_int(n):
    return dict(o=0, a=[n * D] + [0] * 9, b=[0] * 10, r=0)


if __name__ == '__main__':
    E0 = dict(l1=2 ** 30, h1=2 ** 30, l2=2 ** 30, h2=2 ** 30, l3=2 ** 30, h3=2 ** 30)
    one = dict(i=0, j=0, k=0, g=gq_int(1))
    zero = dict(i=0, j=0, k=0, g=gq_int(0))
    I0 = dict(E=E0, bF=one, V3F=one, V4F=one, T0F=one, T1F=zero, T2F=zero, T3F=zero, x1=(0, 0, 0, Fr(1, 2)), x4=(0, 0, 0, Fr(2)))
    S0 = [dict(lo=(0, 0, 0, Fr(1, 2)), hi=(0, 0, 0, Fr(2)), isB=True, d=(1, 0), R=(0, 0, 0))]
    print('synthetic COLTC:', chk3(I0, S0, False))
    print('synthetic COLT :', chk3(I0, S0, True))
