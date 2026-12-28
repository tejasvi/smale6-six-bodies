"""Rounded numbers of one disc and its last inequality (run inside the name space of piece.py)."""
def up(x, d=5):
    x = Q(x)
    return Q(0) if x == 0 else Q(-(-x * 10 ** s_ // 1), 10 ** s_) if (s_ := max(0, d - 1 - math.floor(math.log10(float(x))))) or True else x

def dn(x, d=5):
    x = Q(x)
    s_ = max(0, d - 1 - math.floor(math.log10(float(x))))
    return Q(x * 10 ** s_ // 1, 10 ** s_)
OUT = 'tA tB tK tL Ax Bu Kx Ku mu5 Om M1 M2 M3 a2 be x3 ie ip A2 A3 M2P1 M3P2 Y1 Ya Yb Yc sV sv2 sv3 c2 Gx Gu W1 W2 W3 w5 HJx HJu Hk g'.split()

def isq_dn(v):
    return math.isqrt(v)

def disc(d):
    o = {n: (a, b, R) for n, i, a, b, R in d['outs']}
    assert [x[0] for x in d['outs']] == OUT
    U = lambda n: up(Q(math.isqrt(o[n][0] ** 2 + o[n][1] ** 2) + 1 + o[n][2], ONE))
    Lo = lambda n: dn(Q(isq_dn(o[n][0] ** 2 + o[n][1] ** 2) - o[n][2], ONE))
    Re = lambda n: Q(o[n][0] - o[n][2], ONE)
    tH = up(Q(J['box'][4] + J['box'][5], ONE), 4)
    x0, x1 = (Q(d['x0']), Q(d['x1']))
    r = dict(kx=U('Kx'), ku=U('Ku'), gx=U('Gx'), gu=U('Gu'), hx=U('HJx'), hu=U('HJu'), hk=U('Hk'), G=U('g'))
    mu5, M1 = (U('mu5'), U('M1'))
    if d['kind'] == 'H':
        S = [up(Q(sum((abs(v) for _, v in s)), ONE)) for s in d['s']]
        r.update(S1=S[0], Sk=S[1], S2=S[2], A0=Q(0), B1=Q(0), K0=Q(0), al=dn(Re('tA') / (S[0] * r['G'] * mu5 ** 4)), be=dn(Re('tB') / (S[2] * r['G'] * M1 ** 4)), ak=dn(Re('tK') / (S[1] * r['G'] * mu5 ** 4)), bk=dn(Re('tL') / (S[2] * r['G'] * M1 ** 4)))
        assert all((r[a] * s * r['G'] * w ** 4 <= Re(n) for a, s, w, n in (('al', S[0], mu5, 'tA'), ('be', S[2], M1, 'tB'), ('ak', S[1], mu5, 'tK'), ('bk', S[2], M1, 'tL'))))
    else:
        z = tH / x0 ** 2
        A0, B1, K0, ku = (Lo('Ax'), U('Bu'), Lo('Kx'), r['ku'])
        r.update(S1=Q(1), Sk=Q(1), S2=Q(1), A0=A0, B1=B1, K0=K0, al=dn((A0 - B1 * z) / 2), be=dn((A0 - B1 * z) / 2 / z), ak=dn((K0 - ku * z) / 2), bk=dn((K0 - ku * z) / 2 / z))
        assert r['al'] + (r['be'] + B1) * z <= A0 and r['ak'] + (r['bk'] + ku) * z <= K0
    N = dict(tH=tH, xH=up(x1), th=up(Q(repr(float(tH) ** (1 / 3) * 1.0005)), 4), tau=up(Q(repr(math.sqrt(float(up(x1))) * 1.0005)), 4), m=dn(min(r['al'] / (84 * r['kx']), r['be'] / (84 * r['ku']))), L5=Lo('mu5'), Om=Lo('Om'), g=up(max(r['gx'] / (3 * r['ak']), r['gu'] / (3 * r['bk']))), HJ=up(max(r['hx'] / (3 * r['ak']), r['hu'] / (3 * r['bk']))), Hu=up(r['hk'] / r['bk']))
    for a, b in (('M1', 'M1'), ('M2', 'M2'), ('M3', 'M3'), ('mu5', 'mu5'), ('a2', 'a2'), ('be', 'be'), ('x3', 'x3'), ('ie', 'ie'), ('ip', 'ip'), ('A2', 'A2'), ('A3', 'A3'), ('N21', 'M2P1'), ('N32', 'M3P2'), ('Y1', 'Y1'), ('Ya', 'Ya'), ('Yb', 'Yb'), ('Yc', 'Yc'), ('sV', 'sV'), ('sv2', 'sv2'), ('sv3', 'sv3'), ('c2', 'c2'), ('W1', 'W1'), ('W2', 'W2'), ('W3', 'W3'), ('w5', 'w5')):
        N[a] = U(b)
    v = type('V', (), N)
    W, q = (1 + v.th ** 2, 1 - v.th ** 4)
    Md, Mx, Mj = (v.M1 + v.M2 * v.a2 ** 3 + v.M3 * v.be ** 3, v.M1 + v.M2 * v.a2 + v.M3 * v.be, v.M2 * v.a2 * v.A2 + v.M3 * v.be * v.A3)
    Ky = v.mu5 * v.Y1 + v.tau * (v.M1 * v.Ya + v.M2 * v.Yb + v.M3 * v.Yc)
    KB = 12 * Ky * v.g + 24 * (v.mu5 * (v.sV + v.xH * (v.c2 / 2)) + v.tau ** 3 * (v.M1 * (v.c2 / 2) + v.M2 * (v.sv2 + v.c2 / 2) + v.M3 * (v.sv3 + v.c2 / 2))) + 4 * v.tau ** 3 * (v.M1 * v.W1 + v.M2 * v.W2 + v.M3 * v.W3)
    X1 = v.tH * (2 * v.th ** 4 + 3 * v.th ** 2 + 1) + (v.th ** 4 + 3 * v.th ** 2 + 2)
    L3 = q ** 2 * (q ** 2 * (28 * v.m) - v.tH * KB) - v.tH * (4 * W ** 2 * (v.tau ** 3 * Md * X1))
    K2 = 12 * v.mu5 * W ** 5 * (Md * (v.th ** 5 + 1))
    Kb = (v.th ** 4 + 1) * (W ** 3 * v.mu5 * v.Y1 + v.tH * Ky) * v.x3 * v.w5 / (q * v.Om ** 2)
    Ke = v.mu5 + (v.N21 * v.A2 + v.N32 * v.A3)
    K10 = 12 * W ** 4 * (v.Hu * v.xH * (W * Mx * Ke + v.th ** 2 * Mj) + v.HJ)
    K00 = 12 * W ** 4 * (Ky * Mx * v.Hu)
    R = 10 ** 4 * v.L5 / W
    lhs = v.tau ** 3 * K2 / R + Kb * K10 / R ** 2 + Kb * K00 / R ** 3
    assert v.tH <= v.th ** 3 and v.xH <= v.tau ** 2 and (v.tH * KB <= q ** 2 * 28 * v.m) and (lhs < L3), 'final inequality'
    print('   disc %s: main %.3f, L3 %.3f, rest %.1e' % (d['kind'], 28 * v.m, L3, lhs))
    r['N'] = N
    return r
