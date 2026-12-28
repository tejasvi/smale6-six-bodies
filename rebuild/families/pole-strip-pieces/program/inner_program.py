"""The straight-line program of the second end equation in the inner variable."""
import sys
sys.dont_write_bytecode = True
NV = 21

class R:
    __slots__ = ('T', 'i')

    def __init__(s, T, i):
        s.T, s.i = (T, i)

    def _b(s, o, op, sw=False):
        o = o if isinstance(o, R) else s.T.cst(o)
        a, b = (o, s) if sw else (s, o)
        return s.T.emit((op, a.i, b.i))

    def __add__(s, o):
        return s._b(o, 'add')
    __radd__ = lambda s, o: s._b(o, 'add', True)

    def __sub__(s, o):
        return s._b(o, 'sub')

    def __rsub__(s, o):
        return s._b(o, 'sub', True)

    def __mul__(s, o):
        return s._b(o, 'mul') if isinstance(o, R) else s.T.kmul(s, o)
    __rmul__ = __mul__

    def __neg__(s):
        return s.T.emit(('neg', s.i))

class T:

    def __init__(s):
        s.ins, s.memo, s.names, s.order, s.outs = ([], {}, {}, [], [])

    def emit(s, t):
        if t not in s.memo:
            s.ins.append(t)
            s.memo[t] = len(s.ins) - 1
        return R(s, s.memo[t])

    def var(s, i):
        return s.emit(('var', i))

    def cst(s, z):
        z = complex(z)
        assert z == complex(int(z.real), int(z.imag))
        return s.emit(('cst', int(z.real), int(z.imag)))

    def kmul(s, a, z):
        z = complex(z)
        assert z == complex(int(z.real), int(z.imag)), z
        return s.emit(('kmul', a.i, int(z.real), int(z.imag)))

    def inv(s, a):
        return s.emit(('inv', a.i))

    def nm(s, n, v):
        assert n not in s.order, n
        if v.i in s.names:
            v = s.emit(('kmul', v.i, 1, 0))
        s.names[v.i] = n
        s.order.append(n)
        return v

    def out(s, n, v):
        s.outs.append((n, v.i))
        return v
SG = {'mix1': (-1, 1, -1, -1, 1), 'mix2': (-1, -1, -1, 1, -1), 'mix3': (1, 1, 1, -1, -1)}

def pre(T_, cls):
    N = T_.nm
    v = [T_.var(i) for i in range(NV)]
    for i, n in enumerate(('sig', 'C', 't', 'a2', 'Ts', 'Tp', 'af', 'bf', 'd1a', 'd1b', 'd2a', 'd2b', 'd3a', 'd3b', 'ua', 'ub', 'X', 'g_', 's1_', 'sk_', 's2_')):
        N(n, v[i])
    a2 = v[3]
    s2 = v[0] * v[0]
    s4 = s2 * s2
    s8 = s4 * s4
    rho = N('rho', s8 * s4)
    it = v[2] * 1j
    pl, mi = (it + 1, 1 - it)
    sa2, sa3, eps, eps3, sg = SG[cls]
    r = (rho * pl, rho * mi, a2 * pl, a2 * mi, rho + a2, (rho + a2) * mi, pl * 1, mi * 1)
    N('cc', (r[6] if cls == 'mix3' else r[7]) * 1)
    N('Ps', {'mix1': r[0], 'mix2': r[1], 'mix3': r[5]}[cls] + {'mix1': r[3], 'mix2': r[2], 'mix3': T_.cst(0)}[cls])
    N('qn', {'mix1': rho, 'mix2': a2, 'mix3': r[4]}[cls] * (2j if cls != 'mix3' else -2j))
    N('T', v[2] * sg)
    N('W1', T_.emit(('sub', len(T_.ins) - 1, T_.cst(1j).i)))
    for n, k in (('sa2', sa2), ('sa3', sa3)):
        T_.ins.append(('cst', k, 0))
        T_.names[len(T_.ins) - 1] = n
        T_.order.append(n)
    for n, k in (('Ieps', eps), ('Ieps3', eps3)):
        T_.ins.append(('cst', 0, k))
        T_.names[len(T_.ins) - 1] = n
        T_.order.append(n)
    T_.memo = {k: i for k, i in T_.memo.items() if i in T_.names}
    return len(T_.ins)

def suf(T_):
    q = {n: R(T_, i) for i, n in T_.names.items()}
    N = T_.nm
    O = T_.out
    C, a2, X, rho, cc, Ps = (q[n] for n in ('C', 'a2', 'X', 'rho', 'cc', 'Ps'))
    f = N('F', q['af'] + q['bf'] * X)
    D1 = N('D1', q['d1a'] + q['d1b'] * X)
    D2 = N('D2', q['d2a'] + q['d2b'] * X)
    D3 = N('D3', q['d3a'] + q['d3b'] * X)
    U = N('U', q['ua'] + q['ub'] * X)
    cC = N('cC', cc * C)
    w1 = N('w1', T_.inv(N('m1', a2 * Ps * cC)))
    rp = N('rp', w1 * (a2 * cC))
    rc = N('rc', w1 * (a2 * Ps))
    tF = N('tF', X * f)
    ep = N('ep', 1 + X)
    ph = N('ph', 1 + tF)
    w2 = N('w2', T_.inv(N('m2', ep * ph)))
    iep = N('iep', w2 * ph)
    iph = N('iph', w2 * ep)
    ie = N('ie', iep * iep)
    ip = N('ip', iph * iph)
    a22 = N('a22', a2 * a2)
    be = N('be', -(Ps * rc))
    ra = N('ra', -(w1 * (be * (cC * cC))))
    be2 = N('be2', be * be)
    ib = N('ib', -(cC * rp))
    x2 = N('x2', ra * ra)
    x3 = N('x3', ib * ib)
    ep2 = N('ep2', ep * ep)
    ph2 = N('ph2', ph * ph)
    ep3 = N('ep3', ep2 * ep)
    ph3 = N('ph3', ph2 * ph)
    a23 = N('a23', a22 * a2)
    be3 = N('be3', be2 * be)
    e3 = N('e3', a23 * ep3)
    h3 = N('h3', be3 * ph3)
    s1 = N('s1', D1 * D1)
    s2 = N('s2', D2 * D2)
    s3 = N('s3', D3 * D3)
    P1 = N('P1', s1 * D1)
    P2 = N('P2', s2 * D2)
    P3 = N('P3', s3 * D3)
    e2t = N('e2t', 2 + X)
    f2t = N('f2t', f * (2 + tF))
    A2 = N('A2', e2t * ie)
    A3 = N('A3', f2t * ip)
    A23 = N('A23', A2 - A3)
    n1 = N('n1', e3 - h3)
    h3m = N('h3m', h3 - 1)
    e3m = N('e3m', e3 - 1)
    n2 = N('n2', h3m * a22)
    n3 = N('n3', -(e3m * be2))
    o2 = N('o2', 1 - x2)
    o3 = N('o3', 1 - x3)
    x32 = N('x32', x3 - x2)
    v42 = N('v42', n3 * P2 * o3 + n2 * P1 * o2)
    v53 = N('v53', -(P1 * n1 * o2) - n3 * P3 * x32)
    Vd = N('Vd', x2 * e3 * v42 - v53)
    w3 = N('w3', T_.inv(Vd))
    mu = N('mu', x2 * e3m * w3)
    M1 = N('M1', n1 * mu)
    M2 = N('M2', h3m * e3m * w3)
    M3 = N('M3', n3 * mu)
    gg = N('gg', e2t + f2t + X * e2t * f2t)
    N5t = N('N5t', -(P1 * (x2 * gg - f2t) + x2 * P2 * (e2t * be2 - gg) + P3 * (f2t - e2t * x2 * be2)))
    mu5 = N('mu5', -(e3m * N5t * w3))
    iM1 = N('iM1', T_.inv(M1))
    N('mur', mu5 * iM1)
    T_.n1 = len(T_.ins)
    M23 = N('M23', M2 * M3)
    g2 = N('g2', M2 * a2 * ep3)
    g3 = N('g3', M3 * be * ph3)
    k5 = N('k5', g2 * e2t + g3 * f2t)
    l12 = N('l12', P1 * s1 * (o2 * o2))
    l13 = N('l13', P2 * s2 * (o3 * o3))
    l23 = N('l23', P3 * s3 * (x32 * x32))
    g2e = N('g2e', g2 * ep2)
    g3f = N('g3f', g3 * ph2)
    M1P1 = N('M1P1', M1 * P1)
    M2P1 = N('M2P1', M2 * P1)
    M3P2 = N('M3P2', M3 * P2)
    M3P3 = N('M3P3', M3 * P3)
    e5 = N('e5', a2 * (ep3 * ep2))
    XX = N('XX', X * X)
    l3 = N('l3', M3 * l23 + X * (X * (mu5 * e5)))
    l1 = N('l1', M1 * l12 + l3)
    cb = N('cb', C * be)
    f2 = N('f2', f * f)
    f3 = N('f3', f2 * f)
    f4 = N('f4', f2 * f2)
    f5 = N('f5', f4 * f)
    z2 = N('z2', a2 + cb * f2)
    z3 = N('z3', a2 + cb * f3)
    z4 = N('z4', a2 + cb * f4)
    z5 = N('z5', a2 + cb * f5)
    qq = N('qq', q['qn'] * (rc * C))
    k5u = N('k5u', qq * 2)
    k5x = N('k5x', z2 * 15 + X * z3 * 25 + XX * z4 * 15 + XX * X * z5 * 3)
    Q = N('Q', M3 * (l12 * (M2 * l23 + M1 * l13) + l13 * l3))
    Rr = N('Rr', mu5 * (g2e * (M3 * (l23 - l13 * e5)) + g3f * (l1 + M2 * (l12 * e5))))
    Ku = N('Ku', M2 * k5u * Q)
    Kx = N('Kx', M2 * k5x * Q + Rr * 3)
    K = N('K', X * Kx + U * Ku)
    b1 = N('b1', M23 * n1)
    b2 = N('b2', -(M23 * (P2 - P1)))
    b3 = N('b3', -(M3 * (M1P1 + (M2 + M3) * P3 + X * mu5 * e3 + 2)))
    Ml2 = N('Ml2', M2 * l12)
    Ml3 = N('Ml3', M3 * l13)
    Ml4 = N('Ml4', M3 * l23)
    me = N('me', mu5 * e5)
    c1 = N('c1', Ml3 * b3 - b2 * Ml4)
    c2_ = N('c2_', b2 * l1 + Ml2 * b3)
    m12 = N('m12', mu5 * Ml4 - Ml3 * me)
    m13 = N('m13', -(mu5 * l1) - Ml2 * me)
    c3 = N('c3', me * b2 - mu5 * b3)
    V5 = N('V5k', b1 * Q + X * (g2e * c1 - g3f * c2_))
    v2 = N('v2k', k5 * c1 - b1 * m12 - X * g3f * c3)
    v3 = N('v3k', X * g2e * c3 - k5 * c2_ + b1 * m13)
    return finish(T_, q, locals())

def finish(T_, q, L):
    N = T_.nm
    O = T_.out
    C, a2, X, U, ie, ip, a22, be2, x3, ep, ph, ep2, ph2, ep3, ph3, a23, be3, e3, s1, s2, s3, P1, P2, P3, e2t, f2t, A2, A3, A23, o2, o3, x32, M1, M2, M3, mu5, M23, g2, g3, M1P1, M2P1, M3P2, M3P3, XX, cb, f, f2, z2, z3, qq, k5u, k5x, Ku, Kx, K, V5, v2, v3, be, D1, D2, D3 = [L[n] for n in 'C a2 X U ie ip a22 be2 x3 ep ph ep2 ph2 ep3 ph3 a23 be3 e3 s1 s2 s3 P1 P2 P3 e2t f2t A2 A3 A23 o2 o3 x32 M1 M2 M3 mu5 M23 g2 g3 M1P1 M2P1 M3P2 M3P3 XX cb f f2 z2 z3 qq k5u k5x Ku Kx K V5 v2 v3 be D1 D2 D3'.split()]
    a12 = N('a12', P1 * s1 * (A2 * A2))
    a13 = N('a13', P2 * s2 * (A3 * A3))
    a23_ = N('a23_', P3 * s3 * (A23 * A23))
    m5V = N('m5Vk', mu5 * V5)
    Y1k = N('Y1k', -m5V + X * (K * (M23 * (a13 - a12)) * 3 - M2P1 * v2 - M3P2 * v3))
    Y2k = N('Y2k', -(e3 * m5V) + X * (K * (M1 * (M3 * a12)) * 3 + M1P1 * v2 + M3P3 * (v2 - v3) + K * (M3 * ((M2 + M3) * a23_)) * 3 + mu5 * (e3 * (K * (M3 * (ie * a22)) * 3 + X * v2)) + v2 * 2))
    Hk = N('Hk', Y1k - Y2k)
    iH = N('iH', T_.inv(Hk))
    W1, T0 = (q['W1'], q['T'])
    W2 = N('W2', a23 * q['sa2'] * (T0 - q['Ieps']))
    W3 = N('W3', -(be3 * q['sa3']) * (T0 - q['Ieps3']))
    Om = N('Om', W1 - W2)
    x_2 = N('x_2', M3 * a22)
    x_3 = N('x_3', -(M2 * be2))
    e_2 = N('e_2k', (V5 - XX * v2) * ep2)
    e_3 = N('e_3k', (V5 - XX * v3) * ph2)
    k2 = N('k2', M2 * a2 * ep)
    k3 = N('k3', M3 * be * ph)
    V52 = N('V52k', V5 * V5)
    c3 = lambda v: v * (V52 * 3 - V5 * (XX * v) * 3 + XX * XX * (v * v))
    S1 = N('S1k', k2 * (ep2 * ep2) * (ep2 * c3(v2)) + k3 * (ph2 * ph2) * (ph2 * c3(v3)))
    S2 = N('S2k', k2 * (x_2 * (e_2 * e_2)) + k3 * (x_3 * (e_3 * e_3)))
    S3 = N('S3k', k2 * (x_2 * x_2 * e_2) + k3 * (x_3 * x_3 * e_3))
    S4 = N('S4', k2 * (x_2 * x_2 * x_2) + k3 * (x_3 * x_3 * x_3))

    def cub(n, xi, up):
        xi = N('x' + n, xi)
        up = N('u' + n, up)
        return N('c' + n, (xi + up) * (xi * xi * 5 - xi * up * 2 + up * up * 5))
    p12 = N('p12k', M1 * M2 * D1 * cub('12', -(K * (M3 * (s1 * A2))), -(v2 * (s1 * o2))))
    p13 = N('p13k', M1 * M3 * D2 * cub('13', K * (M2 * (s2 * A3)), -(v3 * (s2 * o3))))
    p23 = N('p23k', M23 * D3 * cub('23', -(K * ((M2 + M3) * (s3 * A23))), -((v2 - v3) * (s3 * x32))))
    V3 = N('V3k', V5 * V52)
    gg2 = N('gg2', g2 * (e2t * e2t) + g3 * (f2t * f2t))
    K2 = N('K2', K * K)
    TTx = N('TTx', mu5 * ((V3 * (M2 * k5x * 2 + gg2 * 3) - S1 * 3) * -5 + Kx * S2 * 9 - K2 * S3 * 9 + X * (K2 * K) * S4 * 15) + X * (p12 + p13 + p23) * 3)
    TTu = N('TTu', mu5 * (V3 * (M2 * k5u) * -10 + Ku * S2 * 9))
    w5 = N('w5', T_.inv(N('m5', M1 * M2)))
    xw = N('xw', x3 * w5 * iH)
    OH = N('OH', Om * iH)
    WW = N('WW', M3 * W2 * a22 + M2 * W3 * be2)
    Gx = N('Gx', xw * (K2 * M23 * WW * 9 - OH * TTx))
    Gu = N('Gu', -(xw * (OH * TTu)))
    sV = N('sV', OH * V5)
    c2 = N('c2', W1 - OH * Y1k)
    Y1 = N('Y1', X * (mu5 + (M2P1 * A2 + M3P2 * A3)) - 1)
    Ax = N('Ax', Y1 * mu5 * Gx * 12 + mu5 * sV * Kx * 72 + mu5 * c2 * K * 36)
    Bu = N('Bu', Y1 * mu5 * Gu * 12 + mu5 * sV * Ku * 72)
    Jx = N('Jx', z2 * -6 - X * z3 * 2 - a2 * (X * 2 + 3) * ie * 3 - cb * f2 * (f * X * 2 + 3) * ip * 3)
    Ju = N('Ju', qq * 2)
    HM = N('HM', Hk * M2)
    m4 = mu5 * mu5
    m4 = N('mu54', m4 * m4)
    n4 = M1 * M1
    n4 = N('M14', n4 * n4)
    g, sA, sK, sB = (q[n] for n in ('g_', 's1_', 'sk_', 's2_'))
    gm, gn = (N('gm', g * m4), N('gn', g * n4))
    O('tA', N('tA', sA * (gm * Ax)))
    O('tB', N('tB', sB * (gn * Bu)))
    O('tK', N('tK', sK * (gm * Kx * 1j)))
    O('tL', N('tL', sB * (gn * Ku * 1j)))
    for n, v in (('Ax', Ax), ('Bu', Bu), ('Kx', Kx), ('Ku', Ku), ('mu5', mu5), ('Om', Om), ('M1', M1), ('M2', M2), ('M3', M3), ('a2', a2), ('be', be), ('x3', x3), ('ie', ie), ('ip', ip), ('A2', A2), ('A3', A3), ('M2P1', M2P1), ('M3P2', M3P2), ('Y1', Y1), ('Ya', N('Ya', Y1 + 1)), ('Yb', N('Yb', Y1 + ie)), ('Yc', N('Yc', Y1 + ip)), ('sV', sV), ('sv2', N('sv2', OH * (X * v2))), ('sv3', N('sv3', OH * (X * v3))), ('c2', c2), ('Gx', Gx), ('Gu', Gu), ('W1', W1), ('W2', W2), ('W3', W3), ('w5', w5), ('HJx', N('HJx', HM * Jx)), ('HJu', N('HJu', HM * Ju)), ('Hk', Hk), ('g', g)):
        O(n, v)
    return T_

def build(cls):
    t = T()
    n0 = pre(t, cls)
    suf(t)
    return (t, n0)
