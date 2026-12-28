""
import sys
if __name__ != 'flo_sc':
    sys.path.insert(0, '@KIT@/kb/src/s02/py')
    import dz_prog_v7 as V7
    from dz_prog_v7 import SZ, X, W_, BASE, C0, conv, choose as _choose
    PR = V7.PR; CST = lambda n: X(('c', n))
    def choose(v):   # (form of L, form of mu, body of Y1): 12 or 13 by the larger Q
        m = _choose(v); return (12 if m[0] == 23 else m[0], 'r13', m[2])
def build(mode=(12, 'r13', 2, 1, 1), ks=(0, 0)):
    Lf, mf, yf, td, ld = mode; P = PR(); L_ = P.let; g = P.V.__getitem__; r2, r3, s, a2, e, f, k, omk, a3, a22, e2, f2, c25, c35, x2, y2, d12, d13, d23 = [g(n) for n in 'r2 r3 s a2 e f k omk a3 a22 e2 f2 e3 f3 x2 y2 d12 d13 d23'.split()]
    op1 = L_('op1', 1 + s * s); X2r = L_('X2r', r2 * a2); L_('r2c', r2 + 0); L_('r3c', r3 + 0); ir2 = P.rcp('ir2', 'r2c'); ir3 = P.rcp('ir3g', 'r3c'); q2 = L_('q2', r2 * x2); x3 = L_('x3g', -((1 + q2) * ir3)); q3 = L_('q3', r3 * x3); V2 = L_('V2', x2 * e2); V3 = L_('V3', x3 * f2); y3 = P.rcp('y3g', 'V3'); a32 = P.rcp('a32g', 'x3g')
    dx12, dx13, dx23, dy12, dy13, dy23 = L_('dx12', 1 - x2), L_('dx13', 1 - x3), L_('dx23', x2 - x3), L_('dy12', 1 - y2), L_('dy13', 1 - y3), L_('dy23', y2 - y3); D12, D13, D23 = L_('D12', d12 * d12), L_('D13', d13 * d13), L_('D23', d23 * d23); c12, c13, c23 = L_('c12', D12 * d12), L_('c13', D13 * d13), L_('c23', D23 * d23); S = L_('S', 1 + (r2 + r3))
    E2 = L_('E2', (c12 - c23) * (1 - a22)); E3 = L_('E3', (c13 - c23) * (1 - a32)); c2S = L_('c2S', c23 * S); A1 = L_('A1', c13 * S + r2 * ((c12 - c13) * dx12)); Q2 = L_('ub2', c2S + E2 - A1); Q3 = L_('ub3', c2S + E3 - A1)                      # 64 65 66: A1 Q2 Q3
    ub = L_('ub23', 1 - (c25 if Lf == 12 else c35)); iu = P.rcp('iu', 'ub2' if Lf == 12 else 'ub3'); rm = L_('rm', ub * iu); L = L_('L', 1 + rm * A1); op = L_('op', rm * op1); W25 = L_('W25', (q2 * V2) * c25); kap = P.rcp('kap', 'L'); L_('ell', CST(1))      # 67 .. 74
    G23 = L_('G23', c23 * dy23); LY = L_('LY', {1: lambda: r2 * (c12 * dy12) + r3 * (c13 * dy13) - A1, 2: lambda: r3 * G23 - c12 * dy12 - (Q2 + A1) * y2, 3: lambda: -(c13 * dy13) - r2 * G23 - (Q3 + A1) * y3}[yf]())
    c2 = L_('c2', (1 + r2) * c12); c3 = L_('c3', r3 * c13); g3 = L_('g3', r3 * c23); w12 = L_('w12', (r2 * c12) * (D12 * (dx12 * dx12))); w13 = L_('w13', c3 * (D13 * (dx13 * dx13))); w23 = L_('w23', (r2 * g3) * (D23 * (dx23 * dx23))); iW = P.rcp('iW', 'W25'); W35 = L_('W35', (q3 * V3) * c35)      # 77 .. 84
    z12, z13, z23 = L_('z12', rm * w12), L_('z13', rm * w13), L_('z23', rm * w23); L2 = L_('L2', 2 * L); h1 = L_('h1', L2 + (1 + rm * (c2 + c3))); h2 = L_('h2', -(L2 + (c25 + rm * (c2 + g3)))); h3 = L_('h3', rm * (g3 - c3)); h5 = L_('h5', -(rm * Q2))      # 85 .. 92
    b = L_('b', 1 + W35); b25 = L_('b25', W25 + b); F11 = L_('F11', (z12 + z23) * b25 + W25 * b); F12 = L_('F12', z12 * b25 + W25); F15 = L_('F15', (z12 + (z23 + W25)) + z12 * W25); F22 = L_('F22', (z12 + z13) * b25 + (W25 + W35)); F25 = L_('F25', W25 * (z12 + (z13 + 1)) + z12); L_('F55', CST(0))      # 93 .. 100
    T = L_('T', z13 * F11 + z23 * F12 + W35 * F15); iT = P.rcp('iT', 'T'); L_('th', CST(1))      # 101 102 103
    q13 = L_('q13', (F11 * h1 + (F12 * h2 + F15 * h5)) * iT); q23 = L_('q23', (F12 * h1 + (F22 * h2 + F25 * h5)) * iT); L_('q53', CST(0))
    q12 = L_('q12', (h1 * ((z13 + z23) * b25 + W35 * (1 + W25)) + (h3 * (z13 * b25 + W35) + h5 * (z13 * b + (z23 + W35)))) * iT)
    q15 = L_('q15', ((W35 * (z12 + W25) + z23 * (W25 + W35)) * h1 + ((z12 * W35 - z13 * W25) * h2 - (z12 * (z13 + z23) + z13 * (z23 + W25)) * h5)) * iT)
    q25 = L_('q25', ((z12 * W35 - z23) * h1 + ((W35 * (z12 + 1) + z13 * b) * h2 - (z12 * (z13 + z23) + (z13 + 1) * z23) * h5)) * iT); L_('T3', CST(3))      # 107 .. 110
    X1s = L_('X1s', 2 * A1 + (c2 + c3) - (w12 * q12 + w13 * q13)); e12, e13, e23 = L_('e12', c12 * (D12 * (dy12 * dy12))), L_('e13', c3 * (D13 * (dy13 * dy13))), L_('e23', g3 * (D23 * (dy23 * dy23))); X2s = L_('X2s', (w12 * q12 - w23 * q23) - (2 * A1 + (c2 + g3)))      # 111 .. 115
    L_('q3c', q3 * c35); i3c = P.rcp('i3c', 'q3c'); R0 = L_('R0', (r2 * c12) * q12 + c3 * q13 - 9 * ((1 + r2) * e12 + e13))      # 116 117 118
    H = L_('H', 3 * X1s + iW * (4 * (Q2 * (1 + 2 * c25)) - (2 + c25) * X2s) + ((2 * A1 + c2) * q12 + (c3 * q13 - g3 * q23) - 9 * (((1 + r2) * e12 + e13) + ir2 * ((1 + r2) * e12 + e23))))      # 119
    L_('Th', H + 0); HT = L_('HT', H * H); Q1s = L_('Q1s', rm * R0 + (q15 - 9)); E1 = L_('E1', R0 + (6 * LY + (2 * (A1 * q15) + 3 * X1s)))      # 120 .. 123
    cu = lambda u, v: (u + v) * (5 * (u * u + v * v) - 2 * (u * v))
    u12 = L_('u12', -(3 * ((1 + ir2) * (dy12 * D12)))); v12 = L_('v12', q12 * (dx12 * D12)); u13 = L_('u13', -(3 * (dy13 * D13))); v13 = L_('v13', q13 * (dx13 * D13)); C1 = L_('C1', (r2 * d12) * cu(u12, v12) + (r3 * d13) * cu(u13, v13)); u23 = L_('u23', 3 * (ir2 * (dy23 * D23))); v23 = L_('v23', q23 * (dx23 * D23))      # 124 .. 130
    u25 = L_('u25', 3 * (ir2 * a22)); v25 = L_('v25', q25 * V2); C2 = L_('C2', ((r2 * r3) * d23) * cu(u23, v23) + X1s * (45 + q15 * (6 + 5 * q15))); v35 = L_('v35', ((g3 - c3) + (w13 * q13 + w23 * q23)) * i3c)      # 131 .. 134
    C3 = L_('C3', ((e * ((r2 * V2) * iW)) * (X2s - 2 * Q2)) * (5 * (u25 * u25 + v25 * v25) - 2 * (u25 * v25)) + (5 * (r3 * f)) * (((rm * v35) * (rm * v35)) * v35)); [L_('zz%d' % i, CST(0)) for i in range(4)]      # 135 .. 139
    Cc = L_('Cc', C1 + (C2 + C3) - 36 * H)      # 140
    W1 = L_('W1', 1 + k); A2 = L_('A2', a22 * a2); A3 = L_('A3', a32 * a3); W2 = L_('W2', omk * A2); W3 = L_('W3', omk * A3); wz = L_('w', W2 - W1); z2 = L_('z2', ir2 + x2); qh = L_('qh', r2 * (W2 * (a22 * (z2 * z2))) + r3 * (W3 * x3))      # 141 .. 148
    QK = L_('QK0', -(27 * (H * qh) + wz * Cc)); N3 = L_('N3', LY * QK + 3 * (H * (W1 * H + wz * E1))); Lyb = L_('Lyb', rm * (LY * S) + L * (1 + (r2 * y2 + r3 * y3)))      # 149 150 151
    Lz = L_('Lzk', kap * (rm * ((S * W1) * H) + wz * (S * Q1s + (L2 * (r2 * q12 + r3 * q13) + 6 * Lyb)))); Yh = L_('Yh', kap * LY); m5h = L_('m5h', kap + 0); yh = L_('yh', kap * Lyb); YB = L_('YB', kap * yh); m5Y = L_('m5Y', m5h * Yh)      # 152 .. 157
    s3 = L_('s3', r2 * A2 + r3 * A3); Pc = L_('P3c', kap * (1 + s3)); Mc = L_('M3c', kap * (1 - s3)); rY = rm * Yh; f3 = L_('f3s', X2r * (rY + y2) + (r3 * a3) * (rY + y3)); r = L_('r', op1 - 1); FY5 = L_('FY5', m5h * (kap * (((1 + rY) + f3) - (r * k) * ((1 + rY) - f3)))); PP = L_('PP', m5Y + YB); PU = L_('PU', PP * (kap * (1 + (X2r + r3 * a3)))); Nk = L_('Nk', -(3 * (wz * wz))); em = L_('em', m5h * m5h); L_('M5', m5h + 0); yQ = L_('yQ', yh * QK); gL = L_('gL', yQ + 3 * (Lz * H)); mN = L_('mN', m5h * N3)      # 158 .. 171
    for j in (0, 1, 2):
        a = g('al%d' % j); z = g('zt%d' % j) if j else None; n = lambda q: '%s_%d' % (q, j); Om = L_(n('Om'), 1 - (r * r) * z if j else 1 - r * r); FS = L_(n('FS'), Pc - ((r * z) * k) * Mc if j else Pc - (r * k) * Mc); al2 = L_(n('a2'), a * a); al3 = L_(n('a3'), al2 * a); L_(n('X2'), (Nk * al2) * m5h); FH = L_(n('FH'), ((3 * op) * FS) * HT); ah = L_(n('ah'), (3 * al2) * HT); L_(n('H0'), ah * PU); L_(n('H1'), ah * FY5); L_(n('K1'), (((3 * em) * FS) * al3) * HT)
        for sg, t in ((1, 'p'), (-1, 'm')): q = lambda c: '%s_%d%s' % (c, j, t); o = PP - al3 * m5Y if sg == 1 else PP + al3 * m5Y; o = L_(q('OF'), o if j == 0 else Om * o); L_(q('X1'), o * H); G_ = L_(q('Gp'), mN * ((1 - al3) if sg == 1 else (1 + al3)) + gL); L_(q('K2'), em * (Om * G_ - FH))
    return P
rows = lambda P: [(j, sg, {n: P.ix['%s_%d%s' % (n, j, t if n in ('X1', 'K2', 'Gp') else '')] for n in ('X1', 'X2', 'K2', 'K1', 'H0', 'H1', 'a3', 'Gp', 'Om', 'FS')}) for j in (0, 1, 2) for sg, t in ((1, 'p'), (-1, 'm'))]; _S = {}
def steps(sgn, mode, ks=(0, 0)):
    if (sgn, mode, ks) not in _S: P = build(mode, ks); _S[(sgn, mode, ks)] = (SZ.steps(sgn)[:21] + [dict(slot=35 + i, kind='rcp', x=t[1]) if t[0] == 'rcp' else dict(slot=35 + i, kind='ce', x=conv(t)) for i, (n, t) in enumerate(P.sl)], P)
    return _S[(sgn, mode, ks)]
if __name__ == '__main__':
    c = lambda t: 0 if t[0] in 'vc' or t[0] == 'rcp' else sum(c(x) for x in t[1:]) + (1 if t[0] == '*' and 'c' not in (t[1][0], t[2][0]) else 0); L0 = None
    for m in ((12, 'r13', 2, 1, 1), (13, 'r13', 3, 1, 1), (12, 'r13', 1, 1, 1)):
        P = build(m); names = [n for n, t in P.sl]; L0 = L0 or names; assert names == L0; W = {'op1': 35, 'X2r': 36, 'ub2': 65, 'ub3': 66, 'op': 71, 'ell': 74, 'th': 103, 'H': 119, 'HT': 121, 'm5h': 154, 'r': 162, 'em': 167, 'M5': 168, 'Om_0': 172, 'K2_2m': 225}; print(m, 'steps', len(P.sl), 'last slot', 34 + len(P.sl), 'products', sum(c(t) for n, t in P.sl), 'reciprocals', sum(t[0] == 'rcp' for n, t in P.sl), 'fixed places', all(P.ix[n] == i for n, i in W.items()), [(n, P.ix[n], i) for n, i in W.items() if P.ix[n] != i])
