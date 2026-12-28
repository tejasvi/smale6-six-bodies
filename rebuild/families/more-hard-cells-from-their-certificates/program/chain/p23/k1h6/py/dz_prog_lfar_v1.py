import sys
sys.path.insert(0, '@ROOT@/p05/py')
import dz_prog_v7 as V7
from dz_prog_v7 import SZ, X, W_, BASE, C0, conv, choose
PR = V7.PR; CST = lambda n: X(('c', n))
def build(mode=(12, 'r13', 2, 1, 1), ks=(0, 0)):
    Lf, mf, yf, td, ld = mode; P = PR(); L_ = P.let; g = P.V.__getitem__; r2, r3, s, a2, e, f, k, omk, a3, a22, e2, f2, c25, c35, x2, y2, d12, d13, d23 = [g(n) for n in 'r2 r3 s a2 e f k omk a3 a22 e2 f2 e3 f3 x2 y2 d12 d13 d23'.split()]; K0, KT = 2 ** ks[0], 2 ** ks[1]
    op = L_('op', 1 + s * s); X2r = L_('X2r', r2 * a2); L_('r2c', r2 + 0); L_('r3c', r3 + 0); ir2 = P.rcp('ir2', 'r2c'); ir3 = P.rcp('ir3g', 'r3c'); q2 = L_('q2', r2 * x2); x3 = L_('x3g', -((1 + q2) * ir3)); q3 = L_('q3', r3 * x3); V2 = L_('V2', x2 * e2); V3 = L_('V3', x3 * f2); y3 = P.rcp('y3g', 'V3'); a32 = P.rcp('a32g', 'x3g')
    dx12, dx13, dx23, dy12, dy13, dy23 = L_('dx12', 1 - x2), L_('dx13', 1 - x3), L_('dx23', x2 - x3), L_('dy12', 1 - y2), L_('dy13', 1 - y3), L_('dy23', y2 - y3); D12, D13, D23 = L_('D12', d12 * d12), L_('D13', d13 * d13), L_('D23', d23 * d23); c12, c13, c23 = L_('c12', D12 * d12), L_('c13', D13 * d13), L_('c23', D23 * d23); S = L_('S', 1 + (r2 + r3))
    E2 = L_('E2', (c12 - c23) * (1 - a22)); E3 = L_('E3', (c13 - c23) * (1 - a32)); c2S = L_('c2S', c23 * S); L_('ub2', 1 - c25); L_('ub3', 1 - c35); L_('ub23', c25 - c35)
    A1 = L_('A1', c13 * S + r2 * ((c12 - c13) * dx12)) if mf != 'r12' else L_('A1', c12 * S + r3 * ((c13 - c12) * dx13))
    iu = P.rcp('iu', {12: 'ub2', 13: 'ub3', 23: 'ub23'}[Lf])
    L = L_('L', {12: lambda: (c2S + E2 - c25 * A1) * iu, 13: lambda: (c2S + E3 - c35 * A1) * iu, 23: lambda: c2S + (c25 * E3 - c35 * E2) * iu}[Lf]())
    iv = L_('iv', CST(0)) if mf in ('r13', 'r12') else P.rcp('iv', {'d12': 'ub2', 'd12r': 'ub2', 'd13r': 'ub3', 'd23': 'ub23'}[mf])
    a_ = L_('pl', r2 * d12); pl = r2 * ((c12 - c23) * dx12) + r3 * ((c13 - c23) * dx13)
    mu = L_('mu', {'r13': lambda: L - A1, 'r12': lambda: L - A1, 'd12': lambda: (c2S + E2 - (r2 * (c12 * dx12) + r3 * (c13 * dx13))) * iv, 'd12r': lambda: (E2 - pl) * iv, 'd13r': lambda: (E3 - pl) * iv, 'd23': lambda: (E3 - E2) * iv}[mf]())
    kap = P.rcp('kap', 'L') if ld else L_('kap', CST(1))
    ell = L_('ell', CST(1)) if ld else L_('ell', L + 0)
    Af = L_('G23', K0 * (L - (r3 * c13) * dx13)); G23 = c23 * dy23; LY = L_('LY', {1: lambda: r2 * (c12 * dy12) + r3 * (c13 * dy13) + mu - L, 2: lambda: r3 * G23 - c12 * dy12 + (mu * c25) * y2 - L * y2, 3: lambda: (mu * c35) * y3 - c13 * dy13 - r2 * G23 - L * y3}[yf]())
    c2 = L_('c2', (1 + r2) * c12); c3 = L_('c3', r3 * c13); g3 = L_('g3', r3 * c23); m25 = L_('m25', mu * c25); m35 = L_('m35', mu * c35); Bf = L_('L2', K0 * (c35 * q3)); L2 = 2 * L
    w12 = L_('w12', K0 * ((r2 * c12) * (D12 * (dx12 * dx12)))); w13 = L_('w13', K0 * (c3 * (D13 * (dx13 * dx13)))); w23 = L_('w23', K0 * ((r2 * g3) * (D23 * (dx23 * dx23)))); w25 = L_('w25', K0 * ((q2 * V2) * c25)); w35 = L_('w35', K0 * ((q3 * V3) * c35)); w15 = L_('w15', CST(K0))
    h1 = L_('h1', K0 * (L2 + c2 + (c3 + mu))); h2 = L_('h2', K0 * -(L2 + c2 + (g3 + m25))); h3 = L_('h3', K0 * (g3 - c3)); h5 = L_('h5', K0 * (c25 - 1))
    Cf = L_('b', KT * (((mu * (w15 * Bf)) * y2 - Af * (w15 * dy12 + Bf)) * (V2 * (dx12 * D12)))); b25 = L_('b25', w25 + (w15 + w35)); F11 = L_('F11', Cf + KT * ((w35 * (w12 + mu * w25) + w23 * b25))); F12 = L_('F12', Cf + KT * (w12 * w35)); F15 = L_('F15', Cf + KT * (w15 * w23)); F22 = L_('F22', Cf + KT * ((w35 * (w12 + mu * w15) + w13 * b25))); F25 = L_('F25', Cf + KT * (w13 * w25)); F55 = L_('F55', mu * Cf + KT * ((w12 * (w13 + w23) + (w13 * (w23 + mu * w25) + mu * (w15 * w23)))))
    T = L_('T', w13 * F11 + w23 * F12 + mu * (w35 * F15))
    iT = P.rcp('iT', 'T') if td else L_('iT', CST(1))
    th = L_('th', CST(1)) if td else L_('th', T + 0)
    q13 = L_('q13', (KT * ((w35 * (w12 + mu * w25) + w23 * b25) * h1 + ((w12 * w35) * h2 + (w15 * w23) * (mu * h5))) - Cf * h3) * iT); q23 = L_('q23', (KT * ((w12 * w35) * h1 + ((w35 * (w12 + mu * w15) + w13 * b25) * h2 + (w13 * w25) * (mu * h5))) - Cf * h3) * iT); q53 = L_('q53', (KT * ((w15 * w23) * h1 + ((w13 * w25) * h2 + (w12 * (w13 + w23) + (w13 * (w23 + mu * w25) + mu * (w15 * w23))) * h5)) - Cf * h3) * iT); q12 = L_('q12', (KT * (h1 * ((w13 + w23) * b25 + mu * (w35 * (w15 + w25))) + h3 * (w13 * b25 + mu * (w15 * w35)) + (mu * h5) * (w13 * w15 + w13 * w35 + w15 * (w23 + mu * w35)))) * iT); q15 = L_('q15', (KT * ((w35 * (w12 + mu * w25) + w23 * (w25 + w35)) * h1 + ((w12 * w35 - w13 * w25) * h2 - (w12 * (w13 + w23) + w13 * (w23 + mu * w25)) * h5))) * iT); q25 = L_('q25', (KT * ((w12 * w35 - w15 * w23) * h1 + ((w35 * (w12 + mu * w15) + w13 * (w15 + w35)) * h2 - (w12 * (w13 + w23) + (w13 + mu * w15) * w23) * h5))) * iT); T3 = L_('T3', 3 * th); c_ = L_('T9', (r2 * mu) * e); T9 = 9 * th
    e12, e13, e23, e25 = L_('e12', c12 * (D12 * (dy12 * dy12))), L_('e13', c3 * (D13 * (dy13 * dy13))), L_('e23', g3 * (D23 * (dy23 * dy23))), L_('e25', m25 * (y2 * a22))
    Eh = L_('Eh', (1 + r2) * e12 + (e13 + mu)); Fl = L_('Fl', c3 * q13 + mu * q15); Q1 = L_('Q1', (r2 * c12) * q12 + Fl - T9 * Eh); H = L_('H', (c2 + L2) * q12 + (Fl - (g3 * q23 + m25 * q25)) - T9 * (Eh + ir2 * ((1 + r2) * e12 + (e23 + e25)))); Th = L_('Th', th * H); HT = L_('HT', Th * H); TTh = L_('TTh', th * Th); E1 = L_('E1', Q1 + (L2 * q15 + T3 * (2 * LY)))
    def cu(n, wd, u, v): u = L_('u' + n, u); v = L_('v' + n, v); q = L_('s' + n, (u + v) * (u + v)); return wd * (v * (q + 4 * (v * v)) + u * (q + 4 * (u * u)))
    q_ = q15; sq = lambda u, v: (u + v) * (u + v)
    u12 = L_('u12', -(T3 * ((1 + ir2) * (dy12 * D12)))); Nf = L_('v12', (KT * (h1 * (w23 * (y2 * w35 - Bf) - w35 * (Af + mu * Bf)) + (h2 * (Bf * w13 - w35 * (Af + w13)) + h5 * (Af * (w13 + w23) + w13 * (mu * Bf + w23 * dy12))))) * iT); de = L_('s12', Nf * (dx12 * D12)); u13 = L_('u13', -(T3 * (dy13 * D13))); v13 = L_('v13', q13 * (dx13 * D13)); Uf = L_('s13', L * (1 + q2 * y2) - (c3 * dx13 + r2 * (g3 * (y2 * dx23)))); C1 = L_('C1', (r3 * d13) * (v13 * (sq(u13, v13) + 4 * (v13 * v13)) + u13 * (sq(u13, v13) + 4 * (u13 * u13))))
    u23 = L_('u23', T3 * (ir2 * (dy23 * D23))); v23 = L_('v23', q23 * (dx23 * D23)); qq = L_('s23', q15 * q15); u25 = L_('u25', T3 * (ir2 * a22)); dg = L_('v25', -(Nf * V2)); S1 = L_('s25', a_ * de + c_ * dg)
    C2 = L_('C2', qq * (5 * (q_ * Uf) + 3 * (5 * S1 + (a_ * u12 + (c_ * u25 - mu * T3))))); v35 = L_('v35', -(q53 * V3))
    C3 = L_('C3', 3 * (q_ * (a_ * (u12 * u12 + de * (2 * u12 + 5 * de)) + (c_ * (u25 * u25 + dg * (2 * u25 + 5 * dg)) + mu * (T3 * T3)))) + (a_ * (de * (de * (5 * de + 3 * u12) + 3 * (u12 * u12)) + 5 * (u12 * (u12 * u12))) + (c_ * (dg * (dg * (5 * dg + 3 * u25) + 3 * (u25 * u25)) + 5 * (u25 * (u25 * u25))) - 5 * (mu * (T3 * (T3 * T3))))) + (((r2 * r3) * d23) * (v23 * (sq(u23, v23) + 4 * (v23 * v23)) + u23 * (sq(u23, v23) + 4 * (u23 * u23))) + ((r3 * mu) * f) * (5 * (v35 * (v35 * v35)))))
    Cc = L_('Cc', C1 + (C2 + C3) - 36 * TTh)
    W1 = L_('W1', 1 + k); A2 = L_('A2', a22 * a2); A3 = L_('A3', a32 * a3); W2 = L_('W2', omk * A2); W3 = L_('W3', omk * A3); wz = L_('w', W2 - W1); z2 = L_('z2', ir2 + x2); qh = L_('qh', r2 * (W2 * (a22 * (z2 * z2))) + r3 * (W3 * x3))
    QK = L_('QK0', -(27 * (TTh * qh) + wz * Cc)); N3 = L_('N3', LY * QK + 3 * (Th * (W1 * H + wz * E1))); Lyb = L_('Lyb', LY * S + L * (1 + (r2 * y2 + r3 * y3))); Lz = L_('Lzk', kap * ((S * W1) * H + wz * (S * Q1 + (L2 * (r2 * q12 + r3 * q13) + T3 * (2 * Lyb))))); Yh = L_('Yh', kap * LY); L_('m5h', CST(1)); yh = L_('yh', 1 + ((r2 * c25) * y2 + (r3 * c35) * y3)); YB = L_('YB', kap * yh); m5h = L_('m5Y', mu * kap)
    s3 = L_('s3', r2 * A2 + r3 * A3); Pc = L_('P3c', kap * (1 + s3)); Mc = L_('M3c', kap * (1 - s3)); f3 = L_('f3s', X2r * (Yh + ell * y2) + (r3 * a3) * (Yh + ell * y3)); r = L_('r', op - 1); FY5 = L_('FY5', kap * (((ell + Yh) + f3) - (r * k) * ((ell + Yh) - f3))); PP = L_('PP', Yh + YB); PU = L_('PU', PP * (kap * (1 + (X2r + r3 * a3)))); Nk = L_('Nk', -(T3 * (wz * wz))); em = L_('em', ell * m5h); L_('M5', (ell * ell) * m5h); yQ = L_('yQ', yh * QK); gL = L_('gL', m5h * yQ + 3 * (Lz * Th)); mN = L_('mN', m5h * N3)
    for j in (0, 1, 2):
        a = g('al%d' % j); z = g('zt%d' % j) if j else None; n = lambda q: '%s_%d' % (q, j); Om = L_(n('Om'), 1 - (r * r) * z if j else 1 - r * r); FS = L_(n('FS'), Pc - ((r * z) * k) * Mc if j else Pc - (r * k) * Mc); al2 = L_(n('a2'), a * a); al3 = L_(n('a3'), al2 * a); L_(n('X2'), Nk * al2); FH = L_(n('FH'), ((3 * op) * FS) * HT); ah = L_(n('ah'), (3 * al2) * HT); L_(n('H0'), ah * PU); L_(n('H1'), ah * FY5); L_(n('K1'), (((3 * em) * FS) * al3) * HT)
        for sg, t in ((1, 'p'), (-1, 'm')): q = lambda c: '%s_%d%s' % (c, j, t); o = PP - al3 * Yh if sg == 1 else PP + al3 * Yh; o = L_(q('OF'), o if j == 0 else Om * o); L_(q('X1'), o * H); G_ = L_(q('Gp'), mN * ((1 - al3) if sg == 1 else (1 + al3)) + gL); L_(q('K2'), em * (Om * G_ - FH))
    return P
rows = lambda P: [(j, sg, {n: P.ix['%s_%d%s' % (n, j, t if n in ('X1', 'K2', 'Gp') else '')] for n in ('X1', 'X2', 'K2', 'K1', 'H0', 'H1', 'a3', 'Gp', 'Om', 'FS')}) for j in (0, 1, 2) for sg, t in ((1, 'p'), (-1, 'm'))]; _S = {}
def steps(sgn, mode, ks=(0, 0)):
    if (sgn, mode, ks) not in _S: P = build(mode, ks); _S[(sgn, mode, ks)] = (SZ.steps(sgn)[:21] + [dict(slot=35 + i, kind='rcp', x=t[1]) if t[0] == 'rcp' else dict(slot=35 + i, kind='ce', x=conv(t)) for i, (n, t) in enumerate(P.sl)], P)
    return _S[(sgn, mode, ks)]
if __name__ == '__main__':
    c = lambda t: 0 if t[0] in 'vc' or t[0] == 'rcp' else sum(c(x) for x in t[1:]) + (1 if t[0] == '*' and 'c' not in (t[1][0], t[2][0]) else 0); L0 = None
    for m in ((12, 'r13', 2, 1, 1), (23, 'd23', 3, 0, 1), (13, 'd12r', 1, 0, 0)):
        P = build(m); names = [n for n, t in P.sl]; L0 = L0 or names; assert names == L0; print(m, 'steps', len(P.sl), 'last slot', 34 + len(P.sl), 'products', sum(c(t) for n, t in P.sl), 'reciprocals', sum(t[0] == 'rcp' for n, t in P.sl))
