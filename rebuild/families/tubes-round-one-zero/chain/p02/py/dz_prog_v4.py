import sys
A = '@ROOT@/'; ARG0 = sys.argv[:]; sys.path[:0] = [A + 'p23/creg/py', A + 'p08/py']; sys.argv = ['x', 'dbg0']
import sz_exact_v1 as SZ
from creg_phi_v1 import X, w as W_
sys.argv = ARG0; BASE = ['t', 'k', 'omk', 'r1', 'ir3', 'a3', 'a22', 'a32', 'e2', 'f2', 'e3', 'f3', 'x2', 'x3', 'ie2', 'if2', 'y2', 'y3', 'd12', 'd13', 'd23']; C0 = ['r2', 'r3', 's', 'a2', 'e', 'f', 'r12', 'r13', 'r23', 'al0', 'al1', 'al2', 'zt1', 'zt2']
class PR:
    def __init__(s): s.sl = []; s.ix = {n: i for i, n in enumerate(C0 + BASE)}; s.V = {n: X(('v', i)) for n, i in s.ix.items()}
    def let(s, n, ex): assert n not in s.ix, n; k = 35 + len(s.sl); s.sl.append((n, ex.t)); s.ix[n] = k; s.V[n] = X(('v', k)); return s.V[n]
    def rcp(s, n, of): return s.let(n, X(('rcp', s.ix[of])))
def build(mode=(2, 2, 3)):
    P = PR(); L_ = P.let; g = P.V.__getitem__; r2, r3, s, a2, e, f, k, omk, a3, a22, e2, f2, c25, c35, x2, y2, d12, d13, d23 = [g(n) for n in 'r2 r3 s a2 e f k omk a3 a22 e2 f2 e3 f3 x2 y2 d12 d13 d23'.split()]
    op = L_('op', 1 + s * s); X2r = L_('X2r', r2 * a2); L_('r2c', r2 + 0); L_('r3c', r3 + 0); ir2 = P.rcp('ir2', 'r2c'); ir3 = P.rcp('ir3g', 'r3c'); q2 = L_('q2', r2 * x2); x3 = L_('x3g', -((1 + q2) * ir3)); q3 = L_('q3', r3 * x3); V2 = L_('V2', x2 * e2); V3 = L_('V3', x3 * f2); y3 = P.rcp('y3g', 'V3'); a32 = P.rcp('a32g', 'x3g')
    dx12, dx13, dx23, dy12, dy13, dy23 = L_('dx12', 1 - x2), L_('dx13', 1 - x3), L_('dx23', x2 - x3), L_('dy12', 1 - y2), L_('dy13', 1 - y3), L_('dy23', y2 - y3); D12, D13, D23 = L_('D12', d12 * d12), L_('D13', d13 * d13), L_('D23', d23 * d23); c12, c13, c23 = L_('c12', D12 * d12), L_('c13', D13 * d13), L_('c23', D23 * d23); S = L_('S', 1 + (r2 + r3))
    A1 = L_('A1', c13 * S + r2 * ((c12 - c13) * dx12)) if mode[2] == 3 else L_('A1', c12 * S + r3 * ((c13 - c12) * dx13))
    if mode[0] == 2: B = L_('B', c12 * (1 - a22) + r3 * (c23 * (1 - x3 * a22))); L_('ue', 1 - c25); iu = P.rcp('iu', 'ue'); L = L_('L', (B - c25 * A1) * iu)
    else: B = L_('B', c13 * (1 - a32) + r2 * (c23 * (1 - x2 * a32))); L_('ue', 1 - c35); iu = P.rcp('iu', 'ue'); L = L_('L', (B - c35 * A1) * iu)
    mu = L_('mu', L - A1); m1 = P.rcp('m1', 'L'); m5 = L_('m5', mu * m1); G23 = L_('G23', c23 * dy23)
    Y1 = L_('Y1', {1: lambda: m1 * (r2 * (c12 * dy12) + r3 * (c13 * dy13) + mu) - 1, 2: lambda: m1 * (r3 * G23 - c12 * dy12 + (mu * c25) * y2) - y2, 3: lambda: m1 * ((mu * c35) * y3 - c13 * dy13 - r2 * G23) - y3}[mode[1]]())
    c2 = L_('c2', (1 + r2) * c12); c3 = L_('c3', r3 * c13); g3 = L_('g3', r3 * c23); m25 = L_('m25', mu * c25); m35 = L_('m35', mu * c35); L2 = L_('L2', 2 * L)
    w12 = L_('w12', (r2 * c12) * (D12 * (dx12 * dx12))); w13 = L_('w13', c3 * (D13 * (dx13 * dx13))); w23 = L_('w23', (r2 * g3) * (D23 * (dx23 * dx23))); w25 = L_('w25', (q2 * V2) * m25); w35 = L_('w35', (q3 * V3) * m35); w15 = mu
    h1 = L_('h1', L2 + c2 + (c3 + mu)); h2 = L_('h2', -(L2 + c2 + (g3 + m25))); h3 = L_('h3', g3 - c3); h5 = L_('h5', m25 - mu)
    b = L_('b', w15 + w35); b25 = L_('b25', w25 + b); F11 = L_('F11', (w12 + w23) * b25 + w25 * b); F12 = L_('F12', w12 * b25 + w15 * w25); F15 = L_('F15', w15 * (w12 + w23 + w25) + w12 * w25); F22 = L_('F22', (w12 + w13) * b25 + w15 * (w25 + w35)); F25 = L_('F25', w25 * (w12 + w13 + w15) + w12 * w15); F55 = L_('F55', w12 * (w23 + w25 + (w13 + w15)) + (w13 + w15) * (w23 + w25))
    T = L_('T', w13 * F11 + w23 * F12 + w35 * F15); iT = P.rcp('iT', 'T'); q13 = L_('q13', (F11 * h1 + F12 * h2 + F15 * h5) * iT); q23 = L_('q23', (F12 * h1 + F22 * h2 + F25 * h5) * iT); q53 = L_('q53', (F15 * h1 + F25 * h2 + F55 * h5) * iT)
    n12 = L_('n12', h1 * ((w13 + w23) * b25 + w35 * (w15 + w25)) + h3 * (w13 * b25 + w15 * w35) + h5 * (w13 * w15 + w13 * w35 + w15 * (w23 + w35))); q12 = L_('q12', n12 * iT); q15 = L_('q15', q13 - q53); q25 = L_('q25', q23 - q53)
    e12, e13, e23, e25 = L_('e12', c12 * (D12 * (dy12 * dy12))), L_('e13', c3 * (D13 * (dy13 * dy13))), L_('e23', g3 * (D23 * (dy23 * dy23))), L_('e25', m25 * (y2 * a22))
    Eh = L_('Eh', (1 + r2) * e12 + (e13 + mu)); Fl = L_('Fl', c3 * q13 + mu * q15); Q1 = L_('Q1', (r2 * c12) * q12 + Fl - 9 * Eh); h = L_('h', (c2 + L2) * q12 + (Fl - (g3 * q23 + m25 * q25)) - 9 * (Eh + ir2 * ((1 + r2) * e12 + (e23 + e25)))); hh = L_('hh', h * h); E1 = L_('E1', Q1 + L2 * (q15 + 3 * Y1))
    def cu(n, wd, u, v): u = L_('u' + n, u); v = L_('v' + n, v); q = L_('s' + n, (u + v) * (u + v)); return wd * (v * (q + 4 * (v * v)) + u * (q + 4 * (u * u)))
    C1 = L_('C1', cu('12', r2 * d12, (-3) * ((1 + ir2) * (dy12 * D12)), q12 * (dx12 * D12)) + cu('13', r3 * d13, (-3) * (dy13 * D13), q13 * (dx13 * D13))); C2 = L_('C2', cu('23', (r2 * r3) * d23, 3 * (ir2 * (dy23 * D23)), q23 * (dx23 * D23)) + cu('25', (r2 * mu) * e, 3 * (ir2 * a22), q25 * V2)); v35 = L_('v35', -(q53 * V3)); C3 = L_('C3', mu * (q15 * ((q15 - 3) * (q15 - 3) + 4 * (q15 * q15)) - 3 * ((q15 - 3) * (q15 - 3) + 36)) + ((r3 * mu) * f) * (5 * (v35 * (v35 * v35)))); Cc = L_('Cc', C1 + (C2 + C3) - 36 * h)
    W1 = L_('W1', 1 + k); A2 = L_('A2', a22 * a2); A3 = L_('A3', a32 * a3); W2 = L_('W2', omk * A2); W3 = L_('W3', omk * A3); wz = L_('w', W2 - W1); z2 = L_('z2', ir2 + x2); qh = L_('qh', r2 * (W2 * (a22 * (z2 * z2))) + r3 * (W3 * x3))
    QK = L_('QK', -(L * (27 * (h * qh) + wz * Cc))); N3 = L_('N3', Y1 * QK + 3 * (h * (W1 * h + wz * E1))); yb = L_('yb', Y1 * S + (1 + (r2 * y2 + r3 * y3))); Yb = L_('Yb', m1 * yb); Lz = L_('Lzk', m1 * ((S * W1) * h + wz * (S * Q1 + L2 * (r2 * q12 + r3 * q13 + 3 * yb)))); m5Y = L_('m5Y', m5 * Y1); s3 = L_('s3', r2 * A2 + r3 * A3); Pc = L_('P3c', m1 * (1 + s3)); Mc = L_('M3c', m1 * (1 - s3)); f3 = L_('f3s', X2r * (Y1 + y2) + (r3 * a3) * (Y1 + y3)); r = L_('r', op - 1); FY5 = L_('FY5', m5 * (m1 * ((1 + Y1) + f3) - (r * k) * (m1 * ((1 + Y1) - f3)))); PP = L_('PP', m5Y + Yb); PU = L_('PU', PP * (m1 * (1 + (X2r + r3 * a3)))); Nk = L_('Nk', (-3) * (wz * wz)); m52 = L_('m52', m5 * m5)
    for j in (0, 1, 2):
        a = g('al%d' % j); z = g('zt%d' % j) if j else None; n = lambda q: '%s_%d' % (q, j); Om = L_(n('Om'), 1 - (r * r) * z if j else 1 - r * r); FS = L_(n('FS'), Pc - ((r * z) * k) * Mc if j else Pc - (r * k) * Mc); al2 = L_(n('a2'), a * a); al3 = L_(n('a3'), al2 * a); L_(n('X2'), (Nk * al2) * m5); bs = L_(n('bs'), (Om * Yb) * QK + (((3 * Om) * Lz) * h - ((3 * op) * FS) * hh)); Omm = L_(n('Omm'), (Om * m5) * N3); ah = L_(n('ah'), (3 * al2) * hh); L_(n('H0'), ah * PU); L_(n('H1'), ah * FY5); L_(n('K1'), (((3 * m52) * FS) * al3) * hh)
        for sg, t in ((1, 'p'), (-1, 'm')): q = lambda c: '%s_%d%s' % (c, j, t); o = PP - al3 * m5Y if sg == 1 else PP + al3 * m5Y; o = L_(q('OF'), o if j == 0 else Om * o); L_(q('X1'), o * h); L_(q('K2'), m52 * (Omm * ((1 - al3) if sg == 1 else (1 + al3)) + bs))
    return P
SC = SZ.SC
def conv(t):
    o = t[0]
    if o == 'v': return ['var', t[1]]
    if o == 'c': return ['cst', t[1] * SC, 0]
    if o == 'n': return ['neg', conv(t[1])]
    return [{'+': 'add', '-': 'sub', '*': 'mul'}[o], conv(t[1]), conv(t[2])]
_S = {}
def steps(sgn, mode):
    if (sgn, mode) not in _S: P = build(mode); _S[(sgn, mode)] = (SZ.steps(sgn)[:21] + [dict(slot=35 + i, kind='rcp', x=t[1]) if t[0] == 'rcp' else dict(slot=35 + i, kind='ce', x=conv(t)) for i, (n, t) in enumerate(P.sl)], P)
    return _S[(sgn, mode)]
def rows(P): return [(j, sg, {n: P.ix['%s_%d%s' % (n, j, t if n in ('X1', 'K2') else '')] for n in ('X1', 'X2', 'K2', 'K1', 'H0', 'H1', 'a3')}) for j in (0, 1, 2) for sg, t in ((1, 'p'), (-1, 'm'))]
if __name__ == '__main__': P = build(); c = lambda t: 0 if t[0] in 'vc' or t[0] == 'rcp' else sum(c(x) for x in t[1:]) + (1 if t[0] == '*' and 'c' not in (t[1][0], t[2][0]) else 0); print('steps', len(P.sl), 'last slot', 34 + len(P.sl), 'products', sum(c(t) for n, t in P.sl), 'reciprocals', sum(t[0] == 'rcp' for n, t in P.sl)); print(rows(P)[:2])
