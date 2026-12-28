import sys; sys.dont_write_bytecode = True; sys.path[:0] = []
from p_prog_v1 import T, R, SG
from ord_prog_v1 import pre, NV
def suf0(T_):
    q = {n: R(T_, i) for i, n in T_.names.items()}; N = T_.nm; inv = lambda n, a: N(n, T_.inv(a)); u, C, ia2, id25, a2, cc, Ps, sd = (q[n] for n in ('u', 'C', 'ia2', 'id25', 'a2', 'cc', 'Ps', 'sd'))
    iu = inv('iu', u); d25 = inv('d25', id25); d35 = N('d35', q['Y2_'] * d25); D1 = N('D1', sd * (q['Y3_'] * d25)); D2 = N('D2', sd * (q['Y5_'] * d25)); D3 = N('D3', sd * (q['Y4_'] * d25)); cC = N('cC', cc * C); icC = inv('icC', cC); be = N('be', -(Ps * icC)); ib = inv('ib', be); i35 = inv('i35', d35)
    x2 = N('x2', ia2 * ia2); x3 = N('x3', ib * ib); h2 = N('h2', a2 * id25); h3_ = N('h3_', be * i35); y2 = N('y2', h2 * h2); y3 = N('y3', h3_ * h3_); Dy = N('Dy', y2 - y3); o2 = N('o2', 1 - x2); o3 = N('o3', 1 - x3); x23 = N('x23', x2 - x3)
    s1 = N('s1', D1 * D1); s2 = N('s2', D2 * D2); s3 = N('s3', D3 * D3); P1 = N('P1', s1 * D1); P2 = N('P2', s2 * D2); P3 = N('P3', s3 * D3); e3 = N('e3', d25 * d25 * d25); f12 = N('f12', P1 * o2); f13 = N('f13', P2 * o3); g23 = N('g23', P3 * x23); ex = N('ex', e3 * x2)
    f0 = N('f0', f12 + C * f13); N('dm', ex - x2); N('Nn', u * f12 - C * g23 + x2 * f0)
def suf1(T_):
    q_ = {n: R(T_, i) for i, n in T_.names.items()}; N = T_.nm; inv = lambda n, a: N(n, T_.inv(a)); u, C, a2, ia2, d25, d35, D1, D2, D3, be, ib, x2, x3, y2, y3, Dy, o2, o3, x23, s1, s2, s3, P1, P2, P3, e3, f12, f13, g23, ex, f0, q, p, iu = (q_[n] for n in 'u C a2 ia2 d25 d35 D1 D2 D3 be ib x2 x3 y2 y3 Dy o2 o3 x23 s1 s2 s3 P1 P2 P3 e3 f12 f13 g23 ex f0 dm Nn iu'.split())
    A2 = N('A2', 1 - y2); A3 = N('A3', 1 - y3); h3 = N('h3', d35 * d35 * d35); hx = N('hx', h3 * x3); a22 = N('a22', a2 * a2); be2 = N('be2', be * be); a23 = N('a23', a22 * a2); ix23 = N('ix23', s3 * Dy); iy23 = N('iy23', s3 * x23); q2 = N('q2', d25 * ia2); q3 = N('q3', d35 * ib); iy2 = N('iy2', q2 * q2); iy3 = N('iy3', q3 * q3)
    x_12 = N('x_12', -(C * (s1 * A2))); x_13 = N('x_13', s2 * A3); x_23 = N('x_23', (1 + C) * ix23); x_25 = N('x_25', C * a22); x_35 = N('x_35', -be2); b2 = N('b2', ex * iy2); b3 = N('b3', hx * iy3); Cb = N('Cb', C * b3); s1o = N('s1o', s1 * o2); s2o = N('s2o', s2 * o3); l12 = N('l12', f12 * s1o); l13 = N('l13', f13 * s2o); k33 = N('k33', C * (g23 * iy23)); Cl = N('Cl', C * l13)
    iMh = N('iMh', f0 * q + p); kph = N('kph', ix23 * (p * (ex - hx) - u * q * (f12 - f13))); R1 = N('R1', ex * x_25 + C * (hx * x_35)); r12 = N('r12', f12 * x_12); R2 = N('R2', r12 + C * (f13 * x_13)); R3h = N('R3h', u * q * r12 - p * (ex * x_25) - C * (3 * (q * (g23 * x_23)) + 2 * kph)); U0 = N('U0', u + b2 + Cb)
    k22h = N('k22h', q * (u * l12 + k33) + p * b2); n1h = N('n1h', q * (l12 * k33) + Cl * k22h); n2h = N('n2h', q * (R2 * k33) + Cl * R3h); n3h = N('n3h', R2 * k22h - l12 * R3h); n4h = N('n4h', p * (k33 - Cl * b2)); n5h = N('n5h', p * (R3h + q * (R2 * b2))); n6h = N('n6h', p * (k22h + q * (l12 * b2)))
    K = N('Kr', 3 * (q * (U0 * n1h + b2 * n4h) + Cb * n6h)); V5h = N('V5h', R1 * n1h + b2 * n2h + Cb * n3h); V5k = N('V5k', q * V5h); V2k = N('V2k', q * (U0 * n2h - R1 * n4h) + Cb * n5h); V3k = N('V3k', q * (U0 * n3h) - b2 * n5h - R1 * n6h)
    n23k = N('n23k', (V2k - V3k) * iy23); K12k = N('K12k', P1 * A2 * (3 * (x_12 * K) - V2k * s1o)); K13k = N('K13k', P2 * A3 * (3 * (x_13 * K) - V3k * s2o)); K23k = N('K23k', P3 * Dy * (3 * (x_23 * K) + n23k)); K25k = N('K25k', e3 * y2 * (3 * (x_25 * K) + (V2k - V5k) * iy2))
    Y1k = N('Y1k', K12k + C * K13k - p * V5h); Y2h = N('Y2h', q * (C * K23k - u * K12k) + p * K25k + 2 * (V2k * iMh)); Hh = N('Hh', q * Y1k - Y2h); YM = N('YM', P1 * (x2 - y2) + C * (P2 * (x3 - y3))); YQ = N('YQ', (p + (1 + u + C) * q) * YM + (u + y2 + C * y3) * iMh)
    iK = inv('iK', K); iiM = inv('iiM', iMh); W2 = N('W2', a23 * q_['sa2'] * (q_['T'] - q_['Ieps'])); iw = inv('iw', N('Om', q_['W1'] - W2)); com = N('com', Hh * iK * (iiM * iiM) * (x3 * iu * (iw * iw))); B1 = N('B1', p * YM * com); B2 = N('B2', YQ * com)
    for n in ('B1', 'B2', 'f0'): T_.out(n, B1 if n == 'B1' else B2 if n == 'B2' else f0)
    return T_
def build(cls, sd):
    t = T(); n0 = pre(t, cls, sd); suf0(t); t.n1 = len(t.ins); suf1(t); return t, n0
def build_phase(cls, sd, kind):

    t = T(); n0 = pre(t, cls, sd); suf0(t); q = {n: R(t, i) for i, n in t.names.items()}; a, b = ('dm', 'Nn') if kind == 1 else ('Nn', 'dm'); i = t.nm('iq', t.inv(q[a])); r = t.nm('rat', q[b] * i); t.out('rat', r); return t, n0
if __name__ == '__main__':
    B = {(c, s): build(c, s) for c in SG for s in (1, -1)}; t1, n0 = B['mix1', 1]; assert all(t.ins[n0:] == t1.ins[n0:] and n == n0 and t.n1 == t1.n1 for t, n in B.values()); from collections import Counter; print('instructions', len(t1.ins), 'pre', n0, 'front to', t1.n1, dict(Counter(i[0] for i in t1.ins)), 'names', len(t1.names), 'outputs', t1.outs)
