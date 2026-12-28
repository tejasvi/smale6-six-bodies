import sys; sys.dont_write_bytecode = True; sys.path[:0] = []
from p_prog_v1 import T, R, SG
NV = 9
def pre(T_, cls, sd):
    N = T_.nm; v = [T_.var(i) for i in range(NV)]
    for i, n in enumerate(('u', 'C', 't', 'ia2', 'id25', 'Y2_', 'Y3_', 'Y4_', 'Y5_')): N(n, v[i])
    def own(n, k): T_.ins.append(k); T_.names[len(T_.ins) - 1] = n; T_.order.append(n); return R(T_, len(T_.ins) - 1)
    sa2, sa3, eps, eps3, sg = SG[cls]; u = v[0]; a2 = N('a2', T_.inv(v[3])); it = v[2] * 1j; pl, mi = it + 1, 1 - it; r = u * pl, u * mi, a2 * pl, a2 * mi, u + a2, (u + a2) * mi
    own('cc', ('kmul', (pl if cls == 'mix3' else mi).i, 1, 0)); zero = T_.cst(0); own('Ps', ('add', {'mix1': r[0], 'mix2': r[1], 'mix3': r[5]}[cls].i, {'mix1': r[3], 'mix2': r[2], 'mix3': zero}[cls].i))
    T0 = own('T', ('kmul', v[2].i, sg, 0)); I_ = T_.cst(1j); own('W1', ('sub', T0.i, I_.i)); own('sa2', ('cst', sa2, 0)); own('sa3', ('cst', sa3, 0)); own('Ieps', ('cst', 0, eps)); own('Ieps3', ('cst', 0, eps3)); own('sd', ('cst', sd, 0)); T_.memo = {k: i for k, i in T_.memo.items() if i in T_.names}; return len(T_.ins)
def suf(T_):
    q = {n: R(T_, i) for i, n in T_.names.items()}; N = T_.nm; inv = lambda n, a: N(n, T_.inv(a)); u, C, ia2, id25, a2, cc, Ps, sd = (q[n] for n in ('u', 'C', 'ia2', 'id25', 'a2', 'cc', 'Ps', 'sd'))
    iu = inv('iu', u); d25 = inv('d25', id25); d35 = N('d35', q['Y2_'] * d25); D1 = N('D1', sd * (q['Y3_'] * d25)); D2 = N('D2', sd * (q['Y5_'] * d25)); D3 = N('D3', sd * (q['Y4_'] * d25)); cC = N('cC', cc * C); icC = inv('icC', cC); be = N('be', -(Ps * icC)); ib = inv('ib', be); i35 = inv('i35', d35)
    a22 = N('a22', a2 * a2); be2 = N('be2', be * be); a23 = N('a23', a22 * a2); be3 = N('be3', be2 * be); x2 = N('x2', ia2 * ia2); x3 = N('x3', ib * ib); h2 = N('h2', a2 * id25); h3_ = N('h3_', be * i35); y2 = N('y2', h2 * h2); y3 = N('y3', h3_ * h3_); o2 = N('o2', 1 - x2); o3 = N('o3', 1 - x3); x23 = N('x23', x2 - x3); A2 = N('A2', 1 - y2); A3 = N('A3', 1 - y3)
    s1 = N('s1', D1 * D1); s2 = N('s2', D2 * D2); s3 = N('s3', D3 * D3); P1 = N('P1', s1 * D1); P2 = N('P2', s2 * D2); P3 = N('P3', s3 * D3); e3 = N('e3', d25 * d25 * d25); h3 = N('h3', d35 * d35 * d35); f12 = N('f12', P1 * o2); f13 = N('f13', P2 * o3); g23 = N('g23', P3 * x23); ex = N('ex', e3 * x2); hx = N('hx', h3 * x3); Dy = N('Dy', y2 - y3)
    f0 = N('f0', f12 + C * f13); im = inv('im', N('dm', ex - x2)); m = N('m', (u * f12 - C * g23 + x2 * f0) * im); iM = N('iM', f0 + m); M2 = inv('M2', iM)
    ix23 = N('ix23', s3 * Dy); iy23 = N('iy23', s3 * x23); kp = N('kp', ix23 * (m * (ex - hx) - u * (f12 - f13))); x_12 = N('x_12', -(C * (s1 * A2))); x_13 = N('x_13', s2 * A3); x_23 = N('x_23', (1 + C) * ix23); x_25 = N('x_25', C * a22); x_35 = N('x_35', -be2)
    q2 = N('q2', d25 * ia2); q3 = N('q3', d35 * ib); iy2 = N('iy2', q2 * q2); iy3 = N('iy3', q3 * q3); b2 = N('b2', ex * iy2); b3 = N('b3', hx * iy3); l12 = N('l12', f12 * (s1 * o2)); l13 = N('l13', f13 * (s2 * o3)); l23 = N('l23', g23 * iy23); k22 = N('k22', u * l12 + C * l23 + m * b2); k33 = N('k33', C * l23)
    K3 = N('K3', (u + b2 + C * b3) * (l12 * k33 + C * l13 * k22) + b2 * (m * k33 - m * b2 * (C * l13)) + C * b3 * (m * k22 + l12 * (m * b2))); w63 = inv('w63', N('K33', K3 * 3))
    R1 = N('R1', ex * x_25 + C * (hx * x_35)); R2 = N('R2', f12 * x_12 + C * (f13 * x_13)); R3 = N('R3', u * (f12 * x_12) - m * (ex * x_25) - C * (g23 * x_23 * 3 + kp * 2)); U0 = N('U0', u + b2 + C * b3); Cl = N('Cl', C * l13); Cb = N('Cb', C * b3); mb = N('mb', m * b2)
    n1 = N('n1', l12 * k33 + Cl * k22); n2 = N('n2', R2 * k33 + Cl * R3); n3 = N('n3', R2 * k22 - l12 * R3); n4 = N('n4', m * k33 - Cl * mb); n5 = N('n5', m * R3 + R2 * mb); n6 = N('n6', m * k22 + l12 * mb)
    V5 = N('V5', (R1 * n1 + b2 * n2 + Cb * n3) * w63); v2 = N('v2', (U0 * n2 - R1 * n4 + Cb * n5) * w63); v3 = N('v3', (U0 * n3 - b2 * n5 - R1 * n6) * w63)
    n_23 = N('n_23', (v2 - v3) * iy23); e23 = N('e23', n_23 + x_23); n_12 = N('n_12', -(v2 * (s1 * o2))); n_13 = N('n_13', -(v3 * (s2 * o3))); n_25 = N('n_25', (v2 - V5) * iy2); n_35 = N('n_35', (v3 - V5) * iy3)
    K12 = N('K12', P1 * A2 * (3 * x_12 + n_12)); K13 = N('K13', P2 * A3 * (3 * x_13 + n_13)); K23 = N('K23', P3 * Dy * (2 * x_23 + e23)); K25 = N('K25', e3 * y2 * (3 * x_25 + n_25)); Y1z = N('Y1z', K12 + C * K13 - m * V5); Y2z = N('Y2z', C * K23 - u * K12 + m * K25 + 2 * (v2 * iM)); H = N('H', Y1z - Y2z); w4 = inv('w4', H)
    T0, W1 = q['T'], q['W1']; W2 = N('W2', a23 * q['sa2'] * (T0 - q['Ieps'])); W3 = N('W3', -(be3 * q['sa3']) * (T0 - q['Ieps3'])); Om = N('Om', W1 - W2); iw = inv('iw', Om); s = N('s', Om * w4); c2 = N('c2', W2 - s * Y2z); sig = N('sig', s * iM); cub = lambda n, x, y: N(n, (x + y) * (5 * (x * x) - 2 * (x * y) + 5 * (y * y)))
    c12 = cub('c12', x_12, n_12); c13 = cub('c13', x_13, n_13); c23 = N('c23', e23 * (5 * (x_23 * x_23) - 2 * (x_23 * n_23) + 5 * (n_23 * n_23))); c25 = cub('c25', x_25, n_25); c35 = cub('c35', x_35, n_35); V53 = N('V53', V5 * V5 * V5)
    TT = N('TT', u * (D1 * c12 + C * (D2 * c13) - 5 * (m * V53)) + C * (D3 * c23) + m * (d25 * c25 + C * (d35 * c35))); PY = N('PY', P1 * A2 + C * (P2 * A3) + m); Y = N('Y', M2 * PY - 1); Xi = N('Xi', x3 * (iM * iu * w4) * (3 * (C * (C * (W2 * a22) + W3 * be2)) - s * TT))
    A = N('A', m * (12 * (Y * Xi) + 24 * (sig * V5) + 12 * c2)); iA = inv('iA', A); Yq = N('Yq', m * Y + u * (Y + 1) + (Y + y2) + C * (Y + y3)); BB = N('BB', 12 * (Yq * Xi) + 24 * (sig * (m * V5 + v2 + C * v3)) + 12 * ((1 + u + C + m) * c2) - 4 * (u * W1 + W2 + C * W3))
    for n in ('iA', 'BB', 'u', 'iu', 'C', 'a2', 'be', 'x3', 'm', 'M2', 'PY', 'Y', 'Yq', 'H', 'iw', 'iM', 'A2', 'A3'): T_.out(n, q[n] if n in q else locals()[n])
    return T_
def build(cls, sd): t = T(); n0 = pre(t, cls, sd); suf(t); return t, n0
if __name__ == '__main__':
    B = {(c, s): build(c, s) for c in SG for s in (1, -1)}; print({k: (len(t.ins), n0, len(t.names)) for k, (t, n0) in B.items()}); t1, n0 = B['mix1', 1]; assert all(t.ins[n0:] == t1.ins[n0:] and n == n0 for t, n in B.values()); from collections import Counter; print(Counter(i[0] for i in t1.ins))
