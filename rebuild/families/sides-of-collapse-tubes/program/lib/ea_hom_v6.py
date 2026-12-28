import sys, os, math; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import ea_ceb_v1 as CE
from p_prog_v1 import T, R, SG
DEG = dict(M1=1, M2=1, M3=1, mu5=1, tm5=1, M23=2, g2=1, g3=1, k5=1, g2e=1, g3f=1, M1P1=1, M2P1=1, M3P2=1, M3P3=1, l3=1, l1=1, Q=2, K=3, b1=2, b2=2, b3=2, Ml2=1, Ml3=1, Ml4=1, me=1, c1=3, c2_=3, m12=2, m13=2, c3=3, V5k=4, v2k=4, v3k=4, m5Vk=5, Y1k=5, Y2k=5, Hk=5, x_2=1, x_3=1, e_2k=4, e_3k=4, k2=1, k3=1, V52k=8, S1k=13, S2k=10, S3k=7, S4=4, kp5=1, K2=6, TTk=14, Y1=1, G0=3, KH=8, S5=5, c2n=5, M12=2, X=14, X3=14, C3=0, An=14, d=-1)
def build(cls, A=1, B=1):
    T_ = T(); v = [T_.var(i) for i in range(9)]; N = T_.nm; inv = lambda n, a: N(n, T_.inv(a)); q = {n: N(n, v[i]) for i, n in enumerate(CE.VARS)}; u, C, t, a2, E_, F, D1, D2, D3 = (q[n] for n in CE.VARS)
    def own(n, k): T_.ins.append(k); T_.names[len(T_.ins) - 1] = n; T_.order.append(n); return R(T_, len(T_.ins) - 1)
    sa2, sa3, eps, eps3, sg = SG[cls]; it = v[2] * 1j; pl, mi = it + 1, 1 - it; r = u * pl, u * mi, a2 * pl, a2 * mi, u + a2, (u + a2) * mi; cc = own('cc', ('kmul', (pl if cls == 'mix3' else mi).i, 1, 0)); zero = T_.cst(0)
    Ps = own('Ps', ('add', {'mix1': r[0], 'mix2': r[1], 'mix3': r[5]}[cls].i, {'mix1': r[3], 'mix2': r[2], 'mix3': zero}[cls].i)); T0 = own('T', ('kmul', v[2].i, sg, 0)); I_ = T_.cst(1j); W1 = own('W1', ('sub', T0.i, I_.i)); s2_, s3_, Ie, Ie3 = own('sa2', ('cst', sa2, 0)), own('sa3', ('cst', sa3, 0)), own('Ieps', ('cst', 0, eps)), own('Ieps3', ('cst', 0, eps3))
    T_.memo = {k: i for k, i in T_.memo.items() if i in T_.names}; T_.n0 = len(T_.ins)

    cC = N('cC', cc * C); w1 = inv('w1', N('m1', a2 * Ps * cC)); rc = N('rc', w1 * (a2 * Ps)); tE = N('tE', t * E_); tF = N('tF', t * F); ep = N('ep', 1 + tE); ph = N('ph', 1 + tF); a22 = N('a22', a2 * a2); be = N('be', -(Ps * rc)); ra = N('ra', -(w1 * (be * (cC * cC)))); be2 = N('be2', be * be); x2 = N('x2', ra * ra)
    ep2 = N('ep2', ep * ep); ph2 = N('ph2', ph * ph); ep3 = N('ep3', ep2 * ep); ph3 = N('ph3', ph2 * ph); a23 = N('a23', a22 * a2); be3 = N('be3', be2 * be); e3 = N('e3', a23 * ep3); h3 = N('h3', be3 * ph3); s1, s2, s3 = N('s1', D1 * D1), N('s2', D2 * D2), N('s3', D3 * D3); P1, P2, P3 = N('P1', s1 * D1), N('P2', s2 * D2), N('P3', s3 * D3)
    e2t = N('e2t', E_ * (2 + tE)); f2t = N('f2t', F * (2 + tF)); h3m = N('h3m', h3 - 1); gg = N('gg', e2t + f2t + t * e2t * f2t); N5t = N('N5t', -(P1 * (x2 * gg - f2t) + x2 * P2 * (e2t * be2 - gg) + P3 * (f2t - e2t * x2 * be2))); T_.n1 = len(T_.ins)

    w2 = inv('w2', N('m2', ep * ph)); iep = N('iep', w2 * ph); iph = N('iph', w2 * ep); ie = N('ie', iep * iep); ip = N('ip', iph * iph); rp = N('rp', w1 * (a2 * cC)); ib = N('ib', -(cC * rp)); x3 = N('x3', ib * ib); A2 = N('A2', e2t * ie); A3 = N('A3', f2t * ip); A23 = N('A23', A2 - A3); n1 = N('n1', e3 - h3); e3m = N('e3m', e3 - 1); n2 = N('n2', h3m * a22); n3 = N('n3', -(e3m * be2)); o2 = N('o2', 1 - x2); o3 = N('o3', 1 - x3); x32 = N('x32', x3 - x2)
    v42 = N('v42', n3 * P2 * o3 + n2 * P1 * o2); v53 = N('v53', -(P1 * n1 * o2) - n3 * P3 * x32); Vd = N('Vd', x2 * e3 * v42 - v53); ih = inv('ih', h3m); w3 = inv('w3', e3m)
    cA = own('cA', ('cst', A, 0)); iA = inv('iA', cA); M2 = own('M2', ('kmul', iA.i, B, 0)); C3 = N('C3', -((u + x2) * be2)); M1 = N('M1', u * M2); M3 = N('M3', C3 * M2); mu5 = N('mu5', -(N5t * ih * M2)); d = N('d', Vd * (ih * w3) * M2); T_.n2 = len(T_.ins)
    tm5 = N('tm5', t * mu5); M23 = N('M23', M2 * M3); g2 = N('g2', M2 * a2 * ep3); g3 = N('g3', M3 * be * ph3); k5 = N('k5', g2 * e2t + g3 * f2t); l12 = N('l12', P1 * s1 * (o2 * o2)); l13 = N('l13', P2 * s2 * (o3 * o3)); l23 = N('l23', P3 * s3 * (x32 * x32)); g2e = N('g2e', g2 * ep2); g3f = N('g3f', g3 * ph2)
    M1P1, M2P1, M3P2, M3P3 = N('M1P1', M1 * P1), N('M2P1', M2 * P1), N('M3P2', M3 * P2), N('M3P3', M3 * P3); e5 = N('e5', a2 * (ep3 * ep2)); tt = N('tt', t * t); l3 = N('l3', M3 * l23 + t * (t * (mu5 * e5))); l1 = N('l1', M1 * l12 + l3)
    Q = N('Q', M3 * (l12 * (M2 * l23 + M1 * l13) + l13 * l3)); K = N('K', 3 * (k5 * Q + t * (mu5 * (g2e * (M3 * (l23 - l13 * e5)) + g3f * (l1 + M2 * (l12 * e5))))))
    b1 = N('b1', M23 * n1); b2 = N('b2', -(M23 * (P2 - P1))); b3 = N('b3', -(M3 * (M1P1 + (M2 + M3) * P3 + tm5 * e3 + d * 2))); Ml2, Ml3, Ml4, me = N('Ml2', M2 * l12), N('Ml3', M3 * l13), N('Ml4', M3 * l23), N('me', mu5 * e5)
    c1 = N('c1', Ml3 * b3 - b2 * Ml4); c2_ = N('c2_', b2 * l1 + Ml2 * b3); m12 = N('m12', mu5 * Ml4 - Ml3 * me); m13 = N('m13', -(mu5 * l1) - Ml2 * me); c3 = N('c3', me * b2 - mu5 * b3)
    V5 = N('V5k', b1 * Q + t * (g2e * c1 - g3f * c2_)); v2 = N('v2k', k5 * c1 - b1 * m12 - t * g3f * c3); v3 = N('v3k', t * g2e * c3 - k5 * c2_ + b1 * m13)
    a12 = N('a12', P1 * s1 * (A2 * A2)); a13 = N('a13', P2 * s2 * (A3 * A3)); a23_ = N('a23_', P3 * s3 * (A23 * A23)); m5V = N('m5Vk', mu5 * V5); Y1k = N('Y1k', -m5V + t * (K * (M23 * (a13 - a12)) * 3 - M2P1 * v2 - M3P2 * v3))
    Y2k = N('Y2k', -(e3 * m5V) + t * (K * (M1 * (M3 * a12)) * 3 + M1P1 * v2 + M3P3 * (v2 - v3) + K * (M3 * ((M2 + M3) * a23_)) * 3 + mu5 * (e3 * (K * (M3 * (ie * a22)) * 3 + t * v2)) + d * v2 * 2)); Hk = N('Hk', Y1k - Y2k)
    W2 = N('W2', a23 * s2_ * (T0 - Ie)); W3 = N('W3', -(be3 * s3_) * (T0 - Ie3)); Om = N('Om', W1 - W2); x_2 = N('x_2', M3 * a22); x_3 = N('x_3', -(M2 * be2)); e_2 = N('e_2k', (V5 - tt * v2) * ep2); e_3 = N('e_3k', (V5 - tt * v3) * ph2); k2 = N('k2', M2 * a2 * ep); k3 = N('k3', M3 * be * ph)
    V52 = N('V52k', V5 * V5); cu = lambda w: w * (V52 * 3 - V5 * (tt * w) * 3 + tt * tt * (w * w)); S1 = N('S1k', k2 * (ep2 * ep2) * (ep2 * cu(v2)) + k3 * (ph2 * ph2) * (ph2 * cu(v3))); S2 = N('S2k', k2 * (x_2 * (e_2 * e_2)) + k3 * (x_3 * (e_3 * e_3))); S3 = N('S3k', k2 * (x_2 * x_2 * e_2) + k3 * (x_3 * x_3 * e_3)); S4 = N('S4', k2 * (x_2 * x_2 * x_2) + k3 * (x_3 * x_3 * x_3))
    def cub(n, xi, up): xi = N('x' + n, xi); up = N('u' + n, up); return N('c' + n, (xi + up) * (xi * xi * 5 - xi * up * 2 + up * up * 5))
    p12 = N('p12k', M1 * M2 * D1 * cub('12', -(K * (M3 * (s1 * A2))), -(v2 * (s1 * o2)))); p13 = N('p13k', M1 * M3 * D2 * cub('13', K * (M2 * (s2 * A3)), -(v3 * (s2 * o3)))); p23 = N('p23k', M23 * D3 * cub('23', -(K * ((M2 + M3) * (s3 * A23))), -((v2 - v3) * (s3 * x32))))
    kp5 = N('kp5', g2 * (e2t * (2 + t * e2t)) + g3 * (f2t * (2 + t * f2t))); K2 = N('K2', K * K); TT = N('TTk', mu5 * ((V5 * V52 * kp5 - t * S1) * -5 + K * S2 * 3 - t * (K2 * S3) * 3 + tt * (K2 * K * S4) * 5) + tt * (p12 + p13 + p23)); m5 = N('m5', M1 * M2); Y1 = N('Y1', tm5 + t * (M2P1 * A2 + M3P2 * A3) - d)
    G0 = N('G0', 3 * (t * (M23 * (M3 * W2 * a22 + M2 * W3 * be2)))); KH = N('KH', K * Hk); X3 = N('X3', x3 * (G0 * (K * KH) - Om * TT)); c2n = N('c2n', W1 * Hk - Om * Y1k); S5 = N('S5', Om * (V5 * d) * 2 + t * c2n); An = N('An', mu5 * (Y1 * X3 + m5 * (S5 * KH)))
    sM = N('sM', M1 + M2 + M3); YM = N('YMh', sM * Y1 + d * (M1 + M2 * ie + M3 * ip)); mY = N('mY', mu5 * Y1)
    P1h = N('P1h', X3 * YM * 12 + m5 * (KH * (t * (sM * c2n) * 12 + tt * (d * (Om * (M2 * v2 + M3 * v3))) * 24 - t * (Hk * (M1 * W1 + M2 * W2 + M3 * W3)) * 4))); return T_
PRG = {}
def prg(cls, A=1, B=1):
    if (cls, A, B) not in PRG:
        if len(PRG) > 200: PRG.clear()
        PRG[cls, A, B] = build(cls, A, B)
    return PRG[cls, A, B]
UP = ('M1', 'M2', 'M3', 'mu5', 'a2', 'be', 'x3', 'ie', 'ip', 'A2', 'A3', 'M2P1', 'M3P2', 'Y1', 'Om', 'V5k', 'v2k', 'v3k', 'c2n', 'X3', 'W1', 'W2', 'W3', 'Hk', 'K', 'd', 'm5', 'An', 'YMh', 'mY', 'P1h'); LO = ('Hk', 'K', 'Om', 'An', 'm5', 'mY')
def degs(pr):

    nm = {n: i for i, n in pr.names.items()}; k = []
    for i, t in enumerate(pr.ins):
        o = t[0]
        if i == nm['M2']: k.append(1)
        elif o in ('var', 'cst'): k.append(0)
        elif o in ('neg', 'kmul'): k.append(k[t[1]])
        elif o == 'inv': assert k[t[1]] == 0; k.append(0)
        elif o == 'mul': k.append(k[t[1]] + k[t[2]])
        else: assert k[t[1]] == k[t[2]], (i, t, pr.names.get(i)); k.append(k[t[1]])
    return k
DGS = {}
def unit(cls, fl, top=57., cap=20):

    pr = prg(cls); k = DGS.get(cls)
    if k is None: k = DGS[cls] = degs(pr)
    m = [0.] * len(fl); g = 1e9
    for i, f in enumerate(fl): m[i] = math.log2(max(f.mag(), 1e-300))
    for t in pr.ins:
        if t[0] == 'mul' and k[t[1]] + k[t[2]] > 0: g = min(g, (top - m[t[1]] - m[t[2]]) / (k[t[1]] + k[t[2]]))
    g = min(cap, math.floor(g)); return g, (1, 1 << g) if g >= 0 else (1 << -g, 1)
def numbers(U, L, tH):

    D = U['d']; ki = 1 / (D * L['m5'] * L['K'] * L['Hk'] ** 2); N = dict(tH=tH, th=tH ** (1 / 3) * 1.0000001, tau=math.sqrt(tH) * 1.0000001, m=12 * L['An'] / (28 * D * U['m5'] * U['K'] * U['Hk'] ** 2), Om=L['Om'], OmU=U['Om'], N21=U['M2P1'] / D, N32=U['M3P2'] / D,
             y28=12 * U['An'] * ki, p1=U['P1h'] * ki, mYU=U['mY'] / D ** 2, mYL=L['mY'] / D ** 2, YM=U['YMh'] / D ** 2, H=U['Hk'] / (D ** 2 * L['K']), HL=L['Hk'] / (D ** 2 * U['K']), x3L=1 / U['be'] ** 2, w5=D ** 2 / L['m5'], w5L=D ** 2 / U['m5'])
    for n in ('M1', 'M2', 'M3', 'mu5'): N[n] = U[n] / D
    for n in ('a2', 'be', 'x3', 'A2', 'A3'): N[n] = U[n]
    return N
def window2(N):

    th, tH, tau = N['th'], N['tH'], N['tau']; W, q = 1 + th ** 2, 1 - th ** 4; Md = N['M1'] + N['M2'] * N['a2'] ** 3 + N['M3'] * N['be'] ** 3; Mx = N['M1'] + N['M2'] * N['a2'] + N['M3'] * N['be']; Ky = N['mYU'] + tau * N['YM']
    X1 = tH * (2 * th ** 4 + 3 * th ** 2 + 1) + th ** 4 + 3 * th ** 2 + 2; L3 = q ** 2 * (q ** 2 * 28 * N['m'] - tH * (N['y28'] + tau * N['p1'])) - tH * 4 * W ** 2 * tau ** 3 * Md * X1; K2 = 12 * N['mu5'] * W ** 5 * Md * (th ** 5 + 1)
    Kb = (th ** 4 + 1) * ((W ** 3 + tH) * N['mYU'] + tH * tau * N['YM']) * N['x3'] * N['w5'] * N['H'] / (q * N['Om'] ** 2); Ke = N['mu5'] + N['N21'] * N['A2'] + N['N32'] * N['A3']
    K10 = 12 * W ** 4 * (tH * W * Mx * Ke + (N['M2'] * N['a2'] * N['A2'] + N['M3'] * N['be'] * N['A3']) * (tH * th ** 2 + 1)); K00 = 12 * W ** 4 * Ky * Mx; KL = q * ((q ** 2 - tH) * N['mYL'] - tH * tau * N['YM']) * N['x3L'] * N['w5L'] * N['HL'] / (W ** 2 * N['OmU'] ** 2)
    if L3 <= 0: return None, 'L3 %.2g' % (L3 / (28 * N['m']))
    if KL <= 0: return None, 'KbL %.2g' % (tH * tau * N['YM'] / N['mYL'])
    f = lambda r: tau ** 3 * K2 / r + Kb * K10 / r ** 2 + Kb * K00 / r ** 3 - L3; g = lambda r: tau ** 9 * (W * tH ** 2 * r ** 4 + tH * N['mu5'] * W ** 3 * r ** 3) - KL ** 3
    def root(h, inc):
        lo, hi = -80., 80.
        for _ in range(120):
            m = (lo + hi) / 2
            if (h(10 ** m) > 0) == inc: hi = m
            else: lo = m
        return lo if inc else hi
    a, b = root(f, False), root(g, True); return b - a, (a, b)
def fcone(TT, fl=None):

    import ea_side_v1 as E, ea_half_v1 as EH
    from ea_side_v1 import ONE
    A, ef, ee = TT.envs(); pr = prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    try: fl = fl or E.frun(A, pr.ins, ef)
    except AssertionError as e: return None, str(e)[:44]
    U = {n: fl[nm[n]].mag() for n in UP}; L = {}
    for n in LO:
        v, ph = EH.best(fl[nm[n]])
        if v <= 0: return None, 'low %s %.2g' % (n, v / max(abs(fl[nm[n]].c0()), 1e-300))
        L[n] = v
    w, ab = window2(numbers(U, L, (TT.box[4] + TT.box[5]) / ONE))
    return (None, ab) if w is None else (w, None) if w >= .02 else (None, 'window %.2f' % w)
def fphase(TT, sd):
    import ea_side_v1 as E, ea_half_v1 as EH
    A, ef, ee = TT.envs(); pr = prg(TT.cls); nm = {n: i for i, n in pr.names.items()}
    try: fl = E.frun(A, pr.ins[:pr.n1], ef)
    except AssertionError as e: return -1.
    a, b = nm['h3m'], nm['N5t']; return EH.best2(fl[a], fl[b] if sd else -fl[b])[0]
if __name__ == '__main__':
    T_ = build('mix1'); print(len(T_.ins), 'front', T_.n1, 'old front', T_.n2)
