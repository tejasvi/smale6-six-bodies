exec(compile(open(__import__('near_home').TWIN + 'ns_label_v2g.py').read(), 'ns_label_v2', 'exec'))
XG = TT.XG

def sqform(x):

    return [complex(p, q) / TT.Dn for p, q in zip(x.a, x.b)]

def cbrt2(F):
    e, g = F.x.e, F.x.g
    if any(k % 3 for k in e): raise EN.Fail('theta^3 exponents %s' % (e,))
    a = [x / TT.Dn for x in g.a]
    if a[0] == 0: raise EN.Fail('theta^3 centre 0')
    big = sum(abs(x) for x in a[1:]) / abs(a[0]) + g.r / TT.Dn / abs(a[0])
    if big >= .9: raise EN.Fail('theta^3 radius %.2f' % big)
    tc = math.copysign(abs(a[0]) ** (1 / 3), a[0]); x = [tc] + [0.0] * 9
    for i in (1, 2, 3): x[i] = a[i] / (3 * tc * tc)
    for n, (i, j) in zip((4, 5, 6, 7, 8, 9), ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))): x[n] = (a[n] - 3 * tc * x[i] * x[j] * (1 if i == j else 2)) / (3 * tc * tc)
    S = XG.GQ(0, [round(z * TT.Dn) for z in x], [0] * 10, 0); S2 = XG.mul(S, S); d = XG.addE(XG.mul(S2, S), XG.neg(XG.GQ(0, list(g.a), [0] * 10, g.r))); u = XG.uQ(d); l = XG.lQ(S)

    if l <= 0: raise EN.Fail('theta root')
    r = u / (Fr(3, 4) * l * l); return M(MQ(tuple(v // 3 for v in e), XG.GQ(0, list(S.a), [0] * 10, math.ceil(r * TT.Dn) + 1))), big

def alpha2(th, ze, sa):
    zf = W(1) if ze == 1 else M(MQ((0, 0, 0), TT.gq(ze, 1e-17))); X = th * th; Y = (W(1) + X) * (zf + X); g = Y.x.g
    if tuple(Y.x.e) != (0, 0, 0): raise EN.Fail('alpha exponents %s' % (Y.x.e,))
    d = sqform(g); x0 = cmath.sqrt(d[0]); c = cmath.sqrt(ze); x0 = x0 if abs(x0 - c) < abs(x0 + c) else -x0; x = [x0] + [0] * 9
    for i in (1, 2, 3): x[i] = d[i] / (2 * x0)
    for n, (i, j) in zip((4, 5, 6, 7, 8, 9), ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))): x[n] = (d[n] - x[i] * x[j] * (1 if i == j else 2)) / (2 * x0)
    S = XG.GQ(0, [round(z.real * TT.Dn) for z in x], [round(z.imag * TT.Dn) for z in x], 0); l = XG.lQ(S); u = XG.uQ(XG.addE(XG.mul(S, S), XG.neg(g)))
    if l <= 0: raise EN.Fail('alpha root')
    r = math.ceil(u / l * TT.Dn) + 1; return inv(th) * M(MQ((0, 0, 0), XG.GQ(0, [sa * v for v in S.a], [sa * v for v in S.b], r)))

TT.cbrt_form, TT.alpha = cbrt2, alpha2
