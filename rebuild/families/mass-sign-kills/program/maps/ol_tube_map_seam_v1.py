"""The maps of the seam tips."""
import cmath
import random

def _sector(sec, s):
    return {'mX': (-1, s), 'pY': (s, 1), 'mY': (s, -1)}[sec]

def chart_seam(zone, typ, cls, side, sec=None):

    K = 0 if cls == 'mix1' else 2
    se = -1 if side == 'TP' else 1
    v4 = 5 if side == 'TP' else 3

    def f(X, p):
        if zone == 'M':
            q, T, V = p
            q2 = q * q
            q4 = q2 * q2
            q6 = q4 * q2
            q8 = q4 * q4
            q12 = q6 * q6
            R3 = 1 + q12 * T
            qpow = lambda k: {'q': k}
            qv6 = q6
            tt = ({'q': 6, 'two': -2}, v4 + 4 * q6 * V)
            uu = ({'q': 4, 'two': 1}, 1)
            U = [('q', q, '+'), ('two', 2, '+'), ('R3', R3, '+')]
            tval = q6 * (v4 + 4 * q6 * V) / 4
            E1 = {'c10': q8, 'c9p': q6, 'c11': q8}[typ]
            Yv = (q12 if typ != 'c9p' else q12 * q2 * q) * X[2]
            d12p, d23p = {'c10': (qpow(-2), qpow(-1)), 'c9p': (qpow(-1), qpow(-1)), 'c11': (qpow(-1), qpow(-2))}[typ]
            d13p = qpow(-6)
            a2p = qpow(2)
            E2r = q8 * X[1]
        else:
            rho, m, s = p
            Xs, Ys = _sector(sec, s)
            r2_, m2 = rho * rho, m * m
            r6 = r2_ * r2_ * r2_
            m6 = m2 * m2 * m2
            R3 = 1 + m6 * (r6 * r6) * Xs
            qv6 = m6 * r6
            tt = ({'m': 6, 'rho': 6, 'two': -4}, 4 * v4 + 5 * r6 * Ys)
            uu = ({'m': 4, 'rho': 4, 'two': 1}, 1)
            U = [('rho', rho, '+'), ('m', m, '+'), ('two', 2, '+'), ('R3', R3, '+')]
            tval = m6 * r6 * (4 * v4 + 5 * r6 * Ys) / 16
            m12, r8 = m6 * m6, r6 * r2_
            E1 = {'c10': m12 * r8, 'c9p': r6, 'c11': None}[typ]
            Yv = {'c10': m6 * r6 * r6, 'c9p': (m12 * m12) * (r6 * r6 * r2_ * rho), 'c11': m6 * r6 * r6}[typ] * X[2]
            d12p, d23p = {'c10': ({'m': -4, 'rho': -2}, {'m': -1, 'rho': -1}), 'c9p': ({'m': 2, 'rho': -1}, {'m': 2, 'rho': -1}),
                          'c11': ({'m': -1, 'rho': -1}, {'m': -4, 'rho': -2})}[typ]
            d13p = {'m': -6, 'rho': -6}
            a2p = {'m': 2, 'rho': 2}
            E2r = m12 * r8 * X[1]
        s0 = -1j if cls == 'mix1' else 1j
        A = s0 + qv6 * X[0]
        it = 1j * tval
        pl, mi = 1 + it, 1 - it
        ua = 2 * qv6 * A
        PP = pl + mi * ua if K == 0 else mi * (1 + ua)
        cc = mi if K == 0 else pl
        U = U + [('cc', cc, 'c')]
        d35 = ({'R3': -2, 'cc': -2}, -(PP * PP + cc * cc * Yv))
        if typ in ('c10', 'c9p'):
            e = (dict(a2p), se * A + E1 * X[1])
        else:

            U = U + [('PP', PP, 'c')]
            e = ({**a2p, 'R3': -1, 'cc': -1, 'PP': -1}, se * (E2r * R3 * cc * cc + A * (PP * PP + cc * cc * Yv)))
        own = [(dict(a2p), A), e, d35, (d12p, X[3]), (d13p, X[4]), (d23p, X[5])]
        return dict(U=U, u=uu, C=({'R3': 1}, 1), t=tt, own=own)
    f.K, f.cls = K, cls
    if zone == 'M':
        f.GG = ['0 < p0', '0 < 1 + p0 ^ 12 * p1']
    else:
        xs = {'mX': '(-1)', 'pY': 'p2', 'mY': 'p2'}[sec]
        f.GG = ['0 < p0', '0 < p1', '0 < 1 + p1 ^ 6 * p0 ^ 12 * %s' % xs]
    return f

def _val(T, ent):
    e, v = ent
    z = v
    for k, n in e.items():
        z = z * (T[k] ** n)
    return z

def _direct(zone, typ, cls, side, sec, X, p):
    se = -1 if side == 'TP' else 1
    vc = 5 / 4 if side == 'TP' else 3 / 4
    s0 = -1j if cls == 'mix1' else 1j
    if zone == 'M':
        q, T, V = p
        r2, r3, t = 2 * q ** 4, 1 + q ** 12 * T, q ** 6 * (vc + q ** 6 * V)
        a2 = q ** 2 * (s0 + q ** 6 * X[0])
        e = {'c10': se * a2 + q ** 10 * X[1], 'c9p': se * a2 + q ** 8 * X[1], 'c11': None}[typ]
        d12 = {'c10': X[3] / q ** 2, 'c9p': X[3] / q, 'c11': X[3] / q}[typ]
        d23 = {'c10': X[5] / q, 'c9p': X[5] / q, 'c11': X[5] / q ** 2}[typ]
        Y = (q ** 15 if typ == 'c9p' else q ** 12) * X[2]
        d13 = X[4] / q ** 6
        E2v = q ** 10 * X[1]
    else:
        rho, m, s = p
        Xs, Ys = _sector(sec, s)
        q = m * rho
        r2, r3, t = 2 * q ** 4, 1 + m ** 6 * rho ** 12 * Xs, m ** 6 * rho ** 6 * (vc + 5 / 16 * rho ** 6 * Ys)
        a2 = q ** 2 * (s0 + q ** 6 * X[0])
        e = {'c10': se * a2 + m ** 14 * rho ** 10 * X[1], 'c9p': se * a2 + m ** 2 * rho ** 8 * X[1], 'c11': None}[typ]
        d12 = {'c10': X[3] / (m ** 4 * rho ** 2), 'c9p': m ** 2 * X[3] / rho, 'c11': X[3] / (m * rho)}[typ]
        d23 = {'c10': X[5] / (m * rho), 'c9p': m ** 2 * X[5] / rho, 'c11': X[5] / (m ** 4 * rho ** 2)}[typ]
        Y = {'c10': m ** 6 * rho ** 12, 'c9p': m ** 24 * rho ** 15, 'c11': m ** 6 * rho ** 12}[typ] * X[2]
        d13 = X[4] / q ** 6
        E2v = m ** 14 * rho ** 10 * X[1]
    beta = (1 + 1j * t) / (1 - 1j * t)
    pp = beta + r2 * a2 if cls == 'mix1' else (1 + r2 * a2) / beta
    d35 = -(pp ** 2 + Y) / r3 ** 2
    if typ == 'c11':
        e = se * (E2v - r3 * a2 * d35) / pp
    return [a2, e, d35, d12, d13, d23], (r2, r3, t)

def selfcheck(n=40):
    random.seed(7)
    worst = 0.0
    for zone in ('M', 'A'):
        for typ in ('c10', 'c9p', 'c11'):
            for cls in ('mix1', 'mix3'):
                for side in ('TP', 'TM'):
                    for sec in ((None,) if zone == 'M' else ('mX', 'pY', 'mY')):
                        f = chart_seam(zone, typ, cls, side, sec)
                        for _ in range(n):
                            X = [complex(random.uniform(-2, 2), random.uniform(-2, 2)) for _ in range(6)]
                            p = (random.uniform(.05, .4), random.uniform(-20, 0), random.uniform(-6, 6)) if zone == 'M' else \
                                (random.uniform(.05, .8), random.uniform(.05, .6), random.uniform(-1, 1))
                            c = f(X, p)
                            T = {k: v for k, v, _ in c['U']}
                            got = [_val(T, ent) for ent in c['own']]
                            want, (r2, r3, t) = _direct(zone, typ, cls, side, sec, X, p)
                            for g, w_ in zip(got, want):
                                worst = max(worst, abs(g - w_) / max(1e-300, abs(w_)))
                            for g, w_ in ((_val(T, c['u']), r2), (_val(T, c['C']), r3), (_val(T, c['t']), t)):
                                worst = max(worst, abs(g - w_) / max(1e-300, abs(w_)))
    print('max relative error over all charts / points:', worst)
    return worst

if __name__ == '__main__':
    selfcheck()
