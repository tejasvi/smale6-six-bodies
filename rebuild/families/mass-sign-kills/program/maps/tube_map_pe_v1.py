"""Parameter maps of a family of charts: spec(name of a chart) returns the map or None."""
import os
import re
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fbm_tube_map_v1 import _pw, _fac, _add, _iv

SECS = 'ZARL'

def _neg(d):
    return {k: -v for k, v in d.items()}

def chart_pe(sec, E2):
    assert sec in SECS and len(E2) == 6
    Z = sec == 'Z'

    def f(X, p):
        p0, p1, p2 = p
        m = p0
        if Z:
            tau, al, xi = 1, p1, p2
        elif sec == 'A':
            tau, al, xi = p1, 1, p2
        else:
            tau, al, xi = p1, p2, (1 if sec == 'R' else -1)
        z = 1
        P = {'m': m}
        if not Z:
            P['tau'] = tau
        tu = (lambda n: {'tau': n} if (n and not Z) else {})

        def mt(a, b):
            return _add({'m': a} if a else {}, tu(b))

        r = _pw(m, 6)
        T6 = r * _pw(tau, 6) if not Z else r
        xp = 1 + r * xi if not isinstance(xi, int) else (1 + r if xi == 1 else 1 - r)
        t = xp * T6
        it = t * 1j
        c = 1 + it
        rT6 = r * T6
        Cv = 1 - rT6 if isinstance(al, int) else 1 - al * rT6
        e0, e1, e2_, e3, e4, e5 = E2

        Be, Bv = _fac([(-1j * z, {}), (X[0], {'m': 12, 'two': e0})], P)
        BEu = _add({'be': 1}, Be)
        nBE = _neg(BEu)

        t1 = (xp * X[0]) * (-2j * z)
        t2 = (-2 * xi) if isinstance(xi, int) else xi * -2
        n1e, n1v = _fac([(t1, {'m': 6, 'two': e0}), (t2, {}), (xp * -2j, mt(0, 6))], P)

        Qe, Qv = _fac([(c * Bv, Be), (n1v, _add(mt(12, 6), n1e))], P)
        QU = _add({'Qu': 1}, Qe)

        alc = c * Bv if isinstance(al, int) else (al * c) * Bv
        n2e, n2v = _fac([(n1v, n1e), (alc, Be)], P)

        He, Hv = _fac([(1, {}), (X[2], _add(mt(48, 24), {'two': e2_}))], P)
        HH = _add({'hh': 1}, He)
        nHH = _neg(HH)
        U = [('m', m, '+')] + ([('tau', tau, '+')] if not Z else []) + [('two', 2, '+'), ('C', Cv, '+'), ('qk', c, 'c'), ('be', Bv, 'c'),
                                                                        ('gg', X[1], 'c'), ('Qu', Qv, 'c'), ('hh', Hv, 'c')]
        ie = _add(mt(4, 2), {'gg': 1, 'two': e1}, QU, {'C': -1, 'qk': -1}, nBE, nBE, nHH)
        own = [(_add(mt(2, 2), nBE), 1),
               (ie, 1),
               (_add(QU, QU, {'qk': -2, 'C': -2}, nBE, nBE, nHH), -1),
               (_add(ie, {'two': e3}), X[3]),
               (_add(ie, mt(-16, -8), {'two': e5}), X[5]),
               (_add(ie, {'two': e4}), X[4])]
        ex = {}
        ex['PmC'] = (_add(mt(12, 6), n2e, nBE), n2v)
        W1e, W1v = _fac([((Cv * c) * (Bv * X[2]), _add(mt(36, 18), Be, {'two': e2_})), (n2v * -1, n2e)], P)
        ex['PpCh'] = (_add(QU, mt(12, 6), W1e, {'qk': -1, 'C': -1}, nBE, nBE, nHH), W1v)
        return dict(U=U, u=(_add({'two': 1}, mt(4, 4)), 1), C=({'C': 1}, 1), t=(mt(6, 6), xp), own=own, q=({'qk': 1}, 1), **ex)
    f.K, f.cls = 2, 'mix3'
    f.sec, f.E2 = sec, list(E2)
    if Z:
        f.GG = ['0 < p0', '0 < 1 - p1 * p0 ^ 12']
    elif sec == 'A':
        f.GG = ['0 < p0', '0 < p1', '0 < 1 - p0 ^ 12 * p1 ^ 6']
    else:
        f.GG = ['0 < p0', '0 < p1', '0 < 1 - p2 * p0 ^ 12 * p1 ^ 6']
    return f

def spec(chart):
    mm = re.search(r'(Mix1|Mx2|Mix2|Mix3)PE([ZARL])T((?:[pm]\d+){6})$', chart)
    if not mm or mm.group(1) != 'Mix3':
        return None
    return chart_pe(mm.group(2), _iv(mm.group(3)))

def _selfcheck(N=40):
    import random
    import numpy as np
    import importlib.util
    here = os.path.dirname(os.path.abspath(__file__))
    sp_ = importlib.util.spec_from_file_location('tconv', os.path.join(here, 'tipp_conv_v2_ro.py'))
    TC = importlib.util.module_from_spec(sp_)
    sp_.loader.exec_module(TC)
    names = ['ChartMC24Mix3PEATm1p0m1p0p0m2', 'ChartMC24Mix3PEATm1p0p4p0p0m2', 'ChartMC24Mix3PEATm1p0p5p0p0m2', 'ChartMC24Mix3PELTm1p1m1p0p0m3',
             'ChartMC24Mix3PELTm1p1p8p0p0m3', 'ChartMC24Mix3PELTm1p1p9p0p0m3', 'ChartMC24Mix3PERTm1p1m1p0p0m3', 'ChartMC24Mix3PERTm1p1p8p0p0m3',
             'ChartMC24Mix3PERTm1p1p9p0p0m3', 'ChartMC24Mix3PEZTp0p1m1p0p0m3', 'ChartMC24Mix3PEZTp0p1p9p0p0m3']
    rnd = random.Random(12)
    worst_all = 0
    for nm in names:
        f = spec(nm)
        assert f is not None and spec(nm.replace('Mix3', 'Mix1')) is None
        sec, E2 = f.sec, f.E2
        worst = 0
        for _ in range(N):
            if sec == 'Z':
                p = (rnd.uniform(.05, .4), rnd.uniform(0, 1), rnd.uniform(-1, 1))
            elif sec == 'A':
                p = (rnd.uniform(.05, .62), rnd.uniform(.05, 1), rnd.uniform(-1, 1))
            else:
                p = (rnd.uniform(.05, .64), rnd.uniform(.05, 1), rnd.uniform(0, 1))
            X = [complex(rnd.uniform(-1, 1), rnd.uniform(-1, 1)) for _ in range(6)]
            x = [X[j] * 2.0 ** E2[j] for j in range(6)]
            d = f(X, p)
            uv = {k: v for k, v, _ in d['U']}

            def ev(z):
                e, v = z
                w = complex(v)
                for k, n in e.items():
                    w *= complex(uv[k]) ** n
                return w
            pl = TC.plain_pe('mix3', sec, x, p)
            a2, e, d35, d12, d13, d23 = pl
            direct = [1 / a2, 1 / e, d35 / e, d12 / e, d23 / e, d13 / e]
            own = [ev(z) for z in d['own']]
            m_, tau_, al_, xi_ = {'Z': (p[0], 1., p[1], p[2]), 'A': (p[0], p[1], 1., p[2]), 'R': (p[0], p[1], p[2], 1.), 'L': (p[0], p[1], p[2], -1.)}[sec]
            q_ = m_ * tau_
            T6_ = q_ ** 6
            r_ = m_ ** 6
            u_d, C_d, t_d = 2 * q_ ** 4, 1 - r_ * al_ * T6_, (1 + r_ * xi_) * T6_
            u_m, C_m, t_m = ev(d['u']), ev(d['C']), ev(d['t'])
            P_k = (1 - 1j * t_m) * (1 + u_m * own[0])
            Cq = C_m * (1 + 1j * t_m)
            pmc, ppch = ev(d['PmC']), ev(d['PpCh'])
            rel = [abs(a - b) / max(abs(b), 1e-300) for a, b in zip(own, direct)]
            rel += [abs(u_m - u_d) / u_d, abs(C_m - C_d) / abs(C_d), abs(t_m - t_d) / abs(t_d)]
            rel += [abs(pmc - (P_k - Cq)) / abs(P_k), abs(ppch - (P_k + Cq * own[2])) / abs(P_k)]
            worst = max(worst, max(rel))
        worst_all = max(worst_all, worst)
        print('%-34s worst relative difference %.2e' % (nm, worst))
    print('ALL worst %.2e %s' % (worst_all, 'OK' if worst_all < 1e-9 else 'BAD'))
    return worst_all

if __name__ == '__main__':
    _selfcheck(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
