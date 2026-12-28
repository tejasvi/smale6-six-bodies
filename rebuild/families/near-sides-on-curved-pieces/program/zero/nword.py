import cmath, math
from fractions import Fraction as _F
_D60 = 1 << 60
def reU_(g, qr, qi):
    a, b = g['a'], g['b']; return qr * int(a[0]) - qi * int(b[0]) + sum(abs(qr * int(x) - qi * int(y)) for x, y in zip(a[1:10], b[1:10])) + (abs(qr) + abs(qi)) * int(g['r'])
def reA_(g, qr, qi): return max(reU_(g, qr, qi), reU_(g, -qr, -qi))
def cub_(d): a, b = d; return a * a * a - 3 * a * b * b, 3 * a * a * b - b * b * b
def chkN1(E, b, V3, V4, X, d):
    p = -reU_(b['g'], -d[0], -d[1]); q = reA_(b['g'], -d[1], d[0])
    if p <= 0 or 3 * q * q >= p * p: return False, 0.
    d3 = cub_(d); L = [MI.mul(MI.mo(V3, _F(reA_(V3['g'], *d3), _D60)), MI.mpow(X, 3)), MI.mul(MI.mo(V4, _F(reA_(V4['g'], *d3), _D60)), MI.mpow(X, 4))]; m = (3 * b['i'], 3 * b['j'], 3 * b['k'], _F(p * (p * p - 3 * q * q), _D60 ** 3)); return ME.ltMo(E, L, m)
def dirs_(b, V3):

    b0, v0 = complex(b['g']['a'][0], b['g']['b'][0]), complex(V3['g']['a'][0], V3['g']['b'][0]); ab, av = -cmath.phase(b0), cmath.phase(v0); c = [((s * math.pi / 2 - av) + 2 * math.pi * k) / 3 for s in (1, -1) for k in range(-3, 4)]; w = min((((x - ab + math.pi) % (2 * math.pi) - math.pi) for x in c), key=abs)
    return [(round(1024 * math.cos(ab + w * l)), round(1024 * math.sin(ab + w * l))) for l in (1., .75, .5, .25, 0.)] if abs(w) < .6 else []
def nword(A, L, E, zi):
    try:
        Z = TW.ev(DA_Q, dict({k: v for k, v in A.items() if k not in ('w',)}, **L)); f = {k: js(Z[k]) for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3q')}; f['Q'] = js(A['Q']); cn = cone_forms(A, L, Z)
    except EN.Fail as ex: return dict(ok=False, why='N form ' + str(ex))
    up = lambda k: MI.upA(f[k]['g']); lo = lambda k: MI.lowA(f[k]['g']); b, V3, V4 = f['b'], f['V3'], f['V4']; ds = dirs_(b, V3)
    if lo('V3') <= 0 or not ds: return dict(ok=False, why='N dir')
    z0 = [E['l%d' % q] == 0 for q in (1, 2, 3)]; sc = [(E['h%d' % q] if z0[q - 1] else math.sqrt(E['l%d' % q] * E['h%d' % q])) / 2 ** 30 for q in (1, 2, 3)]; mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]
    ex_ = lambda g: (g['i'], g['j'], g['k']); eX = tuple(p + ((-n) // 3 if z else round(-n / 3)) for p, n, z in zip(ex_(b), ex_(V3), z0)); av = lambda g: math.hypot(g['g']['a'][0], g['g']['b'][0]) / 2 ** 60 * mon(ex_(g)); x0 = av(b) / av(V3) ** (1 / 3)
    def X_(v): q = v / mon(eX); k = math.floor(math.log2(q)) - 30; return eX + (_F(math.ceil(q / 2.0 ** k)) * _F(2) ** k,)
    mU = lambda k: MI.mo(f[k], up(k)); Q2 = MI.mpow(mU('Q'), 2); why = 'N w1'; va, vb = [complex(g['g']['a'][0], g['g']['b'][0]) for g in (V3, V4)]; uu = va / abs(va) + vb / max(abs(vb), 1e-300)
    for k in (1.35, 1.7, 2.2, 1.1, 3., 4.5, .9, 7.):
        X = X_(x0 * k); w2 = None
        for d in ds:
            if chkN1(E, b, V3, V4, X, d)[0]: break
        else: continue
        why = 'N w2'
        if lo('T3q') > 0 and ME.ltMo(E, [MI.mul(MI.mul(Q2, mU('T2')), MI.mpow(X, 2)), MI.mul(MI.mul(Q2, mU('T1')), X), MI.mul(Q2, mU('T0'))], MI.mul(MI.mo(f['T3q'], lo('T3q')), MI.mpow(X, 3)))[0]: return dict(ok=True, way='N/G', c=k, X=X, w1=('N', d), marg=(1., 1.), why='')
        q_ = coneF(E, b, X, cn)
        if q_ is not None: return dict(ok=True, way='N/F', c=k, X=X, w1=('N', d), dF=q_['d'], marg=(1., 1.), why='')
        if abs(uu) > .05:
            u1 = uu.conjugate() / abs(uu); d_ = (round(2 ** 20 * u1.real), round(2 ** 20 * u1.imag)); r3, r4 = MI.reL(d_, V3['g']), MI.reL(d_, V4['g'])
            if r3 > 0 and r4 > 0 and ME.ltMo(E, [(3 * b['i'], 3 * b['j'], 3 * b['k'], (abs(d_[0]) + abs(d_[1])) * up('b') ** 3)], MI.mul(MI.mo(V3, r3), MI.mpow(X, 3)))[0]: return dict(ok=True, way='N/E', c=k, X=X, w1=('N', d), dE=d_, marg=(1., 1.), why='')
    return dict(ok=False, why=why)

