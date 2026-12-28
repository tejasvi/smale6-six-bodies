WORDP = os.environ.get('WORDP', '1') == '1'
def wideE(E): return KT.EV((E.l[0], E.l[1], E.l[2]), (max(E.h[0], 1 << 30), max(E.h[1], 1 << 30), E.h[2]), E.F1, E.F2, E.F3, E.G3)
def wpiece(P):
    pc = NS['Piece'](TB, list(P), True); E0 = pc.E; pc.E = wideE(E0); T.M.E = pc.E; return pc, E0
def sgnW(P, side, m):
    XT[0] = True
    try: pc, E0 = wpiece(P); F, st = NS['refine'](pc, m, []); return sgn(NS['bfS'](pc, F, side == 'B')[0].x.g)
    except (EN.Fail, ZeroDivisionError, OverflowError, ValueError): return None
    finally: XT[0] = False
def cj_(m): g = m.x.g; return M(MQ(tuple(m.x.e), XG.GQ(g.o, list(g.a), [-int(v) for v in g.b], g.r)))

TL3 = [None]; CH = [False] * 6
def _rel(m):
    g = m.g; c = math.hypot(int(g.a[0]), int(g.b[0])); return (sum(math.hypot(int(x), int(y)) for x, y in zip(g.a[1:], g.b[1:])) + int(g.r)) / max(c, 1.)
def low3_(n, z):
    e, g = list(z.e), z.g
    for _ in range(n): e[2] -= 3; g = XG.mul(g, TL3[0])
    return MQ(tuple(e), g)
def dsc_(l3, k, z):
    d = k - z.e[2]; R = math.ceil(MI.upA(js(M(z))['g']) * D60_ * Fr((1 << 30) ** d, int(l3) ** d)); return MQ((z.e[0], z.e[1], k), XG.GQ(0, [0] * 10, [0] * 10, R))
D60_ = 1 << 60
def mbd_(E0, d):

    r = Fr(1)
    for q, n in enumerate(d):
        if n > 0: r *= Fr(int(E0.h[q]), 1 << 30) ** n
        elif n < 0:
            if E0.l[q] <= 0: return None
            r /= Fr(int(E0.l[q]), 1 << 30) ** -n
    return r
def dsE_(E0, e, z):

    b = mbd_(E0, [int(p - q) for p, q in zip(z.e, e)])
    return None if b is None else MQ(tuple(e), XG.GQ(0, [0] * 10, [0] * 10, math.ceil(MI.upA(js(M(z))['g']) * D60_ * b)))
E0_ = [None]; CHN = ('lo', 'up', 'x', 'y')
def s3_(i, x, y):

    E = T.M.E; x, y = x.x, (-y).x; kx, ky = x.e[2], y.e[2]; O = [KT.madd(E, low3_(max(0, (kx - ky) // 3), x), low3_(max(0, (ky - kx) // 3), y))]
    O.append(None if E.l[2] <= 0 or kx == ky else KT.madd(E, dsc_(E.l[2], ky, x), y) if kx < ky else KT.madd(E, x, dsc_(E.l[2], kx, y)))
    for a, b in ((x, y), (y, x)):
        d = dsE_(E0_[0], a.e, b); O.append(None if d is None else MQ(tuple(a.e), XG.GQ(a.g.o, list(a.g.a), list(a.g.b), int(a.g.r) + int(d.g.r))))
    k = min((q for q in range(4) if O[q] is not None), key=lambda q: (_rel(O[q]), q)); CH[i] = CHN[k]; return M(O[k])
_sl = {'V': 'V = s3_(0, Yr, cc*(r5*Y1))', 'GBq': 'GBq = s3_(3, 9*(s3_(1, k5*W1, Ms*W1)*Q2_), 3*((w*Q)*s3_(2, k5*e1, l1)))', 'G9q': 'G9q = s3_(5, om*s3_(4, GAq, GBq), 9*(((1 + rK)*S)*Q2_))'}
DA_S = '\n'.join(_sl.get(l.split('=')[0].strip(), l) for l in DA_Q.split('\n')); assert sum('s3_(' in l for l in DA_S.split('\n')) == 3
def wword(A, L, E, sh=False):

    try: Z = TW.ev(DA_S if sh else DA_Q, dict({k: v for k, v in A.items() if k not in ('w',)}, **L, **(dict(s3_=s3_) if sh else {}))); ch = list(CH); q9 = W(9) * (Z['al2'] * Z['j']); t0, t1 = js(q9 * (Z['Yr'] * Z['U'])), js(q9 * (Z['fY'] * Z['Wt'])); f = {k: js(Z[k]) for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3b2', 'T3q')}; f['Q'] = js(A['Q']); f['T2c'] = js(Z['T2'] * cj_(Z['b'])); f['Q2T2'] = js((A['Q'] * A['Q']) * Z['T2'])
    except EN.Fail as ex: return dict(ok=False, why='V form ' + str(ex))
    up = lambda k: MI.upA(f[k]['g']); lo = lambda k: MI.lowA(f[k]['g']); b, V3, V4 = f['b'], f['V3'], f['V4']
    if lo('V3') <= 0 or lo('V4') <= 0: return dict(ok=False, why='V low')
    z0 = [E['l%d' % q] == 0 for q in (1, 2, 3)]; sc = [(E['h%d' % q] if z0[q - 1] else math.sqrt(E['l%d' % q] * E['h%d' % q])) / 2 ** 30 for q in (1, 2, 3)]; mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]; ex_ = lambda g: (g['i'], g['j'], g['k']); one = (0, 0, 0, _F(1))
    def mo_of(x, e, ceil): q = x / mon(e); k = math.floor(math.log2(q)) - 30; return e + (_F((math.ceil if ceil else math.floor)(q / 2.0 ** k)) * _F(2) ** k,)
    r3 = lambda n, z, s: ((s * n) // 3 if z else round(s * n / 3)); eV = tuple(r3(n, z, -1) for n, z in zip(ex_(V3), z0)); eg = tuple(r3(n, z, 1) for n, z in zip(ex_(V3), z0)); av = lambda g: math.hypot(g['g']['a'][0], g['g']['b'][0]) / 2 ** 60 * mon(ex_(g)); x0 = av(b) / av(V3) ** (1 / 3); vl = lambda m: float(m[3]) * mon(m[:3])
    mU = lambda k: MI.mo(f[k], up(k)); Q2 = MI.mpow(mU('Q'), 2); ds = dirs_(b, V3); va, vb = [complex(g['g']['a'][0], g['g']['b'][0]) for g in (V3, V4)]; uu = va / abs(va) + vb / abs(vb); seen = set()
    def win1(X):
        for d in ds:
            if chkN1(E, b, V3, V4, X, d)[0]: return ('N', d)
        if MI.lowA(t0['g']) > 0:
            gap = float(lo('V3')) * mon(ex_(V3)) - vl(MI.mul(mU('V4'), X))
            if gap > 0:
                be = mo_of((1 / gap) ** (1 / 3) * 1.01, eV, True); b3 = MI.mpow(be, 3)
                if ME.ltMo(E, [one, MI.mul(MI.mul(mU('V4'), X), b3)], MI.mul(MI.mo(V3, lo('V3')), b3))[0]:
                    B_ = mU('b')
                    if ME.ltMo(E, [MI.mul(MI.mul(MI.mo(t1, MI.upA(t1['g'])), be), B_), MI.mul(MI.mul(mU('T2'), MI.mpow(be, 2)), B_), MI.mul(mU('T3b2'), b3)], MI.mo(t0, MI.lowA(t0['g'])))[0]: return ('Bq', be)
        if lo('T3b2') > 0:
            vX = [mU('V3'), MI.mul(mU('V4'), X)]; g = mo_of((vl(vX[0]) + vl(vX[1])) ** (1 / 3) * 1.01, eg, True)
            if ME.ltMo(E, vX, MI.mpow(g, 3))[0]:
                T0_, T1_ = MI.mo(t0, MI.upA(t0['g'])), MI.mul(MI.mo(t1, MI.upA(t1['g'])), X)
                if ME.ltMo(E, [MI.mul(p, q) for p in (T0_, T1_) for q in vX] + [MI.mul(MI.mul(mU('T2'), mU('b')), g)], MI.mo(f['T3b2'], lo('T3b2')))[0]: return ('B2', g)
        return winM(X) or (winP(X) if WORDP else None)
    def winP(X):

        b0 = complex(b['g']['a'][0], b['g']['b'][0]); pb = -cmath.phase(b0); db = (round(1024 * math.cos(pb)), round(1024 * math.sin(pb))); Bn = _F(-reU_(b['g'], -db[0], -db[1]), _D60 * (abs(db[0]) + abs(db[1])))
        if Bn <= 0: return None
        T2c = f['T2c']; vX_ = vl(X); B1 = MI.mo(b, Bn); c0 = complex(T2c['g']['a'][0], T2c['g']['b'][0]); ds = []
        for tt in (t1, t0):
            c1 = complex(tt['g']['a'][0], tt['g']['b'][0])
            if abs(c1) > 0: u = 1j * c1 / abs(c1); u = u.conjugate(); u = -u if (u * c0).real < 0 else u; ds.append(u)
        if len(ds) == 2: ds.append((ds[0] + ds[1]) / max(abs(ds[0] + ds[1]), 1e-9))
        for k in (1.1, 1.25, 1.5, 2., 3., 6., 20., 100.):
            if x0 * k >= vX_: X1 = X
            else:
                X1 = mo_of(x0 * k, eX, True); X13 = MI.mpow(X1, 3)
                if not ME.ltMo(E, [MI.mpow(mU('b'), 3), MI.mul(MI.mul(mU('V4'), X), X13)], MI.mul(MI.mo(V3, lo('V3')), X13))[0]: continue
            vX1 = [mU('V3'), MI.mul(mU('V4'), X1)]; g = mo_of((vl(vX1[0]) + vl(vX1[1])) ** (1 / 3) * 1.01, eg, True)
            if not ME.ltMo(E, vX1, MI.mpow(g, 3))[0]: continue
            for u in ds:
                d = (round(2 ** 20 * u.real), round(2 ** 20 * u.imag)); p2 = -reU_(T2c['g'], -d[0], -d[1])
                if p2 <= 0: continue
                r0, r1 = [max(0, reU_(tt['g'], -d[0], -d[1])) for tt in (t0, t1)]; nd = (0, 0, 0, _F(abs(d[0]) + abs(d[1])))
                if ME.ltMo(E, [MI.mul(MI.mul(MI.mul(MI.mo(t1, _F(r1, _D60)), mU('b')), g), B1), MI.mul(MI.mul(MI.mo(t0, _F(r0, _D60)), MI.mpow(g, 2)), B1), MI.mul(MI.mul(mU('T3b2'), nd), X1)], MI.mul(MI.mo(T2c, _F(p2, _D60)), B1))[0]: return ('P', (d, db, g, X1))
            if X1 == X: break
        return None
    def winM(X):

        b0 = complex(b['g']['a'][0], b['g']['b'][0]); pb = -cmath.phase(b0); db = (round(1024 * math.cos(pb)), round(1024 * math.sin(pb))); Bn = _F(-reU_(b['g'], -db[0], -db[1]), _D60 * (abs(db[0]) + abs(db[1])))
        if Bn <= 0: return None
        T2c = f['T2c']; vX_ = vl(X); B1 = MI.mo(b, Bn); B2_, B3_ = MI.mpow(B1, 2), MI.mpow(B1, 3); p0 = -cmath.phase(complex(t1['g']['a'][0], t1['g']['b'][0]))
        for k in (1.1, 1.25, 1.5, 2., 3., 6., 20., 100.):
            if x0 * k >= vX_: X1 = X
            else:
                X1 = mo_of(x0 * k, eX, True); X13 = MI.mpow(X1, 3)
                if not ME.ltMo(E, [MI.mpow(mU('b'), 3), MI.mul(MI.mul(mU('V4'), X), X13)], MI.mul(MI.mo(V3, lo('V3')), X13))[0]: continue
            vX1 = [mU('V3'), MI.mul(mU('V4'), X1)]; g = mo_of((vl(vX1[0]) + vl(vX1[1])) ** (1 / 3) * 1.01, eg, True)
            if not ME.ltMo(E, vX1, MI.mpow(g, 3))[0]: continue
            for w in (0, 20, -20, 40, -40, 60, -60):
                d = (round(1024 * math.cos(p0 + math.radians(w))), round(1024 * math.sin(p0 + math.radians(w)))); p1 = -reU_(t1['g'], -d[0], -d[1]); q0 = max(0, reU_(t0['g'], -d[0], -d[1])); nd = (0, 0, 0, _F(abs(d[0]) + abs(d[1])))
                if p1 <= 0: continue
                if ME.ltMo(E, [MI.mul(MI.mul(MI.mo(t0, _F(q0, _D60)), g), B2_), MI.mul(MI.mul(MI.mo(T2c, _F(max(0, reU_(T2c['g'], -d[0], -d[1])), _D60)), X1), B1), MI.mul(MI.mul(mU('T3b2'), nd), MI.mpow(X1, 2))], MI.mul(MI.mo(t1, _F(p1, _D60)), B3_))[0]: return ('M', (d, db, g, X1))
            if X1 == X: break
        return None
    def win2(X):
        if lo('T3q') > 0 and ME.ltMo(E, [MI.mul(MI.mul(Q2, mU('T2')), MI.mpow(X, 2)), MI.mul(MI.mul(Q2, mU('T1')), X), MI.mul(Q2, mU('T0'))], MI.mul(MI.mo(f['T3q'], lo('T3q')), MI.mpow(X, 3)))[0]: return ('G', None)
        if abs(uu) > .05:
            u1 = uu.conjugate() / abs(uu); d_ = (round(2 ** 20 * u1.real), round(2 ** 20 * u1.imag)); r3_, r4_ = MI.reL(d_, V3['g']), MI.reL(d_, V4['g'])
            if r3_ > 0 and r4_ > 0 and ME.ltMo(E, [(3 * b['i'], 3 * b['j'], 3 * b['k'], (abs(d_[0]) + abs(d_[1])) * up('b') ** 3)], MI.mul(MI.mo(V3, r3_), MI.mpow(X, 3)))[0]: return ('E', d_)
        if sh and lo('T2') > 0 and lo('Q') > 0:
            q2 = MI.mpow(MI.mo(f['Q'], lo('Q')), 2)
            for c in (1.05, 1.2, 1.5, 2., 3.):
                X2 = mo_of(r34u * c, eR, True)
                if vl(X2) < vl(X): X2 = X
                if ME.ltMo(E, [MI.mpow(mU('b'), 3), MI.mul(mU('V3'), MI.mpow(X2, 3))], MI.mul(MI.mo(V4, lo('V4')), MI.mpow(X2, 4)))[0] and ME.ltMo(E, [MI.mul(MI.mul(mU('T3q'), X2), MI.mpow(X, 2)), MI.mul(MI.mul(q2, mU('T1')), X), MI.mul(q2, mU('T0'))], MI.mul(MI.mul(q2, MI.mo(f['T2'], lo('T2'))), MI.mpow(X, 2)))[0]: return ('T', X2)
        if sh:
            Q2T = f['Q2T2']; c2 = complex(Q2T['g']['a'][0], Q2T['g']['b'][0]); c3 = complex(f['T3q']['g']['a'][0], f['T3q']['g']['b'][0])
            if abs(c2) > 0 and abs(c3) > 0:
                u2, u3 = c2 / abs(c2), c3 / abs(c3)
                for w in (1., .5, .25, .1, .05):
                    u = u2 + w * u3
                    if abs(u) < 1e-6: continue
                    u = (u / abs(u)).conjugate(); d = (round(4096 * u.real), round(4096 * u.imag)); p2 = -reU_(Q2T['g'], -d[0], -d[1]); q3 = max(0, reU_(f['T3q']['g'], -d[0], -d[1])); nd = (0, 0, 0, _F(abs(d[0]) + abs(d[1])))
                    if p2 <= 0: continue
                    for c in (1.05, 1.2, 1.5, 2., 3.):
                        X2 = mo_of(r34u * c, eR, True)
                        if vl(X2) < vl(X): X2 = X
                        if ME.ltMo(E, [MI.mpow(mU('b'), 3), MI.mul(mU('V3'), MI.mpow(X2, 3))], MI.mul(MI.mo(V4, lo('V4')), MI.mpow(X2, 4)))[0] and ME.ltMo(E, [MI.mul(MI.mul(MI.mo(f['T3q'], _F(q3, _D60)), X2), MI.mpow(X, 2)), MI.mul(MI.mul(MI.mul(nd, Q2), mU('T1')), X), MI.mul(MI.mul(nd, Q2), mU('T0'))], MI.mul(MI.mo(Q2T, _F(p2, _D60)), MI.mpow(X, 2)))[0]: return ('D', (d, X2))
        return None
    eX = tuple(p + r3(n, z, -1) for p, n, z in zip(ex_(b), ex_(V3), z0)); eR = tuple(p - q for p, q in zip(ex_(V3), ex_(V4))); r34 = float(lo('V3') / up('V4')) * mon(eR); r34u = float(up('V3') / lo('V4')) * mon(eR); tq = (up('T2') * _F(1), lo('T3q')); e23 = tuple(p + 2 * q - r for p, q, r in zip(ex_(f['T2']), ex_(f['Q']), ex_(f['T3q']))); x23 = float(tq[0]) * float(up('Q')) ** 2 / max(float(tq[1]), 1e-300) * mon(e23)
    cand = [(x0 * k, eX) for k in (1.35, 1.7, 2.2, 1.1, 3., 4.5, .9, .7, 7., 12.)] + [(r34 * c, eR) for c in (1 / 2, 1 / 4, 1 / 16, 1 / 64, 1 / 512)] + ([(x23 * k, e23) for k in (1.05, 1.3, 2., 4.)] if tq[1] > 0 else []); why = 'V w1 w2'
    for v, e in cand:
        X = mo_of(v, e, True); w2 = win2(X)
        if w2 is None: continue
        w1 = win1(X); why = 'V w1'
        if w1: return dict(ok=True, way='%s/%s' % (w1[0], w2[0]), X=X, w1=w1, w2=w2, why='', marg=(1., 1.), ch=ch)
    return dict(ok=False, why=why)
def piece_v(P, side, m, info=None, sh=False):

    XT[0] = True
    try:
        pc, E0 = wpiece(P); cls = NS['OWN'][TB['cls']]; T.CS = [Fr(Fr(c) + Fr(h) * q, 2 ** 64) for q, (c, h) in zip(_CEN(P), TB['box'])]; T.CS[2] = Fr(max(float(T.CS[2]), 1e-300) ** (1 / 3)); F, st = NS['refine'](pc, m, []); env = NS['bfN'](pc, F, side == 'B'); XT[0] = False; td = pc.td(); Wf = M(KT.mono(3, 3, 0)) * inv(F['al']); env = TW.ev(D2.DB, dict(env)); best = None
        for f, b in N.FBS:
            try: n, Pn = TW.netw(env, f, b)
            except EN.Fail: continue
            s = max(sum(N.rad(n['Q'])), sum(N.rad(n['C0'])))
            if best is None or s < best[0]: best = (s, f, b, n, Pn)
        if best is None: raise EN.Fail('no network')
        _, f, b, n, Pn = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **Pn); I1 = M(KT.IQ); ep, ep3 = TT.EPS[cls]; res = []; Ed = dict(l1=E0.l[0], h1=E0.h[0], l2=E0.l[1], h2=E0.h[1], l3=E0.l[2], h3=E0.h[2]); void = False
        c2_, h2_ = TB['box'][2]; tl = M(MQ((0, 0, 0), KT.tdP(c2_, h2_, P))); TL3[0] = XG.mul(XG.gint(512), tl.x.g); E0_[0] = E0; v_ = XG.mul(E0.F2, E0.F1); q_c = M(MQ((0, 0, 0), XG.mul(XG.mul(v_, v_), v_))); one_ = W(1)
        for sb, sc, nm, F3 in TT.labels(cls, td, Wf):
            if nm == 'snd':
                alf = M(MQ((0, 0, 0), F['al'].x.g)); E0f = W(2) * (tl * alf) - I1 * (q_c * (one_ + tl * tl)) if cls == 'mix1' else W(2) * (tl * alf) + I1 * (q_c * (one_ - tl * tl))
                if XG.lQ(E0f.x.g) > 0:
                    void = True
                    if info is not None: info['void'] = True
                    continue
                F3 = td
            th, big = TT.cbrt_form(F3); R3 = I1 * inv((th * th) * th); rK = inv(th * th)
            for zi, ze in enumerate((1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))):
                for sa in (1, -1):
                    l = 'z%d%s' % (zi, 'p' if sa > 0 else 'm'); L = dict(R3=R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=TT.alpha(th, ze, sa), ze=(W(1) if zi == 0 else M(MQ((0, 0, 0), TT.gq(ze, 1e-17)))), rK=rK); c = wword(A, L, Ed, sh); res.append((nm, l, c['ok'], c['why'], c))
                    if info is not None: info.setdefault('al', {})[(nm, l)] = TT.cen(L['al'])
                    if not c['ok']: return res, f + b
        return res, f + b
    finally: XT[0] = False
