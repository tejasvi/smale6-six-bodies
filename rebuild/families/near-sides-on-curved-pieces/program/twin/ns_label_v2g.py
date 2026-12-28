import math, cmath
from fractions import Fraction as Fr
GT = N.GT; MI = GT.MI; ME = GT.ME; TT = N.TT; T = N.T; TW = N.TW; D2 = N.D2; EN = N.EN; W, M, MQ, KT, inv, js = N.W, N.M, N.MQ, N.KT, N.inv, N.js
KEYS = ME.KEYS
exf = lambda f: (f['i'], f['j'], f['k'])

def label_b(E, F, G):

    lo = {k: MI.lowA(F[k]['g']) for k in ('bF', 'V3F', 'V4F', 'RF')}; up = lambda f: MI.upA(f['g']); lw = lambda f: MI.lowA(f['g'])
    if lo['V3F'] <= 0 or lo['V4F'] <= 0: return dict(ok=False, why='no lower bound: ' + ' '.join(k for k in ('V3F', 'V4F') if lo[k] <= 0))
    z0 = [E['l%d' % q] == 0 for q in (1, 2, 3)]; sc = [(E['h%d' % q] if z0[q - 1] else math.sqrt(E['l%d' % q] * E['h%d' % q])) / 2 ** 30 for q in (1, 2, 3)]
    mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]; val = lambda f: mon(exf(f)) * complex(f['g']['a'][0], f['g']['b'][0]) / MI.D
    b, V3, V4 = F['bF'], F['V3F'], F['V4F']; eX = tuple(p - q for p, q in zip(exf(V3), exf(V4)))
    def mo_of(x, e, ceil):
        q = x / mon(e); k = math.floor(math.log2(q)) - 30
        return e + (Fr((math.ceil if ceil else math.floor)(q / 2.0 ** k)) * Fr(2) ** k,)
    rel = lambda k, f: float(f(F[k])) / (abs(complex(F[k]['g']['a'][0], F[k]['g']['b'][0])) / MI.D)
    nV3, nV4 = abs(val(V3)), abs(val(V4)); why = []; I = dict(E=E, **{k: F[k] for k in KEYS}); one = (0, 0, 0, Fr(1))
    n3 = [3 * p - q for p, q in zip(exf(b), exf(V3))]; e2 = tuple(n // 3 if z else round(n / 3) for n, z in zip(n3, z0)); eb = tuple((-n) // 3 if z else round(-n / 3) for n, z in zip(exf(V3), z0))
    bu3 = (abs(val(b)) * rel('bF', up)) ** 3; bl3 = (abs(val(b)) * max(rel('bF', lw), 0)) ** 3 if lo['bF'] > 0 else 0.0; best = (0, 0)
    def chain(test, zs_of, exps, xl, xu, e, depth):
        def seg(p, q):
            xm = math.sqrt(float(p[3]) * float(q[3])) * mon(e); zs = zs_of(xm); z = sum(zs)
            if z == 0: return None
            u = z.conjugate() / abs(z); nb = max(range(len(zs)), key=lambda n: abs(zs[n])); f, w = exps[nb]
            return dict(lo=p, hi=q, isB=True, d=(round(2 ** 20 * u.real), round(2 ** 20 * u.imag)), R=(f['i'] + w * p[0], f['j'] + w * p[1], f['k'] + w * p[2]))
        def cov(p, q, k):
            s = seg(p, q)
            if s is not None and test(s): return [s]
            if k == 0: return None
            r = math.sqrt(float(p[3]) * float(q[3])); g = math.floor(math.log2(r)) - 40; m = e + (Fr(math.floor(r / 2.0 ** g)) * Fr(2) ** g,); x = cov(p, m, k - 1); y = cov(m, q, k - 1) if x else None
            return x + y if x and y else None
        return cov(xl, xu, depth)
    for c in (1 / 2, 1 / 4, 3 / 4, 1 / 8, 1 / 16, 1 / 64):
        r34 = float(lo['V3F'] / up(V4)); X = eX + (Fr(int(r34 * c * 2 ** 40), 2 ** 40) if r34 * c > 1e-6 else Fr(r34 * c),); gap = nV3 * rel('V3F', lw) * (1 - c); w1 = None

        if lw(G['t0']) > 0:
            be = mo_of((1 / gap) ** (1 / 3) * 1.01, eb, True); b3 = MI.mpow(be, 3)
            a = ME.ltMo(E, [one, MI.mul(MI.mul(MI.mo(V4, up(V4)), X), b3)], MI.mul(MI.mo(V3, lo['V3F']), b3))
            if a[0]:
                B_ = MI.mo(b, up(b)); pD = [MI.mul(MI.mul(MI.mo(G['t1'], up(G['t1'])), be), B_), MI.mul(MI.mul(MI.mo(F['T2F'], up(F['T2F'])), MI.mpow(be, 2)), B_), MI.mul(MI.mul(MI.mo(F['T3F'], up(F['T3F'])), b3), MI.mpow(B_, 2))]
                d = ME.ltMo(E, pD, MI.mo(G['t0'], lw(G['t0']))); best = max(best, (d[1], c))
                if d[0]: w1 = ('B', be, None, None, d[1])

        if w1 is None and bl3 > 0 and G['T2b'] is not None:
            J = dict(I, T0F=G['t0'], T1F=G['t1'], T2F=G['T2b'], T3F=G['T3b']); J['x4'] = mo_of((bu3 / gap) ** (1 / 3) * 1.02, e2, True); (pB, mB), _, _ = ME.parts(J, X)
            if ME.ltMo(E, pB, mB)[0]:
                xl = (bl3 / (nV3 * rel('V3F', up) * (1 + c))) ** (1 / 3) * .98; J['x1'] = mo_of(xl, e2, False); pA = [MI.mul(MI.mo(V3, up(V3)), MI.mpow(J['x1'], 3)), MI.mul(MI.mo(V4, up(V4)), MI.mpow(J['x1'], 4))]; k = tuple(3 * z for z in exf(b))
                if MI.nnQ(E, k[0], k[1], k[2], pA) and MI.topQ(E, k[0], k[1], k[2], pA) < lo['bF'] ** 3:
                    zB = lambda x: [val(J['T%dF' % n]) * x ** n for n in range(4)]; eB = [(J['T%dF' % n], n) for n in range(4)]
                    sg = chain(lambda s: MI.segOK(J, s, True) is True, zB, eB, J['x1'], J['x4'], e2, 4)
                    if sg: w1 = ('D%d' % len(sg), J['x4'], J['x1'], sg, 1.0)
        if w1 is None: why.append('w1'); continue

        va, vb_ = val(V3), val(V4); uu = va / abs(va) + vb_ / abs(vb_)
        if abs(uu) > .3:
            uu = uu.conjugate() / abs(uu); d_ = (round(2 ** 20 * uu.real), round(2 ** 20 * uu.imag)); r3_, r4_ = MI.reL(d_, V3['g']), MI.reL(d_, V4['g'])
            if r3_ > 0 and r4_ > 0:
                z_a = ME.ltMo(E, [(3 * b['i'], 3 * b['j'], 3 * b['k'], (abs(d_[0]) + abs(d_[1])) * up(b) ** 3)], MI.mul(MI.mo(V3, r3_), MI.mpow(X, 3)))
                if z_a[0]: return dict(ok=True, way=w1[0] + '/E', c=c, w1=w1, X=X, dE=d_, marg=(w1[4], z_a[1]), why='')
        # window 2 (unchanged)
        if lo['RF'] > 0:
            I['x4'] = one; _, _, (pW, mW) = ME.parts(I, X); r = ME.ltMo(E, pW, mW)
            if r[0]: return dict(ok=True, way=w1[0] + '/R', c=c, w1=w1, X=X, marg=(w1[4], r[1]), why='')
        x4 = mo_of(nV3 * rel('V3F', up) / (nV4 * rel('V4F', lw)) * 1.03, eX, True); I['x4e'] = x4
        pC = [MI.mpow(MI.mo(b, up(b)), 3), MI.mul(MI.mo(V3, up(V3)), MI.mpow(x4, 3))]; mC = MI.mul(MI.mo(V4, lo['V4F']), MI.mpow(x4, 4))
        if ME.ltMo(E, pC, mC)[0]:
            zD = lambda x: [val(F['T0F']) * x, val(F['T1F']) * x ** 2, val(F['RF']) * x ** 3]; eD = [(F['T0F'], 1), (F['T1F'], 2), (F['RF'], 3)]; sg = chain(lambda s: GT.segD(I, s), zD, eD, X, x4, eX, 5)
            if sg: return dict(ok=True, way=w1[0] + '/D%d' % len(sg), c=c, w1=w1, X=X, x4=x4, segsD=sg, marg=(w1[4], 1.0), why='')
            why.append('w2 D')
        else: why.append('w2 end')
    vm = lambda a: float(a[3]) * mon(a[:3])
    def chain2(test, zs_of, exps, xl, xu, e, depth):
        def seg(p, q):
            xm = math.sqrt(vm(p) * vm(q)); zs = zs_of(xm); z = sum(zs)
            if z == 0: return None
            u = z.conjugate() / abs(z); nb = max(range(len(zs)), key=lambda n: abs(zs[n])); f, w = exps[nb]
            return dict(lo=p, hi=q, isB=True, d=(round(2 ** 20 * u.real), round(2 ** 20 * u.imag)), R=(f['i'] + w * p[0], f['j'] + w * p[1], f['k'] + w * p[2]))
        def cov(p, q, k):
            s = seg(p, q)
            if s is not None and test(s): return [s]
            if k == 0: return None
            m = mo_of(math.sqrt(vm(p) * vm(q)), e, False); x = cov(p, m, k - 1); y = cov(m, q, k - 1) if x else None
            return x + y if x and y else None
        return cov(xl, xu, depth)

    if bl3 > 0:
        vb, v3u, v4u, v4l = bl3, nV3 * rel('V3F', up), nV4 * rel('V4F', up), nV4 * rel('V4F', lw); x = (vb / v3u) ** (1 / 3)
        for _ in range(60): x = (vb / (v3u + v4u * x)) ** (1 / 3)
        y = v3u / v4l + (bu3 / v4l) ** .25
        for _ in range(200): y = ((bu3 + v3u * y ** 3) / v4l) ** .25
        for SL5, J in [(sl, dict(jj)) for sl in (1.03, 1.3) for jj in ([dict(I, T0F=G['t0'], T1F=G['t1'], T2F=G['T2b'], T3F=G['T3b'])] if G['T2b'] is not None else []) + [dict(I)]]:
            J['x1'], J['x4'] = mo_of(x * .97, e2, False), mo_of(y * SL5, eX, True); pA = [MI.mul(MI.mo(V3, up(V3)), MI.mpow(J['x1'], 3)), MI.mul(MI.mo(V4, up(V4)), MI.mpow(J['x1'], 4))]; k = tuple(3 * z for z in exf(b))
            if not (MI.nnQ(E, k[0], k[1], k[2], pA) and MI.topQ(E, k[0], k[1], k[2], pA) < lo['bF'] ** 3): why.append('A low'); continue
            pC = [MI.mpow(MI.mo(b, up(b)), 3), MI.mul(MI.mo(V3, up(V3)), MI.mpow(J['x4'], 3))]; mC = MI.mul(MI.mo(V4, lo['V4F']), MI.mpow(J['x4'], 4))
            if not ME.ltMo(E, pC, mC)[0]: why.append('A end'); continue
            zB = lambda x: [val(J['T%dF' % n]) * x ** n for n in range(4)]; eB = [(J['T%dF' % n], n) for n in range(4)]; sg = chain2(lambda s: MI.segOK(J, s, True) is True, zB, eB, J['x1'], J['x4'], e2, 5)
            if sg: return dict(ok=True, way='A%s%d' % ('d' if J['T0F'] is G['t0'] else 'o', len(sg)), c=0, w1=('A', J['x4'], J['x1'], sg, 1.0), X=None, marg=(1.0, 1.0), why='')
            why.append('A')
    return dict(ok=False, why='label: ' + ','.join(sorted(set(why))) + ' t0 margin %.2g' % best[0])

VOX = [0]
def piece_b(tb, P, side, m, first=False, info=None, fbs=N.FBS):

    NS = N.NS; pc = NS['Piece'](tb, P, True); T.M.E = pc.E; E = pc.E; cls = NS['OWN'][tb['cls']]; T.CS = [Fr(Fr(c) + Fr(h) * q, 2 ** 64) for q, (c, h) in zip(P[:3], tb['box'])]; T.CS[2] = Fr(max(float(T.CS[2]), 1e-300) ** (1 / 3))
    F, st = NS['refine'](pc, m, N.ORDER)
    if F is None: raise EN.Fail('refine ' + str(st))
    env = NS['bfN'](pc, F, side == 'B'); mono = lambda *e: M(KT.mono(*e)); td = pc.td() if hasattr(pc, 'td') else mono(0, 0, 3); Wf = mono(3, 3, 0) * inv(F['al']); env = TW.ev(D2.DB, dict(env)); best = None
    for f, b in fbs:
        try: n, Pn = TW.netw(env, f, b)
        except EN.Fail: continue
        s = max(sum(N.rad(n['Q'])), sum(N.rad(n['C0'])))
        if best is None or s < best[0]: best = (s, f, b, n, Pn)
    if best is None: raise EN.Fail('no network')
    _, f, b, n, Pn = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **Pn); I1 = M(KT.IQ); ep, ep3 = TT.EPS[cls]; res = []; Ed = dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2])
    if info is not None: info.update(A=A, n=n, env=env, F=F, st=st, pc=pc)
    XG_ = TT.XG; (cz, hz), (cC, hC), (ct, ht) = tb['box']; z_, C_, t_ = KT.qaP(cz, hz, P), KT.cdP(cC, hC, P), KT.tdP(ct, ht, P); v_ = XG_.mul(z_, C_); q_ = M(MQ((0, 0, 0), XG_.mul(XG_.mul(v_, v_), v_))); tl = M(MQ((0, 0, 0), t_)); W0 = q_ * inv(F['al']); one_ = W(1); m_ = one_ - I1 * tl
    for sb, sc, nm, F3 in TT.labels(cls, td, Wf):
        if nm == 'snd':

            E0 = W(2) * (tl * M(MQ((0, 0, 0), F['al'].x.g))) - I1 * (q_ * (one_ + tl * tl)) if cls == 'mix1' else W(2) * (tl * M(MQ((0, 0, 0), F['al'].x.g))) + I1 * (q_ * (one_ - tl * tl))
            if info is not None: info['E0'] = E0
            if XG_.lQ(E0.x.g) > 0: VOX[0] += 1; continue
            F3 = td; g_ = E0.x.g
        try: th, big = TT.cbrt_form(F3)
        except EN.Fail as ex: res.append((nm, 'all', False, str(ex), None)); continue
        R3 = I1 * inv((th * th) * th); rK = inv(th * th)
        for zi, ze in enumerate((1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))):
            for sa in (1, -1):
                l = 'z%d%s' % (zi, 'p' if sa > 0 else 'm')
                try:
                    L = dict(R3=R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=TT.alpha(th, ze, sa), ze=(W(1) if zi == 0 else M(MQ((0, 0, 0), TT.gq(ze, 1e-17)))), rK=rK)
                    Z = TW.ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                    try:
                        iw, ial = inv(Z['w']), inv(L['al']); b2 = Z['m1'] * ((-(W(3) * ((Z['om'] * Z['V']) * (Z['Q'] * (iw * iw))))) * (ial * ial)); rl = lambda m: m.x.g.r / max(1, abs(m.x.g.a[0]) + abs(m.x.g.b[0]))
                        if rl(b2) < rl(Z['b']): Z['b'] = b2
                    except EN.Fail: pass
                    q9 = W(9) * (Z['al2'] * Z['j']); t0 = q9 * (Z['Yr'] * Z['U']); t1 = q9 * (Z['fY'] * Z['Wt'])
                except EN.Fail as ex: res.append((nm, l, False, 'form ' + str(ex), None)); continue
                try: ib = inv(Z['b']); T2b, T3b = js(Z['T2'] * ib), js(Z['T3'] * ib)
                except EN.Fail: T2b = T3b = None
                Fd = {p: js(Z[k]) for p, k in (('bF', 'b'), ('V3F', 'V3'), ('V4F', 'V4'), ('T0F', 'T0'), ('T1F', 'T1'), ('T2F', 'T2'), ('T3F', 'T3'), ('RF', 'R'))}
                c = label_b(Ed, Fd, dict(t0=js(t0), t1=js(t1), T2b=T2b, T3b=T3b))
                if not c['ok']:
                    q = GT.general(dict(E=Ed, forms=Fd))
                    if q['ok']: c = dict(q, way='o' + q['way'])
                res.append((nm, l, c['ok'], c['why'], c))
                if info is not None: info.setdefault('Z', {})[(nm, l)] = dict(Z, t0=t0, t1=t1)
                if first and not c['ok']: return res, f + b
    return res, f + b
