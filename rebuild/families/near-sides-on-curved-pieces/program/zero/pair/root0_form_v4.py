import re as _re
S0 = 30
def _closure(text, want):
    D = {}
    for ln in text.split('\n'):
        ln = ln.split('#')[0]
        if '=' in ln: k, e = ln.split('=', 1); D.setdefault(k.strip(), e.strip())
    need, todo = [], list(want)
    while todo:
        k = todo.pop()
        if k in D and k not in need: need.append(k); todo += _re.findall(r'[A-Za-z_]\w*', D[k])
    return '\n'.join('%s = %s' % (k, D[k]) for k in D if k in need)
DA_I = _closure(D2.DA, ['w', 'V', 'W1', 'W2']); assert 'iQ' not in _re.findall(r'\w+', DA_I), DA_I
R0STAT = collections.Counter()
def nrm(m):

    g = m.x.g; c = max(abs(int(g.a[0])), abs(int(g.b[0])), 1); s = max(0, 60 - c.bit_length() + 1)
    return M(MQ(tuple(m.x.e), XG_0.GQ(0, [int(v) << s for v in g.a], [int(v) << s for v in g.b], int(g.r) << s))), s
XG_0 = NS['XG']
def steps_to(x, e):

    E = T.M.E; lo = [max(int(v), 1) / 2 ** 30 for v in E.l]; x = x.x; cur = list(x.e)
    while tuple(cur) != tuple(e):
        val = 1.0; nxt = list(cur)
        for a in (0, 1, 2):
            while nxt[a] > e[a] and val * lo[a] > 1.2 / 1024: nxt[a] -= 1; val *= lo[a]
        if nxt == cur: a = max((0, 1, 2), key=lambda a: (cur[a] > e[a], lo[a])); nxt[a] -= 1
        x = KT.madd(E, x, MQ(tuple(nxt), XG_0.gint(0))); cur = nxt
    return M(MQ(tuple(e), x.g))
def sharp_sub(a, b):
    e = tuple(min(p, q) for p, q in zip(a.x.e, b.x.e)); return steps_to(a, e) - steps_to(b, e)
def reU0(G, q): return -q * G[0] + sum(abs(x) for x in G[1:10]) + G[10]
def root0(A, L):
    try:
        Z = TW.ev(DA_I, dict({k: v for k, v in A.items() if k not in ('w', 'V')}, **L)); Z['V'] = sharp_sub(A['Yr'], ((L['al'] * L['al']) * L['al']) * (A['r5'] * A['Y1'])); Z['w'] = sharp_sub(Z['W2'], Z['W1']); w_, s1 = nrm(Z['w']); iw, s2 = nrm(inv(w_)); V_, s3 = nrm(Z['V']); Q_, s4 = nrm(A['Q']); j_, s5 = nrm(A['j']); H, s6 = nrm((V_ * (iw * iw)) * Q_); K = ((H * H) * H) * j_
    except EN.Fail as ex: R0STAT['form'] += 1; return dict(ok=False, why='I form ' + str(ex))
    r5_, s7 = nrm(A['r5']); gk, g5 = K.x.g, r5_.x.g; kb, rb = [int(x) for x in gk.b], [int(x) for x in g5.b]; kr, rr = int(gk.r), int(g5.r); kr += kr // 500 + 8; rr += rr // 500 + 8; best = None
    f = lambda l: abs(kb[0] - l * rb[0]) - sum(abs(kb[i] - l * rb[i]) for i in range(1, 10)) - kr - abs(l) * rr
    for l in [0.0] + [kb[i] / rb[i] for i in range(1, 10) if rb[i]]:
        v = f(l)
        if best is None or v > best[0]: best = (v, l)
    l = round(best[1] * 2 ** S0); G = [(kb[i] << S0) - l * rb[i] for i in range(10)] + [(kr << S0) + abs(l) * rr]; q = 1 if G[0] > 0 else -1; u = reU0(G, q); n = 2.0 ** S0 * max(1.0, math.hypot(float(gk.a[0]), float(gk.b[0])))
    R0STAT['closed' if u < 0 else 'open'] += 1
    return dict(ok=u < 0, way='I', l=l, q=q, shifts=(s1, s2, s3, s4, s5, s6, s7), marg=(float(-u) / max(1.0, float(abs(G[0]))), 1.0), why='' if u < 0 else 'I %.2g' % (float(-u) / max(1.0, float(abs(G[0])))), size=float(abs(G[0])) / n, rad=float(G[10]) / n, lin=float(sum(abs(x) for x in G[1:4])) / n, quad=float(sum(abs(x) for x in G[4:10])) / n)
def cone_forms(A, L, Z):
    a3 = (L['al'] * L['al']) * L['al']; a6 = a3 * a3; return dict(P9=js(a6 * a3), P6=js(a6), j=js(A['j']), al=js(L['al']), Wt=js(Z['Wt']), r5=js(A['r5']))
def coneF(E, b, X, cn):

    P9, P6 = cn['P9'], cn['P6']; u9 = complex(P9['g']['a'][0], P9['g']['b'][0]); u6 = complex(P6['g']['a'][0], P6['g']['b'][0]); uu = u9 / abs(u9) + u6 / abs(u6)
    if abs(uu) < 1e-7: return None
    uu = uu.conjugate() / abs(uu); d = (round(2 ** 20 * uu.real), round(2 ** 20 * uu.imag)); p9, p6 = MI.reL(d, P9['g']), MI.reL(d, P6['g'])
    if p9 <= 0 or p6 < 0: return None
    lo = lambda f: MI.lowA(f['g']); up = lambda f: MI.upA(f['g'])
    if lo(cn['Wt']) <= 0 or lo(cn['r5']) <= 0: return None
    lhs = MI.mul(MI.mul(MI.mpow(MI.mo(b, up(b)), 3), MI.mpow(MI.mo(cn['j'], up(cn['j'])), 4)), MI.mpow(MI.mo(cn['al'], up(cn['al'])), 6)); lhs = lhs[:3] + (lhs[3] * (abs(d[0]) + abs(d[1])),)
    rhs = MI.mul(MI.mul(MI.mul(MI.mpow(X, 3), MI.mpow(MI.mo(cn['Wt'], lo(cn['Wt'])), 3)), MI.mo(cn['r5'], lo(cn['r5']))), MI.mo(P9, p9)); r = ME.ltMo(E, [lhs], rhs)
    return dict(d=d, marg=r[1]) if r[0] else None

DA_Q = '\n'.join(l for l in D2.DA.split('\n') if l.split('=')[0].strip() not in ('iQ', 'wn', 'GA', 'GB', 'G9', 'T3')) + '''
Q2_ = Q*Q
GAq = (j*V)*(9*(q1*Q) - w*C0)
GBq = 9*((k5*W1 - Ms*W1)*Q2_) - 3*((w*Q)*(k5*e1 - l1))
G9q = om*(GAq - GBq) - 9*(((1 + rK)*S)*Q2_)
bq = m1*(((om*V)*inv(w*w))*inv(al2))
T3b2 = 9*((m1*(bq*bq))*(G9q*Wt3))
T3q = m1*(G9q*Wt3)
'''.rstrip()
DA_Q = '\n'.join(l for l in DA_Q.split('\n') if '=' in l.split('#')[0])
def noq_label(A, L, E, zi):
    try:
        Z = TW.ev(DA_Q, dict({k: v for k, v in A.items() if k not in ('w',)}, **L)); q9 = W(9) * (Z['al2'] * Z['j']); t0, t1 = js(q9 * (Z['Yr'] * Z['U'])), js(q9 * (Z['fY'] * Z['Wt'])); f = {k: js(Z[k]) for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3b2', 'T3q')}; f['Q'] = js(A['Q']); cn = cone_forms(A, L, Z)
    except EN.Fail as ex: return dict(ok=False, why='Q form ' + str(ex))
    up = lambda k: MI.upA(f[k]['g']); lo = lambda k: MI.lowA(f[k]['g'])
    if lo('V3') <= 0 or lo('V4') <= 0: return dict(ok=False, why='Q no lower bound')
    z0 = [E['l%d' % q] == 0 for q in (1, 2, 3)]; sc = [(E['h%d' % q] if z0[q - 1] else math.sqrt(E['l%d' % q] * E['h%d' % q])) / 2 ** 30 for q in (1, 2, 3)]; mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]
    def mo_of(x, e, ceil):
        q = x / mon(e); k = math.floor(math.log2(q)) - 30; return e + (Fr((math.ceil if ceil else math.floor)(q / 2.0 ** k)) * Fr(2) ** k,)
    b, V3, V4 = f['b'], f['V3'], f['V4']; eX = tuple(p - q for p, q in zip(exf(V3), exf(V4))); one = (0, 0, 0, Fr(1)); eb = tuple((-n) // 3 if z else round(-n / 3) for n, z in zip(exf(V3), z0)); eg = tuple(n // 3 if z else round(n / 3) for n, z in zip(exf(V3), z0)); vl = lambda m: float(m[3]) * mon(m[:3]); mU = lambda k: MI.mo(f[k], up(k)); why = []
    for c in (1 / 2, 1 / 4, 3 / 4, 1 / 8, 1 / 16, 1 / 64):
        r34 = float(lo('V3') / up('V4')); X = eX + (Fr(int(r34 * c * 2 ** 40), 2 ** 40) if r34 * c > 1e-6 else Fr(r34 * c),); w1 = None; gap = float(lo('V3')) * mon(exf(V3)) * (1 - c)
        if MI.lowA(t0['g']) > 0:
            be = mo_of((1 / gap) ** (1 / 3) * 1.01, eb, True); b3 = MI.mpow(be, 3); a = ME.ltMo(E, [one, MI.mul(MI.mul(mU('V4'), X), b3)], MI.mul(MI.mo(V3, lo('V3')), b3))
            if a[0]:
                B_ = mU('b'); d = ME.ltMo(E, [MI.mul(MI.mul(MI.mo(t1, MI.upA(t1['g'])), be), B_), MI.mul(MI.mul(mU('T2'), MI.mpow(be, 2)), B_), MI.mul(mU('T3b2'), b3)], MI.mo(t0, MI.lowA(t0['g'])))
                if d[0]: w1 = ('Bq', be)
        if w1 is None and lo('T3b2') > 0:
            vX = [mU('V3'), MI.mul(mU('V4'), X)]; g = mo_of((vl(vX[0]) + vl(vX[1])) ** (1 / 3) * 1.01, eg, True)
            if ME.ltMo(E, vX, MI.mpow(g, 3))[0]:
                T0_, T1_ = MI.mo(t0, MI.upA(t0['g'])), MI.mul(MI.mo(t1, MI.upA(t1['g'])), X); d = ME.ltMo(E, [MI.mul(p, q) for p in (T0_, T1_) for q in vX] + [MI.mul(MI.mul(mU('T2'), mU('b')), g)], MI.mo(f['T3b2'], lo('T3b2')))
                if d[0]: w1 = ('B2', g)
        if w1 is None: why.append('w1'); continue
        Q2 = MI.mpow(mU('Q'), 2)
        if lo('T3q') > 0 and ME.ltMo(E, [MI.mul(MI.mul(Q2, mU('T2')), MI.mpow(X, 2)), MI.mul(MI.mul(Q2, mU('T1')), X), MI.mul(Q2, mU('T0'))], MI.mul(MI.mo(f['T3q'], lo('T3q')), MI.mpow(X, 3)))[0]: return dict(ok=True, way=w1[0] + '/G', c=c, X=X, w1=w1, marg=(1., 1.), why='')
        q_ = coneF(E, b, X, cn)
        if q_ is not None: return dict(ok=True, way=w1[0] + '/F', c=c, X=X, w1=w1, dF=q_['d'], marg=(1., q_['marg']), why='')
        va = complex(V3['g']['a'][0], V3['g']['b'][0]); vb = complex(V4['g']['a'][0], V4['g']['b'][0]); uu = va / abs(va) + vb / abs(vb)
        if abs(uu) > .05:
            uu = uu.conjugate() / abs(uu); d_ = (round(2 ** 20 * uu.real), round(2 ** 20 * uu.imag)); r3, r4 = MI.reL(d_, V3['g']), MI.reL(d_, V4['g'])
            if r3 > 0 and r4 > 0 and ME.ltMo(E, [(3 * b['i'], 3 * b['j'], 3 * b['k'], (abs(d_[0]) + abs(d_[1])) * up('b') ** 3)], MI.mul(MI.mo(V3, r3), MI.mpow(X, 3)))[0]: return dict(ok=True, way=w1[0] + '/E', c=c, X=X, w1=w1, dE=d_, marg=(1., 1.), why='')
        why.append('w2')
    return dict(ok=False, why='noQ ' + ','.join(sorted(set(why))))

_t = open(__import__('near_home').TWIN + 'ns_label_v2g.py').read(); _a = _t.index('def label_b('); _b = _t.index('\nVOX = [0]', _a); _lb = _t[_a:_b]
_o = "        # window 2 (unchanged)\n"; assert _lb.count(_o) == 1
_lb = _lb.replace(_o, """        if G.get('cone') is not None:
            q_ = coneF(E, b, X, G['cone'])
            if q_ is not None: return dict(ok=True, way=w1[0] + '/F', c=c, w1=w1, X=X, dF=q_['d'], marg=(w1[4], q_['marg']), why='')
""" + _o); exec(compile(_lb, 'label_b_F', 'exec'))
_s4 = _s2
_o = "except EN.Fail as ex: res.append((nm, l, False, 'form ' + str(ex), None)); continue"; assert _s4.count(_o) == 1, _s4.count(_o)
_s4 = _s4.replace(_o, """except EN.Fail as ex:
                    q0 = None
                    if q0 is not None and q0['ok']: (info.setdefault('al', {}).__setitem__((nm, l), TT.cen(LL_['al'])) if info is not None else None); res.append((nm, l, True, '', q0)); continue
                    q1 = noq_label(A, LL_, Ed, zi) if LL_ is not None else None
                    if q1 is not None and q1['ok']: (info.setdefault('al', {}).__setitem__((nm, l), TT.cen(LL_['al'])) if info is not None else None); res.append((nm, l, True, '', q1)); continue
                    if q1 is not None: ex = str(ex) + ' ' + q1['why']
                    res.append((nm, l, False, 'form ' + str(ex) + (' ' + q0['why'] if q0 else ''), None))
                    if first: return res, f + b
                    continue""")
_o = "dict(t0=js(t0), t1=js(t1), T2b=T2b, T3b=T3b)"; assert _s4.count(_o) == 1; _s4 = _s4.replace(_o, "dict(t0=js(t0), t1=js(t1), T2b=T2b, T3b=T3b, cone=cone_forms(A, LL_, Z))")
_o = "                    if q['ok']: c = dict(q, way='o' + q['way'])\n"; assert _s4.count(_o) == 1
_s4 = _s4.replace(_o, _o + """                    else:
                        q0 = root0(A, LL_) if zi == 0 else dict(ok=False, why='')
                        if not q0['ok']: q1 = noq_label(A, LL_, Ed, zi); q0 = q1 if q1['ok'] else dict(q0, why=q0['why'] + ' ' + q1['why'])
                        if q0['ok']: c = q0
                        else: c = dict(c, why=str(c['why']) + ' ' + q0['why'])
""")
_o = "                l = 'z%d%s' % (zi, 'p' if sa > 0 else 'm')\n"; assert _s4.count(_o) == 1
_s4 = _s4.replace(_o, _o + "                LL_ = None\n"); exec(compile(_s4, 'piece_b_root0', 'exec'))
