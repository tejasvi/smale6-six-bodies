import sys, os, json, math, itertools
from fractions import Fraction as Fr
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import tree_v14 as T, tau_count_v5 as C, lab_lean_v1 as LL, refine_v3 as RF
from twin_forms_v1 import M, MQ, W, XG, EN, KT, PH, Dn, rad, js, mok, minv
import twin_forms_v1 as TF
D2, P3, inv = C.D2, C.P3, T.inv; sq = T.sq; cb = T.cb; IX = {0: (1, 4, 5, 6), 1: (2, 5, 7, 8), 2: (3, 6, 8, 9)}
def free(g, vs):
    ix = set(i for v in vs for i in IX[v]); ex = sum(abs(g.a[i]) + abs(g.b[i]) for i in ix); return XG.GQ(g.o, [0 if i in ix else x for i, x in enumerate(g.a)], [0 if i in ix else x for i, x in enumerate(g.b)], g.r + ex)
def lin(v, lo, hi):

    a = [0] * 10; a[0] = int((lo + hi) * Dn / 2 // 1); a[1 + v] = int((hi - lo) * Dn / 2 // 1); return XG.GQ(0, a, [0] * 10, 2)
f30 = lambda x: int(x * 2 ** 30 // 1); c30 = lambda x: -int(-x * 2 ** 30 // 1)
def unit(box, lims):
    p, q = [], []
    for (c, h), (lo, hi) in zip(box, lims): c, h = Fr(c), Fr(h); a, b = (lo * 2 ** 64 - c) / h, (hi * 2 ** 64 - c) / h; p.append((a + b) / 2); q.append((b - a) / 2)
    return tuple(p + q)
def cst_(x):

    n = (Fr(x) * Dn); return XG.GQ(0, [n.numerator // n.denominator] + [0] * 9, [0] * 10, 1)
def mrange(e, S):
    lo = hi = Fr(1)
    for q in range(3): lo *= Fr(S[q][0]) ** e[q]; hi *= Fr(S[q][1]) ** e[q]
    return lo, hi
def cut(r, b): return max(r[0], b[0]), min(r[1], b[1])
def own0(st, sp, S, ref):

    chart, polys, rin, box, sd, cls = st; assert cls == 'mix2'; bx = [((Fr(c) - Fr(h)) / 2 ** 64, (Fr(c) + Fr(h)) / 2 ** 64) for c, h in box]; P0, P1, T3 = cut(mrange(sp['p0'], S), bx[0]), cut(mrange(sp['p1'], S), bx[1]), mrange(tuple(3 * z for z in sp['th']), S); T3 = cut(T3, bx[2])
    if P0[0] >= P0[1] or P1[0] >= P1[1] or T3[0] >= T3[1]: return None
    pc = unit(box, (P0, P1, T3)); E0 = PH.evPh(box, pc); Ls = [lin(q, *S[q]) for q in range(3)]
    def mono(e):
        g = None
        for q in range(3):
            for _ in range(e[q]): g = Ls[q] if g is None else XG.mul(g, Ls[q])
        return g
    F0, F1_ = mono(sp['p0']), mono(sp['p1'])
    def uf(F, R):

        m, w = (R[0] + R[1]) / 2, (R[1] - R[0]) / 2; g = XG.addE(F, cst_(-m)); k = cst_(1 / w); return XG.mul(g, k)
    U0, U1 = uf(F0, P0), uf(F1_, P1); U00, U01, U11 = XG.mul(U0, U0), XG.mul(U0, U1), XG.mul(U1, U1)
    def comp(g):

        r = XG.GQ(g.o, [g.a[0]] + [0] * 9, [g.b[0]] + [0] * 9, g.r)
        for i, u in ((1, U0), (2, U1), (4, U00), (5, U01), (7, U11)):
            if g.a[i] or g.b[i]: r = XG.addE(r, XG.mul(XG.GQ(0, [g.a[i]] + [0] * 9, [g.b[i]] + [0] * 9, 0), u))
        return r
    E0.F1, E0.F2 = F0, F1_; E0.c = {}; M.E = E0; keep0 = keep1 = False
    r = KT.CHARTS[chart](E0, [comp(KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], pc)) for j in range(6)])
    if r is None: raise EN.Fail('ownOK')
    def rl(z): assert z.e[2] == 0; return M(MQ(tuple(z.e[0] * sp['p0'][q] + z.e[1] * sp['p1'][q] for q in range(3)), z.g))
    O, U, Cd = [rl(z) for z in r[0]], rl(r[1]), rl(r[2]); G3 = lin(2, *S[2]); E = KT.EV(tuple(f30(z[0]) for z in S), tuple(c30(z[1]) for z in S), E0.F1 if keep0 else lin(0, *S[0]), E0.F2 if keep1 else lin(1, *S[1]), XG.mul(G3, G3), G3); M.E = E; THX = tuple(sp['th'])
    one = W(1); td = M(MQ(tuple(3 * z for z in THX), XG.gint(1))); it = M(KT.IQ) * td; sg = (lambda z: -z) if sd else (lambda z: z); Pl, Mi = one + it, one - it; P2 = Pl * (U * O[0]) + Mi; Cq = Cd * Mi; R = P2 * inv(Cq)
    if ref: O = RF.refine(O, R, inv(U), Cd * inv(U), ref)
    own0.O = O
    x2 = O[0] * O[0]; x3 = x2 * inv(R * R); iy1 = inv(O[1]); d25 = iy1; d35 = O[2] * iy1; d12, d13, d23 = sg(O[3] * iy1), sg(O[5] * iy1), sg(O[4] * iy1); rho2 = inv(U); rho3 = Cd * rho2
    X2D, X3D = x2 * sq(d25), x3 * sq(d35); FA, FB, FAB = one - X2D, one - X3D, X2D - X3D; Dd = cb(d25) - cb(d35); T1A, T1B, TAB = -((d12 * sq(d25)) * inv(FA)), -((d13 * sq(d35)) * inv(FB)), -((d23 * (sq(d25) * sq(d35))) * inv(FAB)); iD = inv(Dd)
    R5 = ((T1A - T1B) + TAB) * iD; Jm = ((cb(d35) * T1A - cb(d25) * T1B) + TAB) * iD; m1 = inv(Jm); m5 = R5 * m1; m2 = rho2 * m1; m3 = rho3 * m1; c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35)); y2, y3 = inv(X2D), inv(X3D)
    S4 = (((one + rho2) + rho3) + R5) * m1; Y1 = (m2 * c12) * (x2 - y2) + (m3 * c13) * (x3 - y3); Yc = ((Y1 * S4 + m1) + m2 * y2) + m3 * y3
    X = dict(m1=m1, m2=m2, m3=m3, m5=m5, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=one - x2, o3=one - x3, x23=x2 - x3, A2=one - y2, A3=one - y3, Dy=y2 - y3, Y1=Y1, Yc=Yc, z2=-(Cd * x3), a2=inv(O[0]), a3=R * inv(O[0]), dc1=c13 - c12, dc5=-Dd)
    return X, U, O[0], Cd, td, E, rho2, rho3, R5, Jm
DX3 = sorted(itertools.product(range(0, 5), range(0, 5), range(0, 5)), key=sum)[:60]
def choose3(J):

    E, F = J['E'], J['forms']; I = dict(E=E, **{k: F[k] for k in P3.KEYS}); lo = {k: float(P3.M.lowA(F[k]['g'])) for k in P3.KEYS}; up = {k: float(P3.M.upA(F[k]['g'])) for k in P3.KEYS}; bad = [k for k in ('V3F', 'V4F', 'T0F', 'RF') if lo[k] <= 0]
    if bad: return dict(ok=False, why='no lower bound: ' + ' '.join(bad), rel={k: up[k] and round(1 - lo[k] / up[k], 3) for k in bad})
    ex = {k: (F[k]['i'], F[k]['j'], F[k]['k']) for k in P3.KEYS}; h = [E['h%d' % q] / 2 ** 30 for q in (1, 2, 3)]; l = [E['l%d' % q] / 2 ** 30 for q in (1, 2, 3)]
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r + 2. ** -60
    A = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3)); b, V3, V4, T0, T1, T2, T3, R = (ex[k] for k in P3.KEYS); e3 = A((3, b), (-1, V3)); eX0 = A((1, V3), (-1, V4)); best = None; why = {}
    for d in itertools.product((0, 1), repeat=3):
        e2 = tuple(e3[q] // 3 + d[q] for q in range(3)); s1 = sup(A((1, e3), (-3, e2)))
        if math.isinf(s1): why['x2'] = 1; continue
        d1, d2, d3 = sup(A((1, T1), (1, e2), (-1, T0))), sup(A((1, T2), (2, e2), (-1, T0))), sup(A((1, T3), (3, e2), (-1, T0)))
        if math.isinf(d1 + d2 + d3): why['T'] = 1; continue
        for dx in DX3:
            eX = A((1, eX0), (1, dx)); s2 = sup(dx); w0, w1, w3 = sup(A((1, T0), (-1, R), (-2, eX))), sup(A((1, T1), (-1, R), (-1, eX))), sup(A((1, T3), (3, b), (-1, V4), (-1, R), (-3, eX)))
            if math.isinf(w0 + w1 + w3): why['R'] = 1; continue
            for n in range(1, 40):
                c = lo['V3F'] / (up['V4F'] * s2) * 2. ** -n; gap = lo['V3F'] - up['V4F'] * c * s2; mW = lo['RF'] / (up['T0F'] * w0 / c ** 2 + up['T1F'] * w1 / c + up['T3F'] * up['bF'] ** 3 / lo['V4F'] * w3 / c ** 3)
                c2 = (up['bF'] ** 3 * s1 / gap) ** (1 / 3); f = lambda z: lo['T0F'] / (up['T1F'] * z * d1 + up['T2F'] * z * z * d2 + up['T3F'] * z ** 3 * d3); k = max(1.01, min(4., max(f(c2 * 1.01), 1e-9) ** .25)); z = c2 * k; m = min(mW, f(z), k ** 3)
                if best is None or m > best[0] * 1.02: best = (m, e2, z, eX, c, mW, f(z), k ** 3)
                if mW <= 1: break
    if best is None: return dict(ok=False, why='no uniform monomials ' + ' '.join(why), rel={}, marg=0.)
    m, e2, z, eX, c, mW, mD, mB = best; I['x4'] = e2 + (Fr(z).limit_denominator(2 ** 40) if z > 1e-9 else Fr(z),); X = eX + (Fr(c),); ok, mg = P3.chkE(I, X); return dict(ok=ok, why='' if ok else 'size', marg=min(mg), mg=[float(q) for q in mg], est=(mB, mD, mW), x2=I['x4'], X=X)
import general_test_v1 as GT
def chooseV(J):

    E, F = J['E'], J['forms']; lo = {k: float(P3.M.lowA(F[k]['g'])) for k in F}; up = {k: float(P3.M.upA(F[k]['g'])) for k in F}; bad = [k for k in ('V3F', 'V4F', 'R0F', 'RF') if lo[k] <= 0]
    if bad: return dict(ok=False, why='no lower bound ' + ' '.join('%s %.3g' % (k, 1 - lo[k] / up[k]) for k in bad))
    ex = {k: (F[k]['i'], F[k]['j'], F[k]['k']) for k in F}; h = [E['h%d' % q] / 2 ** 30 for q in (1, 2, 3)]; l = [E['l%d' % q] / 2 ** 30 for q in (1, 2, 3)]
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r + 2. ** -60
    A = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3)); b, V3, V4, T0, T1, T2, T3, R, R0, R1 = (ex[k] for k in ('bF', 'V3F', 'V4F', 'T0F', 'T1F', 'T2F', 'T3F', 'RF', 'R0F', 'R1F')); eX0 = A((1, V3), (-1, V4)); best = None; why = {}
    for d in itertools.product((0, 1), repeat=3):
        ek = tuple(-(V3[q] // 3) - d[q] for q in range(3)); s1 = sup(A((-1, V3), (-3, ek)))
        if math.isinf(s1): why['k'] = 1; continue
        a1, a2, a3 = sup(A((1, R1), (1, ek), (1, b), (-1, R0))), sup(A((1, T2), (2, ek), (1, b), (-1, R0))), sup(A((1, T3), (3, ek), (2, b), (-1, R0)))
        if math.isinf(a1 + a2 + a3): why['T'] = 1; continue
        for dx in DX3:
            eX = A((1, eX0), (1, dx)); s2 = sup(dx); w0, w1, w3 = sup(A((1, T0), (-1, R), (-2, eX))), sup(A((1, T1), (-1, R), (-1, eX))), sup(A((1, T3), (3, b), (-1, V4), (-1, R), (-3, eX)))
            if math.isinf(w0 + w1 + w3): why['R'] = 1; continue
            for n in range(1, 40):
                c = lo['V3F'] / (up['V4F'] * s2) * 2. ** -n; gap = lo['V3F'] - up['V4F'] * c * s2; mW = lo['RF'] / (up['T0F'] * w0 / c ** 2 + up['T1F'] * w1 / c + up['T3F'] * up['bF'] ** 3 / lo['V4F'] * w3 / c ** 3); k0 = (s1 / gap) ** (1 / 3)
                f = lambda z: lo['R0F'] / (up['bF'] * (up['R1F'] * z * a1 + up['T2F'] * z * z * a2 + up['T3F'] * z ** 3 * up['bF'] * a3) + 1e-300); kk = max(1.01, min(4., max(f(k0 * 1.01), 1e-9) ** .25)); z = k0 * kk; m = min(mW, f(z), kk ** 3)
                if best is None or m > best[0] * 1.02: best = (m, ek, z, eX, c, kk ** 3, f(z), mW)
                if mW <= 1: break
    if best is None: return dict(ok=False, why='no uniform monomials ' + ' '.join(why))
    m, ek, z, eX, c, mB, mD, mW = best; return dict(ok=m > 1.02, why='' if m > 1.02 else 'size', marg=m, mg=[mB, mD, mW], x2=ek + (Fr(z).limit_denominator(2 ** 40) if z > 1e-9 else Fr(z),), X=eX + (Fr(c),))
def eval0(st, sp, S, ref=0, allz=False, gen=True):
    out = dict(sign=None, elim=dict(ok=False, why='', marg=0., n=0))
    try:
        r0 = own0(st, sp, S, ref)
        if r0 is None: out['elim'].update(ok=True, why='empty', marg=9.); return out
        X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = r0
    except EN.Fail as e: out['elim']['why'] = 'block %.3g' % getattr(e, 'rel', -1); return out
    el = out['elim']; env = C.block2(X, rho2, rho3, R5, Jm); r5 = env['r5'] if 'r5' in env else R5; g = min((R5, r5), key=lambda m: sum(rad(m))).x.g; out['e5'] = r5.x.e
    im = lambda g: (g.b[0] / Dn, (sum(abs(z) for z in g.b[1:]) + g.r) / Dn, g.a[0] / Dn); out['sign'] = im(g); best = None; wb = None
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail as e: r_ = getattr(e, 'rel', 50.); wb = r_ if wb is None else min(wb, r_); continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if best is None or s < best[0]: best = (s, f, b, n, P_)
    if best is None: el['why'] = 'no network %.3g' % (wb or -1); return out
    _, f, b, n, P_ = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL['mix2']; el['fb'] = f + b
    if not mok(A['r5'].x): el['why'] = 'm5 %.3g' % sum(rad(A['r5'])); return out
    lits = {}; mn = math.inf; bad = []
    for sb, sc in chs:
        try: LB = LL.Lab(E, td)
        except EN.Fail as e: el['why'] = 'theta'; return out
        for zi in range(3):
            for pos in (True, False):
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                except EN.Fail as e: bad.append('z%d%s inverse %.3g' % (zi, '+' if pos else '-', getattr(e, 'rel', -1))); mn = 0; continue
                J = dict(E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]), forms=dict(bF=js(Z['b']), V3F=js(Z['V3']), V4F=js(Z['V4']), T0F=js(Z['T0']), T1F=js(Z['T1']), T2F=js(Z['T2']), T3F=js(Z['T3']), RF=js(Z['R']))); r_ = choose3(J); way = 'E'
                if not r_['ok'] and gen:
                    a2j = Z['al2'] * A['j']; J['forms'].update(R0F=js((9 * (Z['Yr'] * Z['U'])) * a2j), R1F=js((9 * (Z['fY'] * Z['Wt'])) * a2j)); rv = chooseV(J)
                    if rv['ok']: r_, way = rv, 'V'
                    else:
                        try: g_ = GT.general(J)
                        except Exception as e_: g_ = dict(ok=False, why='exc ' + repr(e_)[:40])
                        if g_['ok']: r_, way = dict(ok=True, marg=max(1.01, min([float(q) for q in g_['marg'] if q] or [1.01])), x2=g_['x2'], X=g_['X'], g=g_), 'G ' + g_['way']
                        else: r_ = dict(r_, why=r_['why'] + ' | V ' + rv['why'] + ' ' + ' '.join('%.2g' % q for q in rv.get('mg', ())) + ' | ' + g_['why'])
                out.setdefault('ways', []).append(way if r_['ok'] else 'x')
                if allz: out.setdefault('forms', {})['z%d%s' % (zi, '+' if pos else '-')] = {k: (tuple(Z[k].x.e), abs(complex(Z[k].x.g.a[0], Z[k].x.g.b[0])) / Dn, (Z[k].x.g.linL() + Z[k].x.g.linQ()) / Dn, Z[k].x.g.r / Dn) for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3', 'R')}
                if not r_['ok']: bad.append('z%d%s %s %s' % (zi, '+' if pos else '-', r_['why'], ' '.join('%.3g' % q for q in r_.get('mg', [])) or json.dumps(r_.get('rel')))); mn = min(mn, float(r_.get('marg', 0))); continue
                mn = min(mn, float(r_['marg'])); lits['%d%d%d' % (sb > 0, zi, pos)] = [[str(q) for q in r_['x2']], [str(q) for q in r_['X']]]
    el.update(ok=not bad, why='; '.join(bad), marg=mn, lits=lits); return out
def load(line):
    z = line.split(); polys, rin, box = XG.parse(PH.section(z[4], z[0])); return (z[2], polys, rin, box, z[1] == 'B', z[6])
