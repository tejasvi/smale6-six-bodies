import sys, os, json, math, cmath, time, itertools, multiprocessing as mp
from fractions import Fraction as Fr
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import twin_forms_v1 as T; from twin_forms_v1 import *; import defs2_v1 as D2; import pt3_mirror_v4e as P3
src = open(os.path.join(H, 'twin3e_v3.py')).read(); a = src.index('def score('); b = src.index('def setup('); exec(src[a:b])
bs_ = open(os.path.join(H, 'twin_forms_v1.py')).read(); a = bs_.index('def bf(box'); b = bs_.index('def net(X, f):'); G_ = dict(T.__dict__); exec(bs_[a:b].replace('MQ((0, 0, 0), KT.tdP(box[2][0], box[2][1], p))', 'TDQ'), G_); bf_ = G_['bf']
_pb = KT.PF.pieceB
def _drop(*a):

    g = _pb(*a); ix = (3, 6, 8, 9); ex_ = sum(abs(g.a[i]) + abs(g.b[i]) for i in ix); return XG.GQ(g.o, [0 if i in ix else x for i, x in enumerate(g.a)], [0 if i in ix else x for i, x in enumerate(g.b)], g.r + ex_)
KT.PF.pieceB = _drop
CL = dict(mix2=(-1, -1, [(-1, 1)]), mix1=(-1, 1, [(-1, -1), (1, 1)]), mix3=(1, -1, [(1, 1), (-1, -1)]))
def const(z, r): return XG.GQ(0, [round(z.real * Dn)] + [0] * 9, [round(z.imag * Dn)] + [0] * 9, int(math.ceil(r * Dn)) + 2)
def cz(g, i): return complex(g.a[i], g.b[i]) / Dn
def cube_root(F):

    e, g = F.x.e, F.x.g
    if any(z % 3 for z in e): raise EN.Fail('exponent of theta^3')
    c0 = g.a[0] / Dn; L = sum(abs(g.a[i]) for i in range(1, 10)) / Dn + g.r / Dn
    if L >= .9 * abs(c0): raise EN.Fail('theta^3 meets 0')
    T0 = math.copysign(abs(c0) ** (1 / 3), c0); q = 3 * T0 * T0; rem = L * L / (9 * abs(T0) ** 5) * (1 - L / abs(c0)) ** (-5 / 3)
    return M(MQ(tuple(z // 3 for z in e), XG.GQ(0, [round(T0 * Dn)] + [round(g.a[i] / q) for i in range(1, 10)], [0] * 10, int(math.ceil((g.r / Dn / q + rem) * 1.0001 * Dn)) + 12)))
def sq_root(W0, s):
    e, g = W0.x.e, W0.x.g
    if any(e): raise EN.Fail('exponent of (theta alpha)^2')
    z0 = cz(g, 0); L = sum(abs(cz(g, i)) for i in range(1, 10)) + g.r / Dn
    if L >= .9 * abs(z0): raise EN.Fail('theta alpha meets 0')
    s0 = s * cmath.sqrt(z0); rem = L * L / (8 * abs(s0) ** 3) * (1 - L / abs(z0)) ** -1.5; co = [cz(g, i) / (2 * s0) for i in range(1, 10)]
    return M(MQ((0, 0, 0), XG.GQ(0, [round(s0.real * Dn)] + [round(z.real * Dn) for z in co], [round(s0.imag * Dn)] + [round(z.imag * Dn) for z in co], int(math.ceil((g.r / Dn / (2 * abs(s0)) + rem) * 1.0001 * Dn)) + 12)))
class Miss(EN.Fail):
    def __init__(s, why, w=None): EN.Fail.__init__(s, why); s.w = w
def weights(g):

    a, b = g["a"], g["b"]; c = [math.hypot(a[i], b[i]) for i in range(10)]; return (c[1] + c[4] + (c[5] + c[6]) / 2, c[2] + c[7] + (c[5] + c[8]) / 2, c[3] + c[9] + (c[6] + c[8]) / 2)
DXS = sorted(itertools.product(range(0, 7), repeat=2), key=sum)
def choose2(J):

    E, F = J['E'], J['forms']; I = dict(E=E, **{k: F[k] for k in P3.KEYS}); lo = {k: float(P3.M.lowA(F[k]['g'])) for k in P3.KEYS}; up = {k: float(P3.M.upA(F[k]['g'])) for k in P3.KEYS}; bad = [k for k in ('V3F', 'V4F', 'T0F', 'RF') if lo[k] <= 0]
    if bad: return dict(ok=False, why='no lower bound: ' + ' '.join(bad), rel={k: up[k] and round(1 - lo[k] / up[k], 3) for k in bad}, w=weights(F[bad[-1]]["g"]))
    ex = {k: (F[k]['i'], F[k]['j'], F[k]['k']) for k in P3.KEYS}; h = [E['h%d' % q] / 2 ** 30 for q in (1, 2, 3)]; l = [E['l%d' % q] / 2 ** 30 for q in (1, 2, 3)]
    def sup(e):
        r = 1.
        for q in range(3):
            if e[q] > 0: r *= h[q] ** e[q]
            elif e[q] < 0:
                if l[q] <= 0: return math.inf
                r *= l[q] ** e[q]
        return r + 2. ** -60
    A = lambda *v: tuple(sum(c * z[q] for c, z in v) for q in range(3)); b, V3, V4, T0, T1, T2, T3, R = (ex[k] for k in P3.KEYS); e3 = A((3, b), (-1, V3)); eX0 = A((1, V3), (-1, V4)); best = None
    for d in itertools.product((0, 1), repeat=2):
        e2 = (e3[0] // 3 + d[0], e3[1] // 3 + d[1], e3[2] // 3); s1 = sup(A((1, e3), (-3, e2)))
        if math.isinf(s1): continue
        for dx in DXS:
            eX = (eX0[0] + dx[0], eX0[1] + dx[1], eX0[2]); s2 = sup(dx + (0,)); w0, w1, w3 = sup(A((1, T0), (-1, R), (-2, eX))), sup(A((1, T1), (-1, R), (-1, eX))), sup(A((1, T3), (3, b), (-1, V4), (-1, R), (-3, eX)))
            if math.isinf(w0 + w1 + w3): continue
            d1, d2, d3 = sup(A((1, T1), (1, e2), (-1, T0))), sup(A((1, T2), (2, e2), (-1, T0))), sup(A((1, T3), (3, e2), (-1, T0)))
            if math.isinf(d1 + d2 + d3): continue
            for n in range(1, 40):
                c = lo['V3F'] / (up['V4F'] * s2) * 2. ** -n; gap = lo['V3F'] - up['V4F'] * c * s2; mW = lo['RF'] / (up['T0F'] * w0 / c ** 2 + up['T1F'] * w1 / c + up['T3F'] * up['bF'] ** 3 / lo['V4F'] * w3 / c ** 3)
                if mW <= 1: break
                c2 = (up['bF'] ** 3 * s1 / gap) ** (1 / 3); mB = 1.
                f = lambda z: lo['T0F'] / (up['T1F'] * z * d1 + up['T2F'] * z * z * d2 + up['T3F'] * z ** 3 * d3)
                if f(c2 * 1.01) <= 1: continue
                k = min(4., (f(c2 * 1.01)) ** .25); z = c2 * max(1.01, k); m = min(mW, f(z), max(1.01, k) ** 3)
                if m > 1.05 and (best is None or m > best[0] * 1.5):
                    best = (m, e2, z, eX, c); I["x4"] = e2 + (Fr(z).limit_denominator(2 ** 40) if z > 1e-9 else Fr(z),); X = eX + (Fr(c),); ok, mg = P3.chkE(I, X)
                    if ok: return dict(ok=True, why="", marg=min(mg), x2=I["x4"], X=X)
    if best is None: return dict(ok=False, why='no cut', rel={})
    m, e2, z, eX, c = best; I['x4'] = e2 + (Fr(z).limit_denominator(2 ** 40) if z > 1e-9 else Fr(z),); X = eX + (Fr(c),); ok, mg = P3.chkE(I, X); return dict(ok=ok, why='' if ok else 'exact test', marg=min(mg), x2=I['x4'], X=X)
def piece(st, pc, tau, second=True):

    chart, polys, rin, box, sd, cls = st; neg = chart.startswith(('ChartSNCmx2', 'ChartSNCmx3')); tl, th = tau; tg = XG.GQ(0, [round((tl + th) / 2 * Dn), 0, 0, round((th - tl) / 2 * Dn)] + [0] * 6, [0] * 10, 4); G_['TDQ'] = MQ((3, 3, 0), tg)
    X, td, E = bf_(box, polys, rin, chart, sd, cls, pc); M.E = E; r = KT.CHARTS[chart](E, [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], pc) for j in range(6)]); O0, U, Cd = M(r[0][0]), M(r[1]), M(r[2]); rho2 = inv(U); rho3 = Cd * rho2; sq = lambda z: z * z; cb = lambda z: (z * z) * z; one = W(1)
    d12, d13, d23, d25, d35 = (X[k] for k in ('d12', 'd13', 'd23', 'd25', 'd35')); FA_, FB_, FAB = one - X['x2'] * sq(d25), one - X['x3'] * sq(d35), X['x2'] * sq(d25) - X['x3'] * sq(d35); iD = inv(cb(d25) - cb(d35))
    T1A, T1B, TAB = -((d12 * sq(d25)) * inv(FA_)), -((d13 * sq(d35)) * inv(FB_)), -((d23 * (sq(d25) * sq(d35))) * inv(FAB)); R5 = ((T1A - T1B) + TAB) * iD; Jm = ((cb(d35) * T1A - cb(d25) * T1B) + TAB) * iD; env = block2(X, rho2, rho3, R5, Jm); best = None
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = netw(env, f, b)
        except EN.Fail: continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if best is None or s < best[0]: best = (s, f, b, n, P_)
    if best is None: raise EN.Fail('no network')
    _, f, b, n, P_ = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = CL[cls]; IQ_ = M(KT.IQ); w = U * O0; m = one - IQ_ * td; mn = math.inf
    for ci, (sb, sc) in enumerate(chs if second else chs[:1]):
        if ci == 0: F = -td if neg else td
        elif cls == 'mix1': F = (IQ_ * (m * w) - td) * inv(one + m * w)
        else: F = -(td + IQ_ * w) * inv(one - (IQ_ * td) * w)
        th_ = cube_root(F); t2 = th_ * th_; t3 = t2 * th_
        for zi, ze in enumerate((1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))):
            zf = W(1) if zi == 0 else M(MQ((0, 0, 0), XG.GQ(0, [round(ze.real * Dn)] + [0] * 9, [round(ze.imag * Dn)] + [0] * 9, 2))); W0 = (one + t2) * (zf + t2)
            for sa in (1, -1):
                L = dict(R3=IQ_ * inv(t3), ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=sq_root(W0, sa) * inv(th_), ze=zf, rK=inv(t2)); Z = ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                J = dict(E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]), forms=dict(bF=js(Z['b']), V3F=js(Z['V3']), V4F=js(Z['V4']), T0F=js(Z['T0']), T1F=js(Z['T1']), T2F=js(Z['T2']), T3F=js(Z['T3']), RF=js(Z['R']))); J['forms'] = {k: dict(v, g=dict(v['g'])) for k, v in J['forms'].items()}; r_ = choose2(J)
                if not r_['ok']: raise Miss('%s z%d%s %s %s' % ('own' if ci == 0 else 'second', zi, '+' if sa > 0 else '-', r_['why'], json.dumps(r_.get("rel", {}))), r_.get("w"))
                mn = min(mn, r_['marg'])
    return mn
def mk(box, lo0, hi0, lo1, hi1, t1):
    p = []; q = []
    for (c, h_), lo, hi in zip(box, (lo0, lo1, Fr(0)), (hi0, hi1, t1)): c, h_ = Fr(c), Fr(h_); a_ = (lo * 2 ** 64 - c) / h_; b_ = (hi * 2 ** 64 - c) / h_; p.append((a_ + b_) / 2); q.append((b_ - a_) / 2)
    return tuple(p + q)
def side(a):
    line, tau, DM = a; z = line.split(); cell, sd, chart, path, cls = z[0], z[1], z[2], z[4], z[6]; t0 = time.time()
    try:
        polys, rin, box = XG.parse(PH.section(path, cell)); st = (chart, polys, rin, box, sd == 'B', cls); B = [((Fr(c) - Fr(h)) / 2 ** 64, (Fr(c) + Fr(h)) / 2 ** 64) for c, h in box]; tm = B[2][1]; R = dict(cell=cell, side=sd, chart=chart, cls=cls, closed=0, open=0, why={}, marg=1e99, vol=0.); tot = float((B[0][1] - B[0][0]) * (B[1][1] - B[1][0])); op = []
        def go(l0, h0, l1, h1, d, tb):
            t1 = min(tm, Fr(tb[1]) * h0 ** 3 * h1 ** 3)
            try: m_ = piece(st, mk(box, l0, h0, l1, h1, t1), tb); R['closed'] += 1; R['marg'] = min(R['marg'], m_); return
            except EN.Fail as e: why, w_ = str(e), getattr(e, "w", None)
            except ZeroDivisionError: why, w_ = "zero division", None
            if d >= DM: R['open'] += 1; R['why'][why[:60]] = R['why'].get(why[:60], 0) + 1; R['vol'] += float((h0 - l0) * (h1 - l1)) / tot; op.append([float(l0), float(h0), float(l1), float(h1), tb[0], tb[1]]); return
            if w_ and w_[2] >= max(w_[0], w_[1]): tm_ = (tb[0] + tb[1]) / 2; go(l0, h0, l1, h1, d + 1, (tb[0], tm_)); go(l0, h0, l1, h1, d + 1, (tm_, tb[1])); return
            if w_:
                if w_[0] >= w_[1]: m0 = (l0 + h0) / 2; go(l0, m0, l1, h1, d + 1, tb); go(m0, h0, l1, h1, d + 1, tb)
                else: m1 = (l1 + h1) / 2; go(l0, h0, l1, m1, d + 1, tb); go(l0, h0, m1, h1, d + 1, tb)
                return
            r0 = float(h0 / l0) if l0 > 0 else 1e9 if l0 == 0 and h0 > B[0][1] / 8 else 1.5; r1 = float(h1 / l1) if l1 > 0 else 1e9 if h1 > B[1][1] / 8 else 1.5
            if r0 >= r1: m0 = (l0 + h0) / 2; go(l0, m0, l1, h1, d + 1, tb); go(m0, h0, l1, h1, d + 1, tb)
            else: m1 = (l1 + h1) / 2; go(l0, h0, l1, m1, d + 1, tb); go(l0, h0, m1, h1, d + 1, tb)
        go(B[0][0], B[0][1], B[1][0], B[1][1], 0, tau); R['first_open'] = op[:6]; R['box'] = [float(z_) for x in B for z_ in x]; R['sec'] = round(time.time() - t0, 1); return R
    except Exception as e: return dict(cell=cell, side=sd, chart=chart, error=repr(e)[:300])
if __name__ == '__main__':
    lst, out, NP, tl, th, DM = sys.argv[1], sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]); L = [l for l in open(lst) if l.strip()]; sk, sp_ = (int(sys.argv[7]), int(sys.argv[8])) if len(sys.argv) > 8 else (0, 1); L = L[sk::sp_]
    with mp.get_context('fork').Pool(NP) as pool, open(out, 'a') as f:
        for r in pool.imap_unordered(side, [(l, (tl, th), DM) for l in L]): f.write(json.dumps(r) + '\n'); f.flush()
    print('done', len(L))
