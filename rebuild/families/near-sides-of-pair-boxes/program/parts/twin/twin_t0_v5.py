






import sys, os, math, cmath, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import twin3e_v3 as TW
import twin_forms_v1 as T
import defs2_v1 as D2
from twin_forms_v1 import M, MQ, W, EN, KT, XG, PH, Fr, Dn, inv, minv, mneg, cen, rad, js
import refine_v3 as RF, general_test_v1 as GT
import pt3_mirror_v4e as ME
import pt3_mirror_v1 as MI

REF = int(os.environ.get("T0REF", "3")); LOG = []
LIVE = {'mix1': ((-1, -1, 'own'), (1, 1, 'snd')), 'mix3': ((1, 1, 'own'), (-1, -1, 'snd')), 'mix2': ((-1, 1, 'own'),)}
EPS = {'mix2': (-1, -1), 'mix1': (-1, 1), 'mix3': (1, -1)}


def gq(z, r):
    return XG.GQ(0, [round(z.real * Dn)] + [0] * 9, [round(z.imag * Dn)] + [0] * 9, int(math.ceil(r * Dn)) + 3)


def bf_t0(box, polys, rin, chart, sd, cls, p, tau1, tau2):
    0
    E = PH.evPh(box, p); M.E = E
    X = [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], tuple(p)) for j in range(6)]
    r = KT.CHARTS[chart](E, X)
    if r is None:
        raise EN.Fail('ownOK')
    O, U, Cd = [M(z) for z in r[0]], M(r[1]), M(r[2]); one = W(1)
    sT = -1 if chart.startswith(('ChartSNCmx2', 'ChartSNCmx3')) else 1
    td = M(MQ((3, 3, 0), gq(complex(sT * (tau1 + tau2) / 2), (tau2 - tau1) / 2)))
    it = M(KT.IQ) * td; sg = (lambda z: -z) if sd else (lambda z: z); Pl, Mi = one + it, one - it
    if cls == 'mix2': P2 = Pl * (U * O[0]) + Mi; Cq = Cd * Mi
    elif cls == 'mix1': P2 = Mi * (U * O[0]) + Pl; Cq = Cd * Mi
    else: P2 = (U * O[0] + one) * Mi; Cq = Cd * Pl
    R = P2 * inv(Cq)
    if REF:
        O = RF.refine(O, R, inv(U), Cd * inv(U), REF, LOG)
    x2 = O[0] * O[0]; x3 = x2 * inv(R * R); iy1 = inv(O[1]); d25 = iy1; d35 = O[2] * iy1
    d12, d13, d23 = sg(O[3] * iy1), sg(O[5] * iy1), sg(O[4] * iy1); sq = lambda z: z * z; cb = lambda z: (z * z) * z; rho2 = inv(U); rho3 = Cd * rho2
    X2D, X3D = x2 * sq(d25), x3 * sq(d35); FA, FB, FAB = one - X2D, one - X3D, X2D - X3D; Dd = cb(d25) - cb(d35)
    T1A, T1B, TAB = -((d12 * sq(d25)) * inv(FA)), -((d13 * sq(d35)) * inv(FB)), -((d23 * (sq(d25) * sq(d35))) * inv(FAB)); iD = inv(Dd)
    R5 = ((T1A - T1B) + TAB) * iD; Im1 = ((cb(d35) * T1A - cb(d25) * T1B) + TAB) * iD
    m1 = inv(Im1); m5 = R5 * m1; m2 = rho2 * m1; m3 = rho3 * m1; c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35)); y2, y3 = inv(X2D), inv(X3D)
    S4 = (((one + rho2) + rho3) + R5) * m1; Y1 = (m2 * c12) * (x2 - y2) + (m3 * c13) * (x3 - y3); Yc = ((Y1 * S4 + m1) + m2 * y2) + m3 * y3
    B = dict(m1=m1, m2=m2, m3=m3, m5=m5, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=one - x2, o3=one - x3, x23=x2 - x3,
             A2=one - y2, A3=one - y3, Dy=y2 - y3, Y1=Y1, Yc=Yc, z2=-(Cd * x3), a2=inv(O[0]), a3=R * inv(O[0]), dc1=c13 - c12, dc5=-Dd)
    return B, td, E, U * O[0], rho2, rho3, R5, Im1


def cbrt_form(F):
    0
    e, g = F.x.e, F.x.g
    if any(k % 3 for k in e):
        raise EN.Fail('theta^3 exponents %s' % (e,))
    a0 = g.a[0] / Dn
    if a0 == 0:
        raise EN.Fail('theta^3 centre 0')
    big = (g.r + sum(math.hypot(g.a[q], g.b[q]) for q in range(1, 10)) + abs(g.b[0])) / Dn / abs(a0)
    if big >= .9:
        raise EN.Fail('theta^3 radius %.2f' % big)
    tc = math.copysign(abs(a0) ** (1 / 3), a0); k = tc / (3 * a0)

    rem = abs(tc) * big ** 2 / 9 * (1 - big) ** (-5 / 3)
    A = [round(tc * Dn)] + [round(g.a[q] * k) for q in range(1, 10)]
    r = int(math.ceil(g.r * abs(k) + abs(g.b[0]) * abs(k) + sum(abs(g.b[q]) for q in range(1, 10)) * abs(k) + rem * Dn)) + 12
    return M(MQ(tuple(v // 3 for v in e), XG.GQ(0, A, [0] * 10, r))), big


def umax(th):
    E, e, g = M.E, th.x.e, th.x.g
    up = (abs(g.a[0]) + sum(abs(z) for z in g.a[1:]) + g.r) / Dn
    return (up * (E.h[0] / 2 ** 30) ** e[0] * (E.h[1] / 2 ** 30) ** e[1]) ** 2


def labels(cls, td, Wf):
    one = W(1); I = M(KT.IQ); m = one - I * td
    for sb, sc, nm in LIVE[cls]:
        if nm == 'own':
            F = td if cls == 'mix2' else -td
        elif cls == 'mix1':
            F = (I * (m * Wf) - td) * inv(one + m * Wf)
        else:
            F = -((td + I * Wf) * inv(one - I * (td * Wf)))
        yield sb, sc, nm, F


def alpha(th, ze, sa):
    u = umax(th); c = cmath.sqrt(ze)
    f = lambda x: cmath.sqrt((1 + x) * (ze + x)); s0 = f(u / 2); s0 = s0 if abs(s0 - c) < abs(s0 + c) else -s0
    r = max(abs((f(u * k / 40) if abs(f(u * k / 40) - s0) < abs(f(u * k / 40) + s0) else -f(u * k / 40)) - s0) for k in range(41)) * 1.05 + 1e-15
    return inv(th) * M(MQ((0, 0, 0), gq(sa * s0, r)))


def choose0(J):
    0
    E, F = J['E'], J['forms']; I = dict(E=E, **{k: F[k] for k in ME.KEYS})
    low = {k: MI.lowA(F[k]['g']) for k in ('V3F', 'V4F', 'RF')}
    bad = [k for k, v in low.items() if v <= 0]
    if bad:
        return dict(ok=False, why='no lower bound: ' + ' '.join(bad), marg=(0, 0, 0))
    z0 = [E['l%d' % q] == 0 for q in (1, 2, 3)]
    sc = [(E['h%d' % q] if z0[q - 1] else math.sqrt(E['l%d' % q] * E['h%d' % q])) / 2 ** 30 for q in (1, 2, 3)]
    mon = lambda e: sc[0] ** e[0] * sc[1] ** e[1] * sc[2] ** e[2]
    ex = lambda f: (f['i'], f['j'], f['k']); b, V3, V4 = F['bF'], F['V3F'], F['V4F']
    val = lambda f: mon(ex(f)) * complex(f['g']['a'][0], f['g']['b'][0]) / MI.D
    eX = tuple(a - c for a, c in zip(ex(V3), ex(V4)))
    n3 = [3 * a - c for a, c in zip(ex(b), ex(V3))]
    v3, v4, bu, bl, v3u = low['V3F'], MI.upA(V4['g']), MI.upA(b['g']), MI.lowA(b['g']), MI.upA(V3['g'])

    def mo_of(x, e, up):
        q = x / mon(e); k = math.floor(math.log2(q)) - 30
        return e + (Fr((math.ceil if up else math.floor)(q / 2.0 ** k)) * Fr(2) ** k,)

    def window1(xl, xu, e, depth=4):
        0
        def seg(lo, hi):
            xm = math.sqrt(float(lo[3]) * float(hi[3])) * mon(e); zs = [val(F['T%dF' % n]) * xm ** n for n in range(4)]; z = sum(zs)
            if z == 0: return None
            u = z.conjugate() / abs(z); nb = max(range(4), key=lambda n: abs(zs[n])); f = F['T%dF' % nb]
            return dict(lo=lo, hi=hi, isB=True, d=(round(2 ** 20 * u.real), round(2 ** 20 * u.imag)), R=(f['i'] + nb * lo[0], f['j'] + nb * lo[1], f['k'] + nb * lo[2]))
        def cov(lo, hi, k):
            s = seg(lo, hi)
            if s is not None and MI.segOK(I, s, True) is True: return [s]
            if k == 0: return None
            m = e + (Fr(math.floor(math.sqrt(float(lo[3]) * float(hi[3])) * 2.0 ** (40 - math.floor(math.log2(float(lo[3])))))) * Fr(2) ** (math.floor(math.log2(float(lo[3]))) - 40),)
            a = cov(lo, m, k - 1)
            c = cov(m, hi, k - 1) if a else None
            return a + c if a and c else None
        return cov(xl, xu, depth)

    best, last = None, None
    for up in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)):
        if any(u and not z for u, z in zip(up, z0)): continue
        e2 = tuple((n // 3 if z else round(n / 3)) + d for n, z, d in zip(n3, z0, up))
        for c in (1 / 2, 1 / 4, 1 / 8, 1 / 16, 1 / 32, 1 / 64, 1 / 256, 1 / 1024, 3 / 4):
            X = eX + (Fr(int(float(v3 / v4) * c * 2 ** 40), 2 ** 40) if float(v3 / v4) * c > 1e-6 else Fr(float(v3 / v4) * c),)
            gap = float(v3) * mon(ex(V3)) * (1 - c); xu = (float(bu) ** 3 * mon(ex(b)) ** 3 / gap) ** (1 / 3)
            if MI.lowA(F['T0F']['g']) > 0:
                for sl in (1.02, 1.2, 2.0, 8.0, 64.0):
                    I['x4'] = mo_of(xu * sl, e2, True); ok, mg = ME.chkE(I, X); last = mg if last is None or sum(z > 1 for z in mg) >= sum(z > 1 for z in last) else last
                    if ok and (best is None or min(mg) > best[0]): best = (min(mg), c, sl, I['x4'], X, mg, 'T0', None, None)
                    if ok: break
            if best is None and bl > 0:
                I['x4'] = mo_of(xu * 1.02, e2, True); ok, mg = ME.chkE(I, X)
                if mg[0] > 1 and mg[2] > 1:
                    xl = float(bl) * mon(ex(b)) / (float(v3u) * mon(ex(V3)) * (1 + c)) ** (1 / 3) * .98; I['x1'] = mo_of(xl, e2, False)
                    pA = [MI.mul(MI.mo(V3, MI.upA(V3['g'])), MI.mpow(I['x1'], 3)), MI.mul(MI.mo(V4, MI.upA(V4['g'])), MI.mpow(I['x1'], 4))]; k = tuple(3 * z for z in ex(b))
                    if MI.nnQ(E, k[0], k[1], k[2], pA) and MI.topQ(E, k[0], k[1], k[2], pA) < bl ** 3:
                        sg = window1(I['x1'], I['x4'], e2)
                        if sg: best = (min(mg[0], mg[2]), c, 1.02, I['x4'], X, mg, 'H%d' % len(sg), I['x1'], sg)
    if best is None:
        return dict(ok=False, why='no cut (first, T0, R): %.2g %.2g %.2g' % (last or (0, 0, 0)), marg=last or (0, 0, 0))
    return dict(ok=True, marg=best[5], c=best[1], sl=best[2], x2=best[3], X=best[4], why='', way=best[6], x1=best[7], segs=best[8])


def run(sec, chart, side, cls, rng, thi, tau, fbs, out=None, tag='', verbose=False):
    polys, rin, box = XG.parse(open(sec).read()); pc_m, pc_h = [], []
    for (lo, hi), (c, h) in zip((rng[0], rng[1], (Fr(0), Fr(thi))), box):
        c, h = Fr(c), Fr(h); a, b = Fr(lo) * 2 ** 64, Fr(hi) * 2 ** 64; a, b = max(a, c - h), min(b, c + h); pc_m.append(((a + b) / 2 - c) / h); pc_h.append((b - a) / 2 / h)
    pc = tuple(pc_m + pc_h); T.CS = [Fr(c + h * m, 2 ** 64) for m, (c, h) in zip(pc_m, [(Fr(a), Fr(b)) for a, b in box])]
    B, td, E, Wf, rho2, rho3, R5, J = bf_t0(box, polys, rin, chart, side == 'B', cls, pc, tau[0], tau[1])
    env = TW.block2(B, rho2, rho3, R5, J); best = None; fails = []
    for f, b in fbs:
        try: n, P = TW.netw(env, f, b)
        except EN.Fail as ex: fails.append(f + b); continue
        s = max(rad(n['Q'])[0] + rad(n['Q'])[1], rad(n['C0'])[0] + rad(n['C0'])[1])
        if best is None or s < best[0]: best = (s, f, b, n, P)
    if best is None: raise EN.Fail('no network')
    _, f, b, n, P = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P); I = M(KT.IQ); ep, ep3 = EPS[cls]; res = []
    if verbose:
        for k in ('r2', 'r3', 'r5', 'j', 'm1', 'Ms', 'Wt', 'z2', 'x3', 'P12', 'P13', 'P15', 'C0', 'Q', 'Y1', 'Yr', 'a2', 'a3', 'Dy', 'x23'): print('   %-4s exps %s centre %.3g radius %.2g lin %.2g' % (k, A[k].x.e, abs(cen(A[k])), *rad(A[k])))
        print('   W = u y0: exps %s centre %.3g radius %.2g %.2g' % (Wf.x.e, abs(cen(Wf)), *rad(Wf)))
    for sb, sc, nm, F in labels(cls, td, Wf):
        try: th, big = cbrt_form(F)
        except EN.Fail as ex: res.append((nm, 'all', False, str(ex), None)); continue
        R3 = I * inv(F); rK = inv(th * th); v = {k: cen(A[k]) for k in ('r2', 'r3', 'a2', 'a3')}; f2, f3 = sb * v['r2'] * v['a2'], sc * v['r3'] * v['a3']; q = (1 + f2 + f3) / (1 + ep * f2 + ep3 * f3); law = abs(q / cen(R3) - 1)
        for zi, ze in enumerate((1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))):
            for sa in (1, -1):
                L = dict(R3=R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=alpha(th, ze, sa), ze=(W(1) if zi == 0 else M(MQ((0, 0, 0), gq(ze, 1e-17)))), rK=rK)
                try:
                    Z = TW.ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                except EN.Fail as ex: res.append((nm, 'z%d%s' % (zi, 'p' if sa > 0 else 'm'), False, 'form ' + str(ex), None)); continue
                Jn = dict(id='%s_%s_z%d%s' % (tag, nm, zi, 'p' if sa > 0 else 'm'), colt=True, E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]),
                          forms={a: js(Z[k]) for a, k in (('bF', 'b'), ('V3F', 'V3'), ('V4F', 'V4'), ('T0F', 'T0'), ('T1F', 'T1'), ('T2F', 'T2'), ('T3F', 'T3'), ('RF', 'R'))})
                if out is not None: out.write(json.dumps(Jn) + '\n')
                c = GT.general(Jn); res.append((nm, 'z%d%s' % (zi, 'p' if sa > 0 else 'm'), c['ok'], c['why'], c['marg']))
                if verbose and zi == 0:
                    print('   label %s z0%s law %.1e theta^3 rad %.2g' % (nm, 'p' if sa > 0 else 'm', law, big), ' '.join('%s%s %.1e' % (k, Z[k].x.e, sum(rad(Z[k]))) for k in ('b', 'V3', 'V4', 'T0', 'T1', 'T2', 'T3', 'R')), c['ok'], c['why'], ['%.3g' % z for z in c['marg']])
    return res, f + b, fails


if __name__ == '__main__':
    a = sys.argv[1:]; out = open(a[a.index('-j') + 1], 'a') if '-j' in a else None; vb = '-v' in a
    sec, chart, side, cls = a[:4]; x = [Fr(z) for z in a[4:9]]; tau = [float(z) for z in a[9:11]]; fbs = [(z[0], z[1]) for z in (a[11] if len(a) > 11 and a[11][0] != '-' else '31,32,21,12').split(',')]; t0 = time.time()
    try:
        res, fb, fails = run(sec, chart, side, cls, ((x[0], x[1]), (x[2], x[3])), x[4], tau, fbs, out, sec.rsplit('/', 1)[-1].split('.')[0] + side, vb)
        print(sec.rsplit('/', 1)[-1].split('.')[0], side, 'p0', float(x[0]), float(x[1]), 'p1', float(x[2]), float(x[3]), 'tau', tau, 'f%sb%s' % tuple(fb), 'labels closed %d of %d' % (sum(r[2] for r in res), len(res)), {(r[0], r[1]): r[3] for r in res if not r[2]}, 'sec %.1f' % (time.time() - t0))
    except EN.Fail as ex: print(sec.rsplit('/', 1)[-1], side, 'FAIL', ex, 'sec %.1f' % (time.time() - t0))
