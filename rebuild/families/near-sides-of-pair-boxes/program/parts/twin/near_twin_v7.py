




import sys, os, math, cmath, json, time
a = sys.argv[1:]; sys.argv = ['x']
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import twin_t0_v5 as TT
from fractions import Fraction as Fr
T, TW, D2, GT, EN, M, MQ, W, KT, inv, rad, cen, js, gq = TT.T, TT.TW, TT.D2, TT.GT, TT.EN, TT.M, TT.MQ, TT.W, TT.KT, TT.inv, TT.rad, TT.cen, TT.js, TT.gq
NS = {'__name__': 'ns'}
exec(compile(open('ROOT/side/ns_direct_v1.py').read().split("\nif __name__ == '__main__':")[0], 'ns_direct_v1', 'exec'), NS)
FBS = [('3', '1'), ('3', '2'), ('2', '1'), ('1', '2')]
ORDER = ['al', 'ph', 'ya', 'yb'] + ["yd", "ep"] * int(os.environ.get("NROUNDS", "8")) + ['ph', 'ya', 'yb', 'yd', 'ep']


def umax3(th):
    0
    E, e, g = T.M.E, th.x.e, th.x.g; up = (abs(g.a[0]) + sum(abs(z) for z in g.a[1:]) + g.r) / TT.Dn
    return (up * (E.h[0] / 2 ** 30) ** e[0] * (E.h[1] / 2 ** 30) ** e[1] * (E.h[2] / 2 ** 30) ** e[2]) ** 2


TT.umax = umax3


def piece(tb, P, side, m, fbs=FBS, info=None, first=False):
    0
    pc = NS['Piece'](tb, P, True); T.M.E = pc.E; E = pc.E; cls = NS['OWN'][tb['cls']]
    T.CS = [Fr(Fr(c) + Fr(h) * q, 2 ** 64) for q, (c, h) in zip(P[:3], tb['box'])]; T.CS[2] = Fr(float(T.CS[2]) ** (1 / 3))
    F, st = NS['refine'](pc, m, ORDER)
    if F is None: raise EN.Fail('refine ' + str(st))
    env = NS['bfN'](pc, F, side == 'B'); mono = lambda *e: M(KT.mono(*e)); td = mono(0, 0, 3); Wf = mono(3, 3, 0) * inv(F['al'])
    env = TW.ev(D2.DB, dict(env)); best = None
    for f, b in fbs:
        try: n, Pn = TW.netw(env, f, b)
        except EN.Fail: continue
        s = max(sum(rad(n['Q'])), sum(rad(n['C0'])))
        if best is None or s < best[0]: best = (s, f, b, n, Pn)
    if best is None: raise EN.Fail('no network')
    _, f, b, n, Pn = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **Pn); I1 = M(KT.IQ); ep, ep3 = TT.EPS[cls]; res = []
    if info is not None:
        info['A'] = A; info['ph5'] = math.degrees(cmath.phase(cen(A['r5'])))
    for sb, sc, nm, F3 in TT.labels(cls, td, Wf):
        try: th, big = TT.cbrt_form(F3)
        except EN.Fail as ex: res.append((nm, 'all', False, str(ex), None, '')); continue
        R3 = I1 * inv(F3); rK = inv(th * th)
        for zi, ze in enumerate((1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))):
            for sa in (1, -1):
                l = 'z%d%s' % (zi, 'p' if sa > 0 else 'm')
                try:
                    L = dict(R3=R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=TT.alpha(th, ze, sa), ze=(W(1) if zi == 0 else M(MQ((0, 0, 0), gq(ze, 1e-17)))), rK=rK)
                    Z = TW.ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                except EN.Fail as ex: res.append((nm, l, False, 'form ' + str(ex), None, '')); continue
                J = dict(E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]), forms={p: js(Z[k]) for p, k in (('bF', 'b'), ('V3F', 'V3'), ('V4F', 'V4'), ('T0F', 'T0'), ('T1F', 'T1'), ('T2F', 'T2'), ('T3F', 'T3'), ('RF', 'R'))})
                c = GT.general(J); res.append((nm, l, c['ok'], c['why'] if not c['ok'] else '', c['marg'], c.get('way', '')))
                if info is not None: info.setdefault('Z', {})[(nm, l)] = Z
                if first and not c['ok']: return res, f + b
    return res, f + b


def pick(tb, x, side):
    0
    o = []
    for m in (False, True):
        try:
            pc = NS["Piece"](tb, list(x) + [Fr(1, 4096), Fr(1, 4096), Fr(1, 1 << 20)], True); T.M.E = pc.E; T.CS = [Fr(Fr(c) + Fr(h) * q, 2 ** 64) for q, (c, h) in zip(x, tb["box"])]; T.CS[2] = Fr(max(float(T.CS[2]), 1e-300) ** (1 / 3))
            F, st = NS["refine"](pc, m, ORDER); r = cen(NS["bfN"](pc, F, side == "B")["r50"]); o.append((abs(cmath.phase(r)), m))
        except EN.Fail: pass
    return min(o)[1]


if __name__ == '__main__':
    out = open(a[0], 'w'); flt = a[2].split(','); SZ = [[Fr(z) for z in w.split(',')] for w in a[3].split(':')]; z0 = 'z0' in a[4:]; tbs = {}; N = [0, 0]
    for l in open(a[1]):
        d = json.loads(l)
        if not any(f in d['id'] for f in flt): continue
        tb = tbs.setdefault(d['tube'], None) or NS['load'](d['tube']); tbs[d['tube']] = tb; me = d['meta']; t = Fr(me['t'])
        x = [Fr(round((Fr(v) * 2 ** 64 - c) / Fr(h) * 2 ** 30), 2 ** 30) for v, (c, h) in zip((me['z'], me['C'], me['t']), tb['box'])]; got = None; t0 = time.time()
        m = pick(tb, x, d["side"])
        for wz, wc, wt in SZ:
            (c2, h2) = tb['box'][2]; hi = min(t * (1 + wt) * 2 ** 64, Fr(c2) + h2); lo = Fr(0) if z0 else max(t * (1 - wt) * 2 ** 64, Fr(0)); q2, w2 = ((hi + lo) / 2 - c2) / Fr(h2), (hi - lo) / 2 / Fr(h2)
            P3 = [x[0], x[1], Fr(q2), wz, wc, Fr(w2)]; info = {}
            for k in (0, 1):
                P3[k] = min(max(P3[k], -1 + P3[3 + k]), 1 - P3[3 + k])
            try: res, fb = piece(tb, P3, d["side"], m, info=info, first=(wz, wc, wt) != tuple(SZ[-1]))
            except EN.Fail as ex: last = 'FAIL %s' % ex; continue
            bad = [(r[0], r[1], r[3]) for r in res if not r[2]]; last = 'open %d of %d: %s' % (len(bad), len(res), bad[:3])
            if not bad: got = (wz, wc, wt, fb, sorted(set(r[5] for r in res))); break
        N[0] += 1; N[1] += got is not None
        s = '%s\t%s\t%.1f\t%.1f s' % (d['id'], 'closed at %s,%s,%s f%sb%s %s' % (got[0], got[1], got[2], got[3][0], got[3][1], '/'.join(got[4])) if got else last, info.get('ph5', 999), time.time() - t0)
        print(s[:300]); out.write(s + '\n'); sys.stdout.flush(); out.flush()
    print('points', N[0], 'closed', N[1])
