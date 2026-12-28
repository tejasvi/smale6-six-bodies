import sys, os, json, math, cmath, time, multiprocessing as mp
from fractions import Fraction as Fr
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import tau_count_v5 as C
from twin_forms_v1 import M, MQ, W, XG, EN, KT, PH, Dn, rad, js, mok, minv
import twin_forms_v1 as T, refine_v3 as RF, lab_lean_v1 as LL
D2 = C.D2; G_ = C.G_; ZE = (1, cmath.exp(2j * math.pi / 3), cmath.exp(-2j * math.pi / 3))
class Bad(EN.Fail):

    def __init__(s, rel): EN.Fail.__init__(s, 'ok'); s.rel = rel
def inv(x):
    x = W(x)
    if not mok(x.x):
        g = x.x.g; c = math.hypot(g.a[0], g.b[0]); raise Bad((g.r + sum(math.hypot(g.a[i], g.b[i]) for i in range(1, 10))) / c if c else 1e9)
    return M(minv(x.x))
for md in (T, C, RF, G_): (md.__dict__ if hasattr(md, '__dict__') else md)['inv'] = inv
for f in (C.netw, C.block2, C.ev):
    if 'inv' in f.__globals__: f.__globals__['inv'] = inv
sq = lambda z: z * z
cb = lambda z: (z * z) * z
def own(st, pc, tc, th, ref):

    chart, polys, rin, box, sd, cls = st; neg = chart.startswith(('ChartSNCmx2', 'ChartSNCmx3')); E = PH.evPh(box, pc); M.E = E
    r = KT.CHARTS[chart](E, [KT.PF.pieceB(XG, 0, 0, 0, polys[j][0], polys[j][1], rin[j], rin[6 + j], pc) for j in range(6)])
    if r is None: raise EN.Fail('ownOK')
    O, U, Cd = [M(z) for z in r[0]], M(r[1]), M(r[2]); one = W(1); td = MQ((3, 3, 0), XG.GQ(0, [tc, 0, 0, th] + [0] * 6, [0] * 10, 2)); td = M(T.mneg(td) if neg else td); it = M(KT.IQ) * td; sg = (lambda z: -z) if sd else (lambda z: z); Pl, Mi = one + it, one - it
    if cls == 'mix2': P2 = Pl * (U * O[0]) + Mi; Cq = Cd * Mi
    elif cls == 'mix1': P2 = Mi * (U * O[0]) + Pl; Cq = Cd * Mi
    else: P2 = (U * O[0] + one) * Mi; Cq = Cd * Pl
    R = P2 * inv(Cq)
    if ref: O = RF.refine(O, R, inv(U), Cd * inv(U), ref)
    x2 = O[0] * O[0]; x3 = x2 * inv(R * R); iy1 = inv(O[1]); d25 = iy1; d35 = O[2] * iy1; d12, d13, d23 = sg(O[3] * iy1), sg(O[5] * iy1), sg(O[4] * iy1); rho2 = inv(U); rho3 = Cd * rho2
    X2D, X3D = x2 * sq(d25), x3 * sq(d35); FA, FB, FAB = one - X2D, one - X3D, X2D - X3D; Dd = cb(d25) - cb(d35); T1A, T1B, TAB = -((d12 * sq(d25)) * inv(FA)), -((d13 * sq(d35)) * inv(FB)), -((d23 * (sq(d25) * sq(d35))) * inv(FAB)); iD = inv(Dd)
    R5 = ((T1A - T1B) + TAB) * iD; Jm = ((cb(d35) * T1A - cb(d25) * T1B) + TAB) * iD; m1 = inv(Jm); m5 = R5 * m1; m2 = rho2 * m1; m3 = rho3 * m1; c12, c13, c23, c25, c35 = map(cb, (d12, d13, d23, d25, d35)); y2, y3 = inv(X2D), inv(X3D)
    S4 = (((one + rho2) + rho3) + R5) * m1; Y1 = (m2 * c12) * (x2 - y2) + (m3 * c13) * (x3 - y3); Yc = ((Y1 * S4 + m1) + m2 * y2) + m3 * y3
    X = dict(m1=m1, m2=m2, m3=m3, m5=m5, c12=c12, c13=c13, c23=c23, c25=c25, c35=c35, d12=d12, d13=d13, d23=d23, d25=d25, d35=d35, x2=x2, x3=x3, y2=y2, y3=y3, o2=one - x2, o3=one - x3, x23=x2 - x3, A2=one - y2, A3=one - y3, Dy=y2 - y3, Y1=Y1, Yc=Yc, z2=-(Cd * x3), a2=inv(O[0]), a3=R * inv(O[0]), dc1=c13 - c12, dc5=-Dd)
    return X, U, O[0], Cd, td, E, rho2, rho3, R5, Jm
def test(st, pc, tc, th, ref):

    cls = st[5]; neg = st[0].startswith(('ChartSNCmx2', 'ChartSNCmx3'))
    try: X, U, O0, Cd, td, E, rho2, rho3, R5, Jm = own(st, pc, tc, th, ref)
    except EN.Fail as e: return dict(ok=False, meas=200 + min(getattr(e, 'rel', 50), 50), why="block", rho=min(getattr(e, "rel", 50), 50))
    env = C.block2(X, rho2, rho3, R5, Jm); best = None; wb = None
    for f, b in ('31', '32', '21', '12'):
        try: n, P_ = C.netw(env, f, b)
        except EN.Fail as e: r_ = getattr(e, 'rel', 50.); wb = r_ if wb is None else min(wb, r_); continue
        s = max(rad(n['Q'])[0], rad(n['C0'])[0])
        if best is None or s < best[0]: best = (s, f, b, n, P_)
    if best is None: return dict(ok=False, meas=100 + min(wb or 50, 50), why="no network", rho=min(wb or 50, 50))
    _, f, b, n, P_ = best; A = dict({k: env[k] for k in D2.FA if k in env}, C0=n['C0'], Q=n['Q'], **P_); ep, ep3, chs = C.CL[cls]; IQ_ = M(KT.IQ); one = W(1); w = U * O0; m = one - IQ_ * td; mn = math.inf; lits = {}; done = 0; tot = 6 * len(chs)
    if not mok(A["r5"].x): r_ = sum(rad(A["r5"])); return dict(ok=False, meas=60 + min(r_, 50), why="m5", rho=min(r_, 50))
    for ci, (sb, sc) in enumerate(chs):
        try:
            if ci == 0: F = -td if neg else td
            elif cls == 'mix1': F = (IQ_ * (m * w) - td) * inv(one + m * w)
            else: F = -(td + IQ_ * w) * inv(one - (IQ_ * td) * w)
            LB = LL.Lab(E, F)
        except EN.Fail as e: r_ = min(max(getattr(e, "rel", 2.), 1.1), 50); return dict(ok=False, meas=20 + min(r_, 5) + (tot - done) / tot, why="theta", rho=min(r_, 5))
        for zi, ze in enumerate(ZE):
            for pos in (True, False):
                try: L = dict(R3=LB.R3, ep=W(ep), ep3=W(ep3), sb=W(sb), sc=W(sc), al=LB.al(zi, pos), ze=LB.ze(zi), rK=LB.rK); Z = C.ev(D2.DA, dict(A, **L)); Z['R'] = -(Z['m1'] * ((Z['r5'] * Z['cc']) * ((Z['om'] * (Z['GA'] - Z['GB'])) * (Z['Wt2'] * inv(W(1) + Z['rK'])))))
                except EN.Fail as e: return dict(ok=False, meas=12 + min(getattr(e, 'rel', 5), 5) + (tot - done) / tot, why="label inverse", rho=min(getattr(e, "rel", 5), 5))
                J = dict(E=dict(l1=E.l[0], h1=E.h[0], l2=E.l[1], h2=E.h[1], l3=E.l[2], h3=E.h[2]), forms=dict(bF=js(Z['b']), V3F=js(Z['V3']), V4F=js(Z['V4']), T0F=js(Z['T0']), T1F=js(Z['T1']), T2F=js(Z['T2']), T3F=js(Z['T3']), RF=js(Z['R']))); r_ = C.choose2(J)
                if not r_['ok']:
                    rel = r_.get('rel') or {}; q = max((v / max(2 - v, 1e-3) for v in rel.values() if v), default=None)
                    ms = (4 + min(q, 5) if q is not None else 2 + 1 / max(r_.get('marg', 0) or .1, .1)) + (tot - done) / tot
                    return dict(ok=False, meas=ms, why='z%d%s %s' % (zi, '+' if pos else '-', r_['why'][:40]), rel=rel, rho=min(q, 5) if q is not None else 1.1)
                mn = min(mn, r_['marg']); lits['%d%d%d' % (sb > 0, zi, pos)] = [[str(q_) for q_ in r_['x2']], [str(q_) for q_ in r_['X']]]; done += 1
    return dict(ok=True, meas=0., fb=f + b, lits=lits, marg=mn)
def half(p, ax, s): m, h = list(p[:3]), list(p[3:]); m[ax] += h[ax] / 2 * s; h[ax] /= 2; return tuple(m + h)
def trange(box, p, tc, th):
    (c0, h0), (c1, h1), (c2, h2) = [(Fr(a), Fr(b)) for a, b in box]; A0, A1 = (c0 + h0 * (p[0] + p[3])) / 2 ** 64, (c1 + h1 * (p[1] + p[4])) / 2 ** 64; top = Fr(tc + th, 1 << 60) * A0 ** 3 * A1 ** 3 * 2 ** 64; k = 0
    while k < 14 and top <= c2 + h2 * (-1 + Fr(2, 2 ** (k + 1))): k += 1
    return (p[0], p[1], -1 + Fr(1, 2 ** k), p[3], p[4], Fr(1, 2 ** k))
STG = {"block": 60., "m5": 6., "no network": 12., "label inverse": 4., "theta": 4.}
def est(x, KP): return (1.4 if x["ref"] else 1.) if x["ok"] else STG.get(x["why"], 1.5) * max(x["rho"], 1.05) ** KP
def tree(st, REF, MAXN, tc0, th0, KP, memo):
    box = st[3]; leaves = []; opn = []; cnt = [0, 0]; t0 = time.time()
    def ev_(p, tc, th):
        k = (p, tc, th)
        if k not in memo:
            r = trange(box, p, tc, th); x = test(st, r, tc, th, 0); cnt[0] += 1; x['ref'] = 0
            if not x["ok"] and REF and x["why"] != "block":
                y = test(st, r, tc, th, 3); cnt[1] += 1; y['ref'] = 3
                if y['ok'] or y['meas'] < x['meas']: x = y
            x['r'] = r; memo[k] = x
        return memo[k]
    def kids(p, tc, th, v): return ((p, tc - th // 2, th // 2), (p, tc + th // 2, th // 2)) if v == 2 else ((half(p, v, -1), tc, th), (half(p, v, 1), tc, th))
    def go(p, tc, th, d):
        x = ev_(p, tc, th)
        if x['ok']: leaves.append(dict(r=[str(z) for z in x['r']], tc=tc, th=th, fb=x['fb'], ref=x['ref'], lits=x['lits'], marg=x['marg'])); return ['leaf', len(leaves) - 1]
        if len(leaves) + len(opn) > MAXN or d >= 22: opn.append([[float(z) for z in p], tc / 2 ** 60, th / 2 ** 60, x['why'], round(x['meas'], 3)]); return ['open', len(opn) - 1]
        best = None
        for v in (0, 1, 2):
            if v == 2 and th < 2 ** 47: continue
            ks = [ev_(*k) for k in kids(p, tc, th, v)]; s = sum(est(k, KP) for k in ks) if KP else (max(k["meas"] for k in ks), sum(k["meas"] for k in ks))
            if best is None or s < best[0]: best = (s, v)
        v = best[1]
        if not KP and best[0][0] > x["meas"] * 1.02 + .05 and x["why"] == "no network": v = 1 if p[4] * box[1][1] >= p[3] * box[0][1] else 0
        k = kids(p, tc, th, v); return [('tau',) if v == 2 else ('half', v), go(*k[0], d + 1), go(*k[1], d + 1)]
    tr = go((Fr(0),) * 3 + (Fr(1),) * 3, tc0, th0, 0); return tr, leaves, opn, cnt, time.time() - t0
KPS = [float(x) for x in os.environ.get("KPS", "0,3.5,2").split(",")]
def side(a):
    line, REF, MAXN, tc, th = a; z = line.split(); cell, sd, chart, path, cls = z[0], z[1], z[2], z[4], z[6]
    if len(z) > 8: tc, th = int(z[7]) << 48, int(z[8]) << 48
    try:
        polys, rin, box = XG.parse(PH.section(path, cell)); st_ = (chart, polys, rin, box, sd == "B", cls); memo = {}; best = None; s = 0
        for KP in KPS:
            z_ = tree(st_, REF, MAXN if best is None or best[0][0] else min(MAXN, len(best[2][1])), tc, th, KP, memo); s += z_[4]; c_ = (len(z_[2]), sum(1.4 if l["ref"] else 1. for l in z_[1]))
            if best is None or c_ < best[0]: best = (c_, KP, z_)
        (c_, KP, (tr, lv, op, cnt, _)) = best
        return dict(cell=cell, side=sd, chart=chart, cls=cls, path=path, tc=tc, th=th, n=len(lv), nref=sum(l['ref'] > 0 for l in lv), open=len(op), marg=min([l['marg'] for l in lv], default=0), evals=cnt, kp=KP, sec=round(s, 1), box=[float((Fr(c) + s_ * Fr(h)) / 2 ** 64) for c, h in box for s_ in (-1, 1)], opn=op, tree=tr, leaves=lv)
    except Exception as e:
        import traceback; return dict(cell=cell, side=sd, chart=chart, error=repr(e)[:200] + traceback.format_exc()[-600:])
