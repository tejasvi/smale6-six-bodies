#!/usr/bin/env python3
""
import json, math, sys, time
G = '/pair-lift-kit/src/'
sys.path[:0] = [G + 's07/py', G + 's16/nopos', G + 's16/e0r', G + 's38/py']
import diag_e0r_v1 as D1
import diag_sub_v1 as DP
import w46_block_v1 as W
from flint import arb
P, RT, T = D1.P, DP.RT, D1.P.T
E_ = P.E                                     # mixcheckE twin: posT / negT
V = lambda i: ('v', i)
RAYP = [V(0), V(1), V(2), V(3), V(4), V(5), V(6), V(7), V(8), ('c', 1, 0), ('p', 2, 3), ('k', 10, 0, 1), ('s', 9, 11), ('a', 9, 11), ('m', 0, 3), ('m', 14, 12),
        ('a', 13, 15), ('m', 1, 12), ('i', 17), ('m', 16, 18), ('n', 19), ('m', 3, 3), ('m', 20, 20), ('p', 4, 3), ('p', 5, 3), ('p', 6, 3), ('p', 7, 3), ('p', 8, 3),
        ('s', 21, 9), ('s', 22, 9), ('s', 23, 9), ('s', 24, 9), ('s', 23, 24), ('m', 25, 28), ('m', 26, 29), ('m', 31, 33), ('m', 30, 34), ('s', 35, 36),
        ('m', 32, 33), ('s', 22, 21), ('m', 27, 39), ('m', 30, 40), ('a', 38, 41), ('n', 42), ('m', 37, 23), ('s', 44, 43), ('m', 30, 32), ('m', 31, 21), ('m', 30, 47),
        ('m', 30, 22), ('m', 30, 49), ('n', 50), ('s', 37, 43), ('i', 46), ('i', 52), ('m', 46, 54), ('m', 45, 54), ('m', 4, 4), ('i', 57), ('m', 5, 5), ('i', 59),
        ('m', 48, 53), ('m', 51, 53), ('m', 61, 58), ('m', 62, 60), ('a', 9, 63), ('a', 65, 64), ('p', 66, 3), ('m', 56, 56), ('m', 67, 68), ('a', 9, 61), ('a', 70, 62),
        ('m', 55, 71), ('a', 9, 72), ('m', 61, 62), ('a', 61, 62), ('a', 75, 74), ('m', 55, 76), ('a', 71, 77), ('m', 55, 66)]
assert len(RAYP) == 80

TAB = [(131, 10000, 263, 5000), (2, 125, 36, 625), (12, 625, 1, 16), (23, 1000, 169, 2500), (137, 5000, 729, 10000), (13, 400, 49, 625), (453, 10000, 9, 100), (1, 16, 64, 625),
       (999, 10000, 153, 1250), (1481, 10000, 9, 64), (441, 2000, 4, 25), (3381, 10000, 289, 1600), (2729, 5000, 253, 1250), (1, 1, 9, 40)]


def root_front(rec, lift, km, W_=None):
    Ks = P.kits(int(rec['kit']['W'])); KM = Ks[km]
    r2 = dict(rec); r2['orders'] = dict(rec['orders'], gM=rec['orders']['gM'])
    if rec['chart'].startswith('pole'):
        ct = DP.Cert(rec)
    else:
        ct = D1.CertFH(rec)
    X, Y = None, None
    if km != rec['orders']['gM']:
        ct.KM = KM; ct.O = P.C.rops(KM)
        o = rec['orders']; x0 = [tuple(v) for v in rec['seed']['x0']]; y0 = [[tuple(v) for v in r] for r in rec['seed']['Y0']]
        pr, ou = (P.rprog, P.rout) if rec['chart'].startswith('pole') else D1.ROWS[rec['chart']]
        X, _ = P.C.newton(Ks, 5 if rec['chart'].startswith('pole') else 3, 6, o['cdeg'], o['ydeg'], ct.pc, ct.h, x0, y0, pr, ou)
        ct.envK = P.E.envMof(ct.KR, KM, 6, ct.pc, ct.h, ct.rR, ct.rI, P.E.xR(ct.KR, ct.KC, X))
    env, fl = ct.front([], lift == 'B')
    return Ks, KM, env[:9], fl


def ub(K, z):
    return T.mag1(K, z[0]) ** 2 + T.mag1(K, z[1]) ** 2


def regs(K, KM, E):
    e = [T.ccast(KM, K, x) for x in E]
    r, fl = P.KI.kvalues(K, e, RAYP)
    O = P.C.rops(K)
    return (lambda i: P.C.tget(O, r, i)), fl


def leaf(K, g, w1, w2, st, kk):
    """leaf term or None"""
    lam = g(55)
    if E_.posT(K, lam[1]) or E_.negT(K, lam[1]) or E_.negT(K, lam[0]):
        return ('mu',)
    S = K.S
    sh = T.ckmul(K, g(78), 1024, 0); cr, ci, e, rr, ri = P.F.hull_data(K, sh)
    L = math.floor(cr / 2 ** e - rr / 2 ** S)
    while L > 0 and not E_.posT(K, T.csub(K, sh, P.F.ccstD(K, L, 0, 0))[0]): L -= 1
    if L <= 0:
        return None
    if not ub(K, g(73)) * ub(K, g(66)) ** 3 * ub(K, g(56)) ** 2 * 2 ** 60 <= L ** 6 * 2 ** (12 * S):
        return None
    kr = None
    if w1:
        for kV, kL in [(1, 0)] + [(2 ** 16, round(k * 2 ** 16)) for k in kk]:
            z = T.cadd(K, T.ckmul(K, g(69), kV, 0), T.ckmul(K, lam, kL, 0))
            if E_.posT(K, z[1]) or E_.negT(K, z[1]):
                kr = (kV, kL); break
        if kr is None:
            return None
    if w2:
        if st is None: return None
        en, ed, rn, rd = TAB[st]
        a = math.isqrt((rn * 2 ** 32 - 1) // rd) + 1
        if not (rn * 2 ** 32 <= rd * a * a and E_.posT(K, T.csub(K, T.ckmul(K, g(2), 65536, 0), P.F.ccstD(K, a, 0, 0))[0])): return None
        if not ub(K, g(79)) ** 3 * ub(K, g(56)) ** 2 * ed ** 6 <= en ** 6 * 2 ** (10 * S): return None
    return ('both', L, st, a) + kr if w1 and w2 else ('ray', L) + kr if w1 else ('zn', L, st, a)


def hints(R, d, ix, lift):
    """(axis, multipliers) from the arb evaluator"""
    w = [arb(1) / 2 ** d[a] for a in range(3)]
    c = [-1 + (2 * ix[a] + 1) * w[a] for a in range(3)]
    try:
        r2, r3, sv, m, S1, Eh = R.q(c, w, lift)
        lam = m[0] * m[3].inv(); t = 1 + lam * S1; v = W.cube(Eh) * t * t
        kk = [float((-v.l[a].imag / lam.l[a].imag).mid()) for a in range(3) if abs(lam.l[a].imag) > 0]
        up = lambda x: float(W.M.up(x)); la, va = up(lam.c) or 1.0, up(v.c) or 1.0
        # axis with the largest relative spread of lam and V (always computed: W.ev returns axis 0 on pieces that the arb test calls dead)
        sc = [up(lam.l[a]) / la + up(v.l[a]) / va for a in range(3)]
        return max(range(3), key=lambda a: sc[a]), kk
    except ZeroDivisionError:
        return min(range(3), key=lambda a: d[a]), []


def search(rec, lift, km=7, k=4, w1=True, w2=True, maxn=4000, maxd=30, kfall=()):
    Ks, KM, E0, fl = root_front(rec, lift, km); K = Ks[k]
    r = dict(rec); r.setdefault('te', 1); r.setdefault('sg', 1)
    R = W.Rec(r); R.chart = rec['chart']
    pc, h = [v / 2 ** 64 for v in rec['box']['pc']], [v / 2 ** 64 for v in rec['box']['h']]
    cnt = dict(n=0, leaves=0, kinds={}, deep=0)

    def go(E, d, ix):
        cnt['n'] += 1
        if cnt['n'] > maxn: raise RuntimeError('budget')
        if sum(d) > maxd:
            g, f = regs(K, KM, E); lam = g(55); v = lambda i: [float('%.4g' % x) for x in (lambda q: (q[0] / 2 ** q[2], q[1] / 2 ** q[2], q[3] / 2 ** K.S, q[4] / 2 ** K.S))(P.F.hull_data(K, g(i)))]
            m = [(-1 + (2 * ix[a] + 1) / 2 ** d[a]) * h[a] + pc[a] for a in range(3)]
            cnt['stuck'] = dict(d=d, at=m, flag=f, lam=v(55), V=v(69), G=v(79), T=v(56), F=v(66), hol=(ub(K, g(73)) * ub(K, g(66)) ** 3 * ub(K, g(56)) ** 2 / 2 ** (12 * K.S)) ** .5 / (abs(v(78)[0]) ** 3), en=(ub(K, g(79)) ** 3 * ub(K, g(56)) ** 2 / 2 ** (10 * K.S)) ** (1 / 6))
            raise RuntimeError('deep')
        cnt['deep'] = max(cnt['deep'], sum(d))
        slo = pc[2] + h[2] * (-1 + 2 * ix[2] / 2 ** d[2])
        st = max([i for i, x in enumerate(TAB) if x[2] / x[3] < slo * slo] or [-1]); st = None if st < 0 else st
        g, f = regs(K, KM, E)
        ax, kk = hints(R, d, ix, lift)
        t = leaf(K, g, w1, w2, st, kk) if f else None
        if t:
            cnt['leaves'] += 1; cnt['kinds'][t[0]] = cnt['kinds'].get(t[0], 0) + 1
            return t
        ch = []
        for b in (0, 1):
            d2, i2 = list(d), list(ix); d2[ax] += 1; i2[ax] = 2 * i2[ax] + b
            ch.append(go([RT.cres(KM, ax, bool(b), x) for x in E], tuple(d2), tuple(i2)))
        return ('split', ax, ch[0], ch[1])
    try:
        tr = go(E0, (0, 0, 0), (0, 0, 0)); ok = True
    except RuntimeError:
        tr, ok = None, False
    return dict(ok=ok, tree=tr, front_flag=fl, **cnt)


def lean(t):
    z = lambda k: '(%d)' % k if k < 0 else '%d' % k
    if t[0] == 'split': return '(.split %d %s %s)' % (t[1], lean(t[2]), lean(t[3]))
    if t[0] == 'mu': return '(.leaf .mu)'
    if t[0] == 'ray': return '(.leaf (.ray %d %d %s))' % (t[1], t[2], z(t[3]))
    if t[0] == 'zn': return '(.leaf (.zn %d %d %d))' % t[1:]
    return '(.leaf (.both %d %d %d %d %s))' % (t[1], t[2], t[3], t[4], z(t[5]))


if __name__ == '__main__':
    # batch: OUT.jsonl IDS.tsv (cert, file, run, lift, class) RECROOT SHARD NSHARD [KM K MAXN MAXD W1 W2]
    out, ids, root, sh, ns = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    km, k, mx, md, w1, w2 = [int(x) for x in (sys.argv[6:] + ['7', '3', '1500', '26', '1', '1'][len(sys.argv) - 6:])]
    rows = [l.rstrip('\n').split('\t') for l in open(ids)][sh::ns]
    want, recs = {}, {}
    for r in rows: want.setdefault((r[2], r[1]), set()).add(r[0])
    for (rn, fn), s in want.items():
        for l in open('%s/%s/out/%s' % (root, rn, fn)):
            if any(x in l[:90] for x in s):
                d = json.loads(l)
                if d['id'] in s: recs[d['id']] = d
    with open(out, 'a') as fo:
        for cid, fn, rn, lift, cls in rows:
            for lf in (('A', 'B') if recs[cid]['chart'].startswith('pole') else (lift,)):
                t0 = time.time()
                try: r = search(recs[cid], lf, km, k, bool(w1), bool(w2), maxn=mx, maxd=md)
                except Exception as ex: r = dict(ok=False, err=repr(ex)[:200], tree=None)  # noqa: BLE001
                r.update(cert=cid, lift=lf, cls=cls, chart=recs[cid]['chart'], KM=km, K=k, sec=round(time.time() - t0, 1))
                r['lean'] = lean(r['tree']) if r['ok'] else None; r.pop('tree')
                fo.write(json.dumps(r) + '\n'); fo.flush()
