import sys, os, json, time, multiprocessing as mpr
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.dont_write_bytecode = True
import c0_w16 as W16
from c0_w16 import *
from c0_ds6 import testD, root
CH['S6'] = dict(p0=(1, 0, 0), p1=(0, 1, 0), th=(2, 2, 1))
_en = W16.energy
def setkf(kf):
    if not kf: W16.energy = lambda E, O, U, Cd, td, sd, cls, Ts, kf_=None: _en(E, O, U, Cd, td, sd, cls, Ts, None)
def cb3(q):

    e = q.x.e; k = tuple(3 * (z // 3) for z in e)
    if k != e:
        E = M.E; F = [E.F1, E.F2, E.G3]; g = q.x.g
        for i in range(3):
            for _ in range(e[i] - k[i]): g = XG.mul(g, F[i])
        q = M(MQ(k, g))
    return _cb(q)
_cb = W16.cbrtM; W16.cbrtM = cb3
def job(a):
    line, P, Q, SECS, KF = a; setkf(KF); t0 = time.time(); st = load(line); bx = [((Fr(c) - Fr(h)) / 2 ** 64, (Fr(c) + Fr(h)) / 2 ** 64) for c, h in st[3]]; sp = CH['S6']; thm = root(bx[2][1], 3); lv = []; op = []; memo = {}; cnt = {}; dm = {}
    def ds(P, Q):
        if (P, Q) not in dm: dm[P, Q] = testD(st, (P, Q, (Fr(0), thm)), 0)[0]
        return dm[P, Q]
    def ev(S):
        if S not in memo:
            r = None
            if ds(S[0], S[1]): r = dict(ok=True, kind='D', meas=0., ref=0)
            else:
                for ref in (0, 3):
                    try: x = test12(st, sp, S, ref)
                    except ZeroDivisionError: x = dict(ok=False, kind='-', why='zero division', meas=9.)
                    x['ref'] = ref
                    if r is None or x['ok'] or x['meas'] < r['meas']: r = x
                    if r['ok'] or x['meas'] >= 9: break
            memo[S] = r
        return memo[S]
    def cut(S, q): lo, hi = S[q]; m = (lo + hi) / 2; return tuple((lo, m) if i == q else z for i, z in enumerate(S)), tuple((m, hi) if i == q else z for i, z in enumerate(S))
    def go(S, d):
        x = ev(S)
        if x['ok']: lv.append([[str(z) for z in s] for s in S] + [x['kind'], x['ref'], round(x.get('marg', 0) or 0, 4), x.get('nw')]); cnt[x['kind']] = cnt.get(x['kind'], 0) + 1; return
        rl = [float(s[1] - s[0]) / float(s[1]) for s in S]
        if d > 16 or time.time() - t0 > SECS or max(rl) < .008: op.append([[[float(z) for z in s] for s in S], x['why'][:140], round(x['meas'], 2)]); return

        if S[2][0] == 0 and S[2][1] > 2: q = 2
        else:
            sc = []
            for q in range(3): ks = [ev(z) for z in cut(S, q)]; sc.append((sum(0. if k['ok'] else 1 + k['meas'] for k in ks) - .3 * rl[q], q))
            q = min(sc)[1]
        for z in cut(S, q): go(z, d + 1)
    cm = thm / (P[0] ** 2 * Q[0] ** 2); cm = Fr(math.ceil(float(cm) * 64), 64); cs = [Fr(0), Fr(1)]
    while cs[-1] < cm: cs.append(min(cs[-1] * 2, cm))
    for lo, hi in zip(cs, cs[1:]): go((P, Q, (lo, hi)), 0)
    return dict(id='_'.join(line.split()[:2]), P=[str(z) for z in P], Q=[str(z) for z in Q], n=len(lv), open=op, cnt=cnt, leaves=lv, evals=len(memo), sec=round(time.time() - t0, 1), kf=KF)
