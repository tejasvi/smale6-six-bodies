#!/usr/bin/env python3
""
import json
import math
import os
import sys
import time

P = '/pair-lift-kit/src'
sample, out, sh, nsh = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
_a = list(sys.argv)
sys.argv = ['blk_surf_v2.py', '/dev/null', '/dev/null', '/dev/null']
for p_ in ('/s27/py', '/s05/py', '/s38/py', '/s26/py', '/s22/py'):
    sys.path.insert(0, P + p_)
import blk_surf_v2 as BS  # noqa: E402
sys.argv = _a
BP, mp = BS.BP, BS.mp
X5, C, T = BP.X5, BP.X5.C if hasattr(BP.X5, 'C') else BP.C, BP.T
E0 = [(0.2236, 0.0104), (0.2294, 0.0116), (0.25, 0.0171), (0.275, 0.0266), (0.30, 0.0405), (0.325, 0.0607), (0.35, 0.0903), (0.375, 0.1347),
      (0.40, 0.2038), (0.425, 0.3188), (0.45, 0.5374)]
HLOW = (1 / 16) ** 3
TWO64 = mp.mpf(2) ** 64


def e0_at(s):
    s = min(s, 1 / s)
    v = None
    for a, b in E0:
        if s >= a:
            v = b
    return v


def coeffs(K, v):
    """integer coefficients of a packed polynomial of kit K (= blk_point_v3.coeffs with the kit as argument)"""
    L = K.L
    w = L.w
    u = v + T.oin(K)
    half, mask = 1 << (w - 1), (1 << w) - 1
    o = {}
    for t in T.monos(L.D):
        c = ((u >> (w * T.pexp(L, t))) & mask) - half
        if c:
            o[t] = c   # integers: blk_point_v3.peval divides by 2^64 itself (v1 of this file divided twice: every value 2^-64 too small)
    return o


class RecBinder:
    def __init__(self, rec, lift, path):
        self.lift = lift
        pc, h = [int(v) for v in rec['box']['pc']], [int(v) for v in rec['box']['h']]
        x0 = [tuple(int(u) for u in v) for v in rec['seed']['x0']]
        y0 = [[tuple(int(u) for u in w) for w in row] for row in rec['seed']['Y0']]
        rprog, rout = X5.rows(rec.get('chart', 'factored_mix1').split('_')[0])
        X, Y = X5.C.newton(X5.Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout)
        K8 = X5.Ks[8]
        self.pc, self.h = pc, h
        self.Z = [(coeffs(K8, z[0].v if hasattr(z[0], 'v') else z[0]), coeffs(K8, z[1].v if hasattr(z[1], 'v') else z[1])) for z in X[:6]]
        self.cw = []
        for a in range(3):
            c, w = mp.mpf(0), mp.mpf(1)
            for st in path.split(','):
                if int(st[0]) == a:
                    w /= 2
                    c += w if st[1] == '+' else -w
            self.cw.append((c, w))
        self.n, self.fms, self.ncs = 0, [], []

    def full(self, x):
        self.n += 1
        X = [c + w * mp.mpf(v) for (c, w), v in zip(self.cw, x)]
        par = [(self.pc[a] + self.h[a] * X[a]) / TWO64 for a in range(3)]
        z = [mp.mpc(BP.peval(cr, X), BP.peval(ci, X)) for cr, ci in self.Z]
        env = par + z
        pq = BP.point_quant(BP.slots_at(self.lift, env))
        pq['s'] = par[2]
        self.fms.append(float(pq['fm']))
        return pq


def verdict(B, pts):
    S = [p for p in pts if p['q'].real > 0]
    offm = all(v > 0 for v in B.fms) or all(v < 0 for v in B.fms)
    d = dict(n_surf=len(pts), n_pos=len(S), offm=offm)
    if not S:
        d.update(closed_pred=True, why='no surface point with q > 0', z1='nosurf', zn='nosurf')
        return d
    hol = [float(p['hol']) for p in S]
    iv = [float(p['V'].imag / abs(p['V'])) for p in S]
    z1h = max(hol) <= 1
    z1s = all(v > 0 for v in iv) or all(v < 0 for v in iv)
    d.update(z1='ok' if z1h and z1s else ('sign' if z1h else ('hol' if z1s else 'hol+sign')), hol=[min(hol), max(hol)], imV=[min(iv), max(iv)])
    ratio = []
    nbad = 0
    need3 = {}
    lab = [(j, b) for j in range(4, 12) for b in ((0,) if offm else (0, 1))]
    how = dict(holz=0, en=0, hlow=0, eatf12=0)
    for p, hl in zip(S, hol):
        s = float(p['s'])
        e0 = e0_at(s)
        en = float(p['en'])
        if e0:
            ratio.append(en / e0)
        if hl <= 1 and min(s, 1 / s) >= 0.505:
            how['holz'] += 1
            continue
        if hl <= 1 and e0 is not None and en < e0:
            how['en'] += 1
            continue
        if hl <= HLOW and 1 / 19 <= s * s <= 19:
            how['hlow'] += 1
            continue
        op = [lb for lb in lab if not (p['eat'][lb][0] > 0 or p['eat'][lb][1] < 0)]
        if not op:
            how['eatf12'] += 1
        for lb in op:
            need3.setdefault(lb, []).append(p['eat'][lb][2])
    bad = {'%d%d' % lb: [min(v), max(v)] for lb, v in need3.items() if not (all(x > 0 for x in v) or all(x < 0 for x in v))}
    sv = [float(p['s']) for p in S]
    d.update(zn='ok' if not bad else 'open', zn_open=sorted(bad), zn_f3=sorted('%d%d' % lb for lb in need3 if '%d%d' % lb not in bad), how=how,
             en_ratio=[min(ratio), max(ratio)] if ratio else None, s=[min(sv), max(sv)])
    d['closed_pred'] = d['z1'] == 'ok' and d['zn'] == 'ok'
    return d


def main():
    done = set()
    if os.path.exists(out):
        for ln in open(out):
            try:
                x = json.loads(ln); done.add((x['k'], x['lift']))
            except ValueError:
                pass
    cache = {}
    with open(out, 'a') as fo:
        for i, ln in enumerate(open(sample)):
            if i % nsh != sh:
                continue
            cause, k, lift, rf, idx, path = ln.rstrip('\n').split('\t')[:6]
            if (k, lift) in done:
                continue
            d = dict(cause=cause, k=k, lift=lift)
            t0 = time.time()
            try:
                if rf not in cache:
                    cache.clear() if len(cache) > 40 else None
                    cache[rf] = open(rf).read().splitlines()
                rec = json.loads(cache[rf][1 + int(idx)])
                d['cert'] = rec['id'][:-5] if rec['id'].endswith('_a2x3') else rec['id']
                B = RecBinder(rec, lift, path)
                pts, bax = BS.surface(B)
                d.update(verdict(B, pts), nev=B.n)
            except Exception as ex:  # noqa: BLE001
                d['error'] = repr(ex)[:300]
            d['secs'] = round(time.time() - t0, 1)
            fo.write(json.dumps(d) + '\n')
            fo.flush()
    print('SURFREC shard %d done' % sh, flush=True)


if __name__ == '__main__':
    main()
