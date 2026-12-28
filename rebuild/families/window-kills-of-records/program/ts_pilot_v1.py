#!/usr/bin/env python3
"""ts_pilot_v1.py:
usage: ts_pilot_v1.py POLYC.jsonl LINE SIGMA(0/1) CJ(0/1) F I0 I1 E1 E2 E3 MAXEVALS OUT.json
  cell = record box split into F x F cells, cell index (I0, I1) in 0..F-1 (offset o from the record centre)."""
import json
import sys

import hvleaf_mirror_v1 as HM  # noqa: E402

HM.R3JSON = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/rootprog_v4b.json')
HM._R3 = None
T = HM.T
SC = HM.SC
V, M, S_ = HM.V, HM.M, HM.S
TCH = 141670994486089356410880
NCH = 1360041547066457821544448
OUT_SLOTS = [2, 66, 67, 68, 69, 74, 75, 76, 77, 89, 284]


def hv_tail2(sg, s, ep, L=HM.LAY, n0=HM.NT):
    st = HM.hv_tail(sg, s, ep, L, n0)[:27]
    n = lambda j: V(n0 + j)  # noqa: E731
    nu = V(L['nu'])
    st.append(('ce', M(M(n(25), n(25)), n(25)), 'N3'))
    st.append(('ce', M(M(M(M(M(n(15), n(15)), nu), n(16)), n(26)), M(M(n(22), n(22)), n(22))), 'Anum'))
    st.append(('ce', S_(M(n(28), ['conj', n(27)]), M(n(27), ['conj', n(27)])), 'W'))
    return st


def hv_fm2(n0=HM.NT):
    e, w = n0 + 19, n0 + 29
    return [[4 * e], [4 * e + 1], [4 * e + 2], [4 * e + 3], [4 * w + 2], [4 * w + 3], [4 * w + 1]]


def _ceval2(e, env, X):
    t = e[0]
    k = X.k
    if t == 'conj':
        a = _ceval2(e[1], env, X)
        return (a[0], T.tneg(a[1]))
    if t == 'var':
        return env[e[1]]
    if t == 'cstq':
        return HM.tcst(e[1], e[2], k)
    if t == 'cst':
        return HM.tcst(e[1] * SC, 0, k)
    if t == 'neg':
        a = _ceval2(e[1], env, X)
        return (T.tneg(a[0]), T.tneg(a[1]))
    a = _ceval2(e[1], env, X)
    b = _ceval2(e[2], env, X)
    if t == 'add':
        return HM.ctadd(a, b)
    if t == 'sub':
        return HM.ctsub(a, b)
    if t == 'mul':
        return T.cmul(a, b, X)
    raise ValueError(t)


HM.ceval = _ceval2


def ediv(a, b):
    return HM.ediv(a, b)


def qz(k):
    return {p: 0 for p in T.pairs(k)}


def poly_tm(Pa, r, k):
    Q = qz(k)
    Q[(0, 0)] = Pa.get((2, 0), 0)
    Q[(0, 1)] = Pa.get((1, 1), 0)
    Q[(1, 1)] = Pa.get((0, 2), 0)
    l = [Pa.get((1, 0), 0), Pa.get((0, 1), 0)] + [0] * (k - 2)
    return (Pa.get((0, 0), 0), l, Q, r)


def tshift2(a, o, h, k):
    c, l, Q, e = a
    q00, q01, q11 = Q[(0, 0)], Q[(0, 1)], Q[(1, 1)]
    c2 = c + ediv(l[0] * o[0] + l[1] * o[1], SC) + ediv(q00 * o[0] * o[0] + q01 * o[0] * o[1] + q11 * o[1] * o[1], SC * SC)
    l2 = [l[0] + ediv(2 * q00 * o[0] + q01 * o[1], SC), l[1] + ediv(q01 * o[0] + 2 * q11 * o[1], SC)] + [0] * (k - 2)
    Q2 = qz(k)
    Q2[(0, 0)], Q2[(0, 1)], Q2[(1, 1)] = q00, q01, q11
    e2 = e + 2 + (ediv(abs(h[0]), SC) + 1) + (ediv(abs(h[1]), SC) + 1)
    return (c2, l2, Q2, e2)


def cst_slot(re, im, e, k):
    return ((re, [0] * k, qz(k), e), (im, [0] * k, qz(k), e))


def par_slot(c, t, k):
    return ((c, [SC if s == t else 0 for s in range(k)], qz(k), 0), T.tconst(0, k))


def record(d, sigma, cj):
    """the tight record of lift sigma, conjugate flag cj (HVRK.HC.dL: rows 3..5 negated for sigma, Im rows for cj)"""
    P = [{(int(i), int(j)): int(v) for i, j, v in Pa} for Pa in d['P']]
    for a in range(12):
        neg = (sigma and (a % 6) in (3, 4, 5))
        if cj and a >= 6:
            neg = not neg
        if neg:
            P[a] = {m: -v for m, v in P[a].items()}
    return dict(pc=[int(x) for x in d['pc']], h=[int(x) for x in d['h']], P=P, rR=[int(x) for x in d['rR']],
                rI=[int(x) for x in d['rI']], chart=d.get('chart', 'plain'))


def stage1(D, cell_c, cell_h, ks):
    k = 2
    X = T.Ctx(k, list(cell_h))
    o = [cell_c[0] - D['pc'][0], cell_c[1] - D['pc'][1]]
    assert all(abs(o[t]) + cell_h[t] <= D['h'][t] for t in range(2)), 'subOK'
    env = {}
    for t in range(2):
        env[t] = par_slot(D['pc'][t] + o[t], t, k)
    for j in range(6):
        env[2 + j] = (tshift2(poly_tm(D['P'][j], D['rR'][j], k), o, D['h'], k),
                      tshift2(poly_tm(D['P'][6 + j], D['rI'][j], k), o, D['h'], k))
    for j in range(16):
        if j == 0:
            z = cst_slot(TCH, 0, TCH, k)
        elif j == 1:
            z = cst_slot(NCH, 0, NCH, k)
        elif j == 2:
            z = cst_slot(0, 0, SC, k)
        elif j in (13, 14, 15):
            z = cst_slot(ks[j - 13], 0, 0, k)
        else:
            z = cst_slot(0, 0, 0, k)
        env[8 + j] = z
    out, why = HM.run_prog(HM.r3_steps(), HM.N0, env, X)
    return out, why, X


def tball(a, h):
    return (a[0], [0, 0], qz(2), T.linmag(a, h) + T.quadmag(a, h) + a[3])


def check2(lits, cell_h, box, sg, s, zeta):
    k = 2
    X2 = T.Ctx(k, list(box[1]))
    env = {}
    for sl, L in lits.items():
        env[sl] = (tball(L[0], cell_h), tball(L[1], cell_h))
    env[8] = par_slot(box[0][0], 0, k)
    env[9] = par_slot(box[0][1], 1, k)
    zr, zi, ze = zeta
    env[10] = cst_slot(zr, zi, ze, k)
    out, why = HM.run_prog(hv_tail2(sg, s, 1), HM.NT, env, X2)
    if out is None:
        return False, ('tail', why)
    ok = any(all(HM.atom(out, X2, a) for a in cl) for cl in hv_fm2())
    return ok, None if ok else 'fm'


def search2(lits, cell_h, box, sg, s, zeta, stats, depth=0, maxdepth=30):
    stats['evals'] += 1
    ok, info = check2(lits, cell_h, box, sg, s, zeta)
    if ok:
        stats['leaves'] += 1
        return 'lf'
    if depth >= maxdepth or stats['evals'] > stats['maxevals']:
        stats['fails'].append((box, info))
        return None
    rt = box[1][0] / TCH
    rn = box[1][1] / NCH
    dd = 0 if rt >= rn else 1
    L, R = HM.halves(box, dd)
    tl = search2(lits, cell_h, L, sg, s, zeta, stats, depth + 1, maxdepth)
    if tl is None:
        return None
    tr = search2(lits, cell_h, R, sg, s, zeta, stats, depth + 1, maxdepth)
    if tr is None:
        return None
    return ('nd', dd, tl, tr)


def tm_json(a):
    c, l, Q, e = a
    return dict(c=str(c), l=[str(x) for x in l], Q={'%d,%d' % p: str(v) for p, v in Q.items()}, e=str(e))


def main():
    f, line, sigma, cj, F, i0, i1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), \
        int(sys.argv[6]), int(sys.argv[7])
    es = [int(x) for x in sys.argv[8:11]]
    maxe, outp = int(sys.argv[11]), sys.argv[12]
    ks = [2 ** (80 - e) for e in es]
    d = json.loads(open(f).read().split('\n')[line])
    D = record(d, bool(sigma), bool(cj))
    hc = [D['h'][t] // F for t in range(2)]
    cc = [D['pc'][t] - D['h'][t] + hc[t] * (2 * (i0 if t == 0 else i1) + 1) for t in range(2)]
    print('record', f.split('/')[-1], 'line', line, 'src', d.get('src'), 'root', d.get('root'), 'kill', d.get('kill'),
          'sigma', sigma, 'cj', cj, 'F', F, 'cell', i0, i1, 'scales e', es)
    out, why, X = stage1(D, cc, hc, ks)
    if out is None:
        print('STAGE1 FAIL', why)
        json.dump(dict(ok=False, why=str(why)), open(outp, 'w'))
        return
    pad = 1 << 20
    lits = {}
    for sl in OUT_SLOTS:
        z = out[sl]
        lits[sl] = ((z[0][0], z[0][1], z[0][2], z[0][3] + pad), (z[1][0], z[1][1], z[1][2], z[1][3] + pad))
        rel = (T.mag(z[0], hc) + T.mag(z[1], hc) - abs(z[0][0]) - abs(z[1][0])) / max(1, abs(z[0][0]) + abs(z[1][0]))
        print('lit slot', sl, 'rel spread %.3e' % rel)
    B2 = ([TCH, NCH], [TCH, NCH])
    res = []
    tot = 0
    for zw in ('1', 'w', 'wb'):
        for sg in (1, -1):
            for s in (1, -1):
                zeta = HM.zeta_ball(zw)
                stats = dict(leaves=0, evals=0, fails=[], maxevals=maxe)
                tr = search2(lits, hc, B2, sg, s, zeta, stats)
                if tr is None:
                    print('zeta', zw, 'sg', sg, 's', s, 'FAIL evals', stats['evals'], 'last', str(stats['fails'][-1:])[:300])
                else:
                    tot += HM.tree_size(tr)
                    print('zeta', zw, 'sg', sg, 's', s, 'OK leaves', HM.tree_size(tr), 'evals', stats['evals'])
                res.append(dict(zw=zw, sg=sg, s=s, zeta=list(zeta), tree=tr))
                sys.stdout.flush()
    print('total leaves', tot)
    json.dump(dict(ok=True, line=line, sigma=sigma, cj=cj, F=F, cell=[i0, i1], cc=[str(x) for x in cc], hc=[str(x) for x in hc],
                   es=es, lits={str(sl): [tm_json(L[0]), tm_json(L[1])] for sl, L in lits.items()}, branches=res),
              open(outp, 'w'))


if __name__ == '__main__':
    main()
