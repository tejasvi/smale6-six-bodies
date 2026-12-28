#!/usr/bin/env python3
"""the stored solutions followed to another point (w, q, t) along three paths that have to agree"""
import sys
import os
import json
import time
import glob
from fractions import Fraction as Fr
import numpy as np
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mc2_core_v1 as PC  # noqa: E402
import fixed_linear as FL

KEYS = ['PFcP', 'PFcM', 'PFe', 'PFf', 'PFdP', 'PFdM', 'PFaPP', 'PFaMM', 'PFbPP', 'PFbMM']
_KS = {}


def kinds(G):
    if not _KS:
        for k in KEYS:
            _KS[k] = PC.Kind(G, k)
    return _KS


def fmt(x):
    return repr(float(x))


def continue_all(G, seeds, sp, tg):
    KS = kinds(G)
    out = {}
    sp = np.array(sp, dtype=float)
    tg = np.array(tg, dtype=float)
    paths = {'S': np.stack([sp, (sp + tg) / 2, tg]), 'W': np.stack([sp, [tg[0], sp[1], sp[2]], tg]), 'Q': np.stack([sp, [sp[0], tg[1], tg[2]], tg])}
    for key in KEYS:
        cl = [(i, z) for k, i, z in seeds if k == key]
        if not cl:
            continue
        Z0 = np.array([z for _, z in cl])
        m = len(cl)
        R = {pn: PC.track(G, KS[key], Z0, np.repeat(wp[None], m, axis=0)) for pn, wp in paths.items()}
        P = PC.params(G, key, np.full(m, tg[0]), np.full(m, tg[1]), np.full(m, tg[2]))
        Zs = R['S']['z'].copy()
        for _ in range(3):
            F, J, _ = KS[key].ev(P, Zs)
            dz = FL.solve(J, -F[..., None])[..., 0]
            ok = np.all(np.isfinite(dz), axis=1)
            Zs[ok] += dz[ok]
        F, J, _ = KS[key].ev(P, Zs)
        res = np.max(np.abs(F), axis=1)
        rs = PC.relsv(J, Zs)
        for a, (i, _) in enumerate(cl):
            agree = {}
            for pn in ('W', 'Q'):
                if R[pn]['ok'][a] and R['S']['ok'][a]:
                    agree[pn] = float(np.max(np.abs(R[pn]['z'][a] - R['S']['z'][a])))
                else:
                    agree[pn] = None
            out[(key, i)] = (Zs[a], bool(R['S']['ok'][a]), agree, float(res[a]), float(rs[a]), float(R['S']['minsv'][a]), float(R['S']['maxz'][a]))
    return out


def checks(res):
    bykey = {}
    for (k, i), v in res.items():
        bykey.setdefault(k, []).append((i, v[0]))
    minin, minneg, dup = {}, {}, []
    flip = np.array([1, 1, 1, 1, -1, -1, -1])
    for k, L in bykey.items():
        best = (np.inf, None, None)
        bneg = (np.inf, None, None)
        for a in range(len(L)):
            for b in range(a + 1, len(L)):
                d = float(np.max(np.abs(L[a][1] - L[b][1])))
                dn = min(d, float(np.max(np.abs(L[a][1] - flip * L[b][1]))))
                if d < best[0]:
                    best = (d, L[a][0], L[b][0])
                if dn < bneg[0]:
                    bneg = (dn, L[a][0], L[b][0])
                if d < 1e-6:
                    dup.append('%s%d=%s%d' % (k, L[a][0], k, L[b][0]))
        minin[k] = best
        minneg[k] = bneg
    return minin, minneg, dup


def write_seed(G, path, S, src, res, tg, extra):
    w, q, t = tg
    seeds = []
    for s in S['seeds']:
        k, i = s['key'], int(s['idx'])
        z, ok, agree, rr, rs, msv, mz = res[(k, i)]
        p = PC.params(G, k, np.array([w]), np.array([q]), np.array([t]))[0]
        seeds.append({'idx': i, 'key': k, 'zeta': [[fmt(v.real), fmt(v.imag)] for v in z], 'pt': [fmt(x) for x in p], 'row_res': '%.4e' % rr,
                      'path_agree': {pn: (None if v is None else float('%.3e' % v)) for pn, v in agree.items()}, 'relsv': float('%.3e' % rs),
                      'minsv_path': float('%.3e' % msv), 'maxz_path': float('%.3e' % mz), 'tracked': ok})
    D = {'tool': 'mc2_seeds_v1', 'source': os.path.abspath(src), 'source_target_wqt': S['target_wqt'],
         'target_wqt': [fmt(w), fmt(q), fmt(t)], 'seeds': seeds, 'check': extra}
    tmp = path + '.tmp'
    with open(tmp, 'w') as fo:
        json.dump(D, fo)
    os.replace(tmp, path)


def one(G, src, tg, outp):
    tw, seeds, S = PC.load_seeds(src)
    t0 = time.time()
    res = continue_all(G, seeds, tw, tg)
    minin, minneg, dup = checks(res)
    nfail = sum(1 for v in res.values() if not v[1])
    dis = sorted('%s%d' % k for k, v in res.items() if any((a is None or a > 1e-6) for a in v[2].values()))
    maxres = max(v[3] for v in res.values())
    extra = {'n': len(res), 'track_fail': nfail, 'path_disagree': len(dis), 'max_row_res': maxres,
             'min_within_key': {k: [v[0], v[1], v[2]] for k, v in minin.items()},
             'min_within_key_negc': {k: [v[0], v[1], v[2]] for k, v in minneg.items()}, 'duplicates': dup,
             'disagree_classes': dis, 'maxz': max(v[6] for v in res.values()), 'secs': round(time.time() - t0, 1)}
    write_seed(G, outp, S, src, res, tg, extra)
    return extra


def main():
    mode = sys.argv[1]
    G = PC.load_gen(sys.argv[2])
    if mode == 'one':
        src = sys.argv[3]
        w, q, T = float(Fr(sys.argv[4])), float(Fr(sys.argv[5])), float(Fr(sys.argv[6]))
        e = one(G, src, (w, q, T ** (1.0 / 3.0)), sys.argv[7])
        print(json.dumps(e))
    elif mode == 'grid':
        sglob, slot, odir = sys.argv[3], sys.argv[4], sys.argv[5]
        WL = [float(x) for x in sys.argv[6].split(',')]
        QL = [float(x) for x in sys.argv[7].split(',')]
        TL = [float(x) for x in sys.argv[8].split(',')]
        srcs = []
        for f in sorted(glob.glob(sglob)):
            J = json.load(open(f))
            if J.get('root', slot) != slot and ('_%s_' % slot) not in os.path.basename(f):
                continue
            srcs.append((f, [float(v) for v in J['target_wqt']]))
        os.makedirs(odir, exist_ok=True)
        summ = open(os.path.join(odir, 'SEEDS_%s_summary.tsv' % slot), 'a')
        for w in WL:
            for q in QL:
                if w ** 12 * (2 + q ** 12) >= 1:
                    continue
                for T in TL:
                    t = T ** (1.0 / 3.0)
                    outp = os.path.join(odir, 'szMCG_%s_w%s_q%s_T%s.json' % (slot, ('%.4f' % w)[2:], ('%.4f' % q)[2:], '%04d' % int(round(1000 * T))))
                    if os.path.exists(outp):
                        continue
                    f, sp = min(srcs, key=lambda s: (s[1][0] - w) ** 2 + (s[1][1] - q) ** 2 + (s[1][2] - t) ** 2)
                    e = one(G, f, (w, q, t), outp)
                    line = '%s\t%.4f\t%.4f\t%.3f\t%.7f\t%s\t%d\t%d\t%d\t%.1e\t%s\t%s\t%.3g\t%s\t%.1fs' % (
                        slot, w, q, T, t, os.path.basename(f), e['n'], e['track_fail'], e['path_disagree'], e['max_row_res'],
                        ' '.join('%s:%.2e' % (k, v[0]) for k, v in sorted(e['min_within_key'].items())),
                        ' '.join('%s:%.2e' % (k, v[0]) for k, v in sorted(e['min_within_key_negc'].items())), e['maxz'],
                        ','.join(e['disagree_classes']) or '-', e['secs'])
                    summ.write(line + '\n')
                    summ.flush()
                    print('SEED ' + line + ((' DUP ' + ','.join(e['duplicates'])) if e['duplicates'] else ''), flush=True)
        summ.close()
    print('DONE', flush=True)


if __name__ == '__main__':
    main()
