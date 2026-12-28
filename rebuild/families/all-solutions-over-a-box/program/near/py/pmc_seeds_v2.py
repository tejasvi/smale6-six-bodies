import sys
import os
import json
import time
from fractions import Fraction as Fr
import numpy as np
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pmc_core_v1 as PC
import pmc_keys_v1 as KM

KEYS = ['PNa', 'PNb', 'PNeP', 'PNeM', 'PNf']
_KS = {}


def kinds(G):
    if not _KS:
        for k in KEYS:
            _KS[k] = PC.Kind(G, k)
    return _KS


def fmt(x):
    return repr(float(x))


def continue_all(G, seeds, sp, tg):
    pass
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
            dz = np.linalg.solve(J, -F[..., None])[..., 0]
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


def checks(res, tg):
    pass
    w, q, t = tg
    bykey = {}
    for (k, i), v in res.items():
        bykey.setdefault(k, []).append((i, v[0]))
    minin = {}
    dup = []
    for k, L in bykey.items():
        best = (np.inf, None, None)
        for a in range(len(L)):
            for b in range(a + 1, len(L)):
                d = float(np.max(np.abs(L[a][1] - L[b][1])))
                if d < best[0]:
                    best = (d, L[a][0], L[b][0])
                if d < 1e-6:
                    dup.append('%s%d=%s%d' % (k, L[a][0], k, L[b][0]))
        minin[k] = best
    LP = []
    for k in ('PNb', 'PNeP', 'PNeM', 'PNf'):
        for i, z in bykey.get(k, []):
            LP.append((k, i, KM.key_to_lp1(k, z[None], w, q, t)[0]))
    minx = (np.inf, None)
    for a in range(len(LP)):
        for b in range(a + 1, len(LP)):
            if LP[a][0] == LP[b][0]:
                continue
            d = float(np.max(np.abs(LP[a][2] - LP[b][2])) / max(1.0, np.max(np.abs(LP[a][2]))))
            if d < minx[0]:
                minx = (d, '%s%d~%s%d' % (LP[a][0], LP[a][1], LP[b][0], LP[b][1]))
            if d < 1e-6:
                dup.append('%s%d~%s%d' % (LP[a][0], LP[a][1], LP[b][0], LP[b][1]))
    return minin, minx, dup


def last_digits(seeds, f):
    """on the way without AVX-512: the numbers of zeta and pt with the last digits that they had when the cell was first written; the file holds the differences in units of the last place:
    . = 0, a to y = 1 to 25, A to Y = -1 to -25, any other number in brackets"""
    import re
    import struct
    d = [0 if x == '.' else int(x[1:-1]) if x[0] == '(' else ord(x) - 96 if x > 'Z' else 64 - ord(x) for x in re.findall(r'\(-?\d+\)|[.a-yA-Y]', open(f).read())]
    if len(d) != sum(2 * len(s['zeta']) + len(s['pt']) for s in seeds):
        raise SystemExit('start digits: other number of numbers')
    d = iter(d)

    def shift(v):
        return fmt(struct.unpack('<d', struct.pack('<q', struct.unpack('<q', struct.pack('<d', float(v)))[0] + next(d)))[0])
    for s in seeds:
        s['zeta'] = [[shift(v) for v in z] for z in s['zeta']]
        s['pt'] = [shift(v) for v in s['pt']]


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
    if os.environ.get('START_DIGITS'):
        last_digits(seeds, os.environ['START_DIGITS'])
    D = {'tool': 'pmc_seeds_v1', 'source': os.path.basename(src), 'source_target_wqt': S['target_wqt'],
         'target_wqt': [fmt(w), fmt(q), fmt(t)], 'seeds': seeds, 'check': extra}
    with open(path, 'w') as fo:
        json.dump(D, fo)


def one(G, src, tg, outp):
    tw, seeds, S = PC.load_seeds(src)
    t0 = time.time()
    res = continue_all(G, seeds, tw, tg)
    minin, minx, dup = checks(res, tg)
    nfail = sum(1 for v in res.values() if not v[1])
    ndis = sum(1 for v in res.values() if any((a is None or a > 1e-6) for a in v[2].values()))
    maxres = max(v[3] for v in res.values())
    extra = {'n': len(res), 'track_fail': nfail, 'path_disagree': ndis, 'max_row_res': maxres,
             'min_within_key': {k: [v[0], v[1], v[2]] for k, v in minin.items()}, 'min_cross_key_lp1': list(minx), 'duplicates': dup,
             'disagree_classes': sorted('%s%d' % k for k, v in res.items() if any((a is None or a > 1e-6) for a in v[2].values())),
             'secs': round(time.time() - t0, 1)}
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
    elif mode == 'cell':
        src = sys.argv[3]
        w0, w1, q0, q1, t0, t1 = [float(Fr(x)) for x in sys.argv[4:10]]
        e = one(G, src, ((w0 + w1) / 2, (q0 + q1) / 2, (t0 + t1) / 2), sys.argv[10])
        print(json.dumps(e))
    elif mode == 'cellauto':
        import glob as _g
        w0, w1, q0, q1, t0, t1 = [float(Fr(x)) for x in sys.argv[4:10]]
        c = ((w0 + w1) / 2, (q0 + q1) / 2, (t0 + t1) / 2)
        cand = []
        for f in sorted(_g.glob(sys.argv[3])):
            cand.append((f, [float(v) for v in json.load(open(f))['target_wqt']]))
        f, tw = min(cand, key=lambda s: (s[1][0] - c[0]) ** 2 + (s[1][1] - c[1]) ** 2 + (s[1][2] - c[2]) ** 2)
        e = one(G, f, c, sys.argv[10])
        e['source_file'] = f
        print(json.dumps(e))
    elif mode == 'grid':
        sdir, slot, odir = sys.argv[3], sys.argv[4], sys.argv[5]
        WL = [float(x) for x in sys.argv[6].split(',')]
        QL = [float(x) for x in sys.argv[7].split(',')]
        TL = [float(x) for x in sys.argv[8].split(',')]
        rule = sys.argv[9].split(',') if len(sys.argv) > 9 else ['O', 'P', 'M', 'N']
        srcs = []
        for X in rule:
            f = os.path.join(sdir, 'seedsR49_%s_%s.json' % (slot, X))
            if os.path.exists(f):
                srcs.append((X, f, [float(v) for v in json.load(open(f))['target_wqt']]))
        os.makedirs(odir, exist_ok=True)
        summ = open(os.path.join(odir, 'SEEDS_%s_summary.tsv' % slot), 'a')
        for w in WL:
            for q in QL:
                for T in TL:
                    t = T ** (1.0 / 3.0)
                    X, f, sp = min(srcs, key=lambda s: (s[2][0] - w) ** 2 + (s[2][1] - q) ** 2 + (s[2][2] - t) ** 2)
                    outp = os.path.join(odir, 'seedsPMC_%s_w%s_q%s_T%s.json' % (slot, ('%.3f' % w)[2:], ('%.3f' % q)[2:], ('%.1f' % T)[2:]))
                    e = one(G, f, (w, q, t), outp)
                    line = '%s\t%.4f\t%.4f\t%.1f\t%.7f\t%s\t%d\t%d\t%d\t%.1e\t%s\t%s\t%s\t%.1fs' % (
                        slot, w, q, T, t, X, e['n'], e['track_fail'], e['path_disagree'], e['max_row_res'],
                        ' '.join('%s:%.2e' % (k, v[0]) for k, v in sorted(e['min_within_key'].items())),
                        '%.2e:%s' % (e['min_cross_key_lp1'][0], e['min_cross_key_lp1'][1]), ','.join(e['disagree_classes']) or '-', e['secs'])
                    summ.write(line + '\n')
                    summ.flush()
                    print('SEED ' + line + ((' DUP ' + ','.join(e['duplicates'])) if e['duplicates'] else ''), flush=True)
        summ.close()
    print('DONE', flush=True)


if __name__ == '__main__':
    main()
