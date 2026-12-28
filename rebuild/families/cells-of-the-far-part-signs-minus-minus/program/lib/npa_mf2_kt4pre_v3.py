#!/usr/bin/env python3
"""tube records of order 4 out of those of order 2, with the expression that excludes the solution"""
import sys
_ROOT = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import os
import json
import time
import math
import cmath
from fractions import Fraction
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.path.insert(0, (_ROOT + '/ext_box'))
import npa_kt4_core_v1 as C4  # noqa: E402
import npa_kt4_killdiag_v1 as KD  # noqa: E402
sys.path.insert(0, (_ROOT + '/ext_box'))
import kt43c_twin_v2 as TW  # noqa: E402
G = KD.G

ORDER = ['TKp', 'TKm', 'T2p', 'T2m', 'T3rep', 'T3rem', 'T3ab', 'S', 'TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T3Xab', 'T2Xp', 'T2Xm']
NEW_PFEX2 = ['TXKp', 'TXKm', 'T3Xrep', 'T3Xrem', 'T2Xp', 'T2Xm']
NEW_PFEB3 = ['TXKpBs', 'TXKmBs', 'T3XrepBs', 'T3XremBs', 'T2XpB', 'T2XmB']
SC = 2 ** 80
MINDIST = float(os.environ.get('MINDIST', '0.5'))


def dist(a, b):
    s = 0.0
    for u, v in zip(a, b):
        if u == 0 or v == 0:
            s += abs(u - v)
            continue
        s += abs(math.log(abs(u)) - math.log(abs(v)))
        d = abs(cmath.phase(u) - cmath.phase(v))
        s += min(d, 2 * math.pi - d)
    return s


def flipZ_sgC(z):
    return [z[0], z[1], z[2], z[3], -z[4], -z[5], -z[6]]


def dist_negc(a, b):
    return min(dist(a, b), dist(a, flipZ_sgC(b)))


def mind_by_key(bykey, Zmap):
    out = {}
    for k, ids in bykey.items():
        m = float('inf')
        for i in range(len(ids)):
            if ids[i] not in Zmap:
                continue
            for j in range(i + 1, len(ids)):
                if ids[j] not in Zmap:
                    continue
                m = min(m, dist_negc(Zmap[ids[i]], Zmap[ids[j]]))
        out[k] = m
    return out


def main():
    genx, pfeb, tag, slot, outdir = sys.argv[1:6]
    recfiles = sys.argv[6:]
    TX = json.load(open(genx))
    TB = json.load(open(pfeb))
    pfex2_path = os.environ['PFEX2']
    TX2 = json.load(open(pfex2_path)) if (pfex2_path and os.path.exists(pfex2_path)) else None
    SKIND = os.environ.get('SKIND') or list(TB['kinds'].keys())[0]
    SMENU = TB['kinds'][SKIND].get('menu') or TB.get('menu')
    ONLY = set(int(x) for x in os.environ.get('ONLYIDX', '').split(',') if x.strip())
    ONLYKEY = set(x for x in os.environ.get('ONLYKEY', '').split(',') if x.strip())
    recs = []
    for f in recfiles:
        recs += [json.loads(x) for x in open(f) if x.strip()]
    Z = {r['idx']: [complex(r['cR'][j] / SC, r['cI'][j] / SC) for j in range(r['n'])] for r in recs}
    pfe = sorted([r['idx'] for r in recs if r['key'] == 'PFe'], key=lambda ix: abs(Z[ix][3]))
    S = set(pfe[:12])
    bykey = {}
    for r in recs:
        bykey.setdefault(r['key'], []).append(r['idx'])
    mind_pre = mind_by_key(bykey, Z)
    Z_post = {}
    H = {}
    os.makedirs(outdir, exist_ok=True)
    out = open(os.path.join(outdir, tag + '.jsonl'), 'w')
    ngood, nS, worst, nproc = 0, 0, 0.0, 0
    t_all = time.time()
    for r in recs:
        if (ONLY and r['idx'] not in ONLY) or (ONLYKEY and r['key'] not in ONLYKEY):
            continue
        key, ix = r['key'], r['idx']
        isS = ix in S
        kind = SKIND if isS else key
        spec = (TB if isS else TX)['kinds'][kind]
        gpath = pfeb if isS else genx
        z = list(Z[ix])
        lo = [Fraction(r['pc'][t] - r['h'][t], SC) for t in range(3)]
        hi = [Fraction(r['pc'][t] + r['h'][t], SC) for t in range(3)]
        box3 = ','.join('%s:%s' % (a, b) for a, b in zip(lo, hi))
        res = {'idx': ix, 'key': key, 'kind': kind, 'group': 'S' if isS else '-', 'good': False}
        t0 = time.time()
        try:
            if isS:
                z[5], z[6] = z[5] / z[3], z[6] / z[3]
            zeta = [(v.real, v.imag) for v in z]
            rec = C4.build(spec, kind, zeta, box3, H, want_kills=False)
            D = rec['D']
            zp = [complex(D['cR'][j] / SC, D['cI'][j] / SC) for j in range(7)]
            if isS:
                zp[5], zp[6] = zp[5] * zp[3], zp[6] * zp[3]
            Z_post[ix] = zp
            Q = [KD.to_tuple(q) for q in rec['Q']]

            def sig(v):
                if v < 3:
                    return ('var', v)
                return ('add', ('var', v + 1), Q[v - 3])

            if isS and SMENU:
                kids = [k for k in SMENU if k in spec['kills']] + sorted(k for k in spec['kills'] if k not in SMENU)
            else:
                kids = [k for k in ORDER if k in spec['kills']] + sorted(k for k in spec['kills'] if k not in ORDER)
            kmarg = {}
            for kid in kids:
                pk, mg = KD.posT4(D, KD.subst_ok(KD.to_tuple(spec['kills'][kid]), sig, {}))
                kmarg[kid] = [bool(pk), mg]
                if pk and mg is not None and mg >= 0.02:
                    break
            ev = [k for k in kids if k in kmarg]
            first = [k for k in ev if kmarg[k][0] and kmarg[k][1] is not None and kmarg[k][1] >= 0.02]
            passing = [k for k in ev if kmarg[k][0]]
            pick = first[0] if first else (max(passing, key=lambda k: kmarg[k][1] if kmarg[k][1] is not None else -1e9) if passing else None)

            # Fallback to PFeX2 / PFeB3 kills ONLY if all standard PFe / PFeB2 kills failed
            if pick is None and key == 'PFe' and TX2 is not None:
                nkind = 'PFeB3' if isS else 'PFeX2'
                nspec = TX2['kinds'][nkind]
                nkids = NEW_PFEB3 if isS else NEW_PFEX2
                for kid in nkids:
                    pk, mg = KD.posT4(D, KD.subst_ok(KD.to_tuple(nspec['kills'][kid]), sig, {}))
                    kmarg[kid] = [bool(pk), mg]
                    if pk and mg is not None and mg >= 0.02:
                        break
                nev = [k for k in nkids if k in kmarg]
                nfirst = [k for k in nev if kmarg[k][0] and kmarg[k][1] is not None and kmarg[k][1] >= 0.02]
                npass = [k for k in nev if kmarg[k][0]]
                npick = nfirst[0] if nfirst else (max(npass, key=lambda k: kmarg[k][1] if kmarg[k][1] is not None else -1e9) if npass else None)
                if npick is not None:
                    pick = npick
                    kind = nkind
                    spec = nspec
                    gpath = pfex2_path
                    res['kind'] = kind

            res['kill_margins'] = kmarg
            if pick is not None:
                res['kill'], res['kill_margin'] = pick, kmarg[pick][1]
            nz = {}
            for nm in (['ex', 'ey'] + (['eL'] if isS else [])):
                if nm in spec:
                    try:
                        nz[nm] = bool(G.nzE(D, KD.subst_ok(KD.to_tuple(spec[nm]), sig, {})))
                    except Exception as ex:
                        nz[nm] = repr(ex)[:80]
            res['nz'] = nz
            R = dict(rec)
            R['meta'] = dict(rec['meta'])
            R['meta']['trees3'] = gpath
            R['meta']['key'] = kind
            R['kill'] = res.get('kill')
            D3, _ = TW.d3_of(R)
            n = D3['n']
            slopes = [[TW.GA.slope3(D3['F'][i], 3 + j, 3 + n) for j in range(n)] for i in range(n)]
            _, Mm = TW.T2.parts(D3, slopes)
            e0 = [TW.cdiv(x, SC) for x in TW.rowq(D3, Mm, False)]
            e2 = [TW.cdiv(x, SC) for x in TW.rowq(D3, Mm, True, rows_canon=False)]
            rr = list(D3['rR']) + list(D3['rI'])
            res['ell_cend'] = e2
            res['ellr_plain'] = max(e0[a] / rr[a] for a in range(2 * n))
            res['ellr_cend'] = max(e2[a] / rr[a] for a in range(2 * n))
            res['ok_cend'] = all(e2[a] < rr[a] for a in range(2 * n))
            res['good'] = bool(res['ok_cend'] and res.get('kill') and all(v is True for v in nz.values()))
            rec.pop('F', None)
            R2 = dict(rec)
            R2['meta'] = dict(rec['meta'])
            R2['meta']['trees3'] = gpath
            R2['meta']['key'] = kind
            res['rec'] = R2
        except Exception as ex:
            res['error'] = repr(ex)[:300]
        res['secs'] = round(time.time() - t0, 1)
        nproc += 1
        ngood += res['good']
        nS += (res['good'] and isS)
        if isinstance(res.get('ellr_cend'), float):
            worst = max(worst, res['ellr_cend'])
        out.write(json.dumps(res) + '\n')
        out.flush()
    out.close()
    mind_post = mind_by_key(bykey, Z_post) if Z_post else mind_pre
    mind = {k: min(mind_pre.get(k, float('inf')), mind_post.get(k, float('inf'))) for k in bykey}
    flags = []
    if len(recs) != 120:
        flags.append('NREC%d' % len(recs))
    if any(v < 1e-6 for v in mind.values()):
        flags.append('DUP')
    elif any(v < MINDIST for v in mind.values()):
        flags.append('NEGC_DUP')
    if ngood < nproc:
        flags.append('FAIL%d' % (nproc - ngood))
    print('INDEX\t%s\t%s\t%d\t%d\t%d\t%.4g\t%s\t%s\t%.0f' % (tag, slot, nproc, ngood, nS, worst,
          ','.join('%s:%.3g' % (k, v) for k, v in sorted(mind.items())), ','.join(flags) or 'OK', time.time() - t_all), flush=True)


if __name__ == '__main__':
    main()
