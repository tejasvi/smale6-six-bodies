import json
import os
import sys
import time
from fractions import Fraction as F

_a = list(sys.argv)
os.environ.setdefault('K1_DO', '6')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v9t as R
import fastdigits_v1
fastdigits_v1.install(R.TR.G.T)
sys.argv = [_a[0], 'x', 'x', '0', '0', 'NONE']
sys.path.insert(0, '@ROOT@/p06/py')
import ds_thin_search_v3 as S
sys.argv = _a
DO0, REG, PAIR = R.DO0, float(os.environ.get('REGSECS', '240')), float(os.environ.get('PAIRSECS', '150'))
nm = lambda p: ''.join('%d%s' % (int(a), '+' if h else '-') for a, h in p)


def region(X, path, do):
    X.start = [(int(a), bool(h)) for a, h in path]; X.do = do + len(path); X.dmax = max(24, X.do); X.t0 = time.time(); X.lim = REG; X.pieces = []
    X.st = dict(nodes=0, m=0, out=0, ph=0, up=0, ang=0, labs=0, L=0, sz=0, mir=0, certs=0, maxdep=0)
    d = X.solve()
    if d['why'] and not d['why'].startswith('left open'): raise RuntimeError('stop without a list: ' + d['why'][:200])
    return d


def pair(rec, sgn):
    KM, O, env = S.G.root_env(S.PC.rec_of(rec), S.G.kits(64, 192))
    st = dict(nodes=0, open=0, cut=0, dep={}, why={}, openp=[], diag=[])
    return S.tree(KM, O, env, sgn, ['m', 'ps', 'pc'], 9, st, time.time() + PAIR), st


def main():
    ls, r0, n, rf, od = _a[1], int(_a[2]), int(_a[3]), _a[4], _a[5]; LS = float(_a[6]) if len(_a) > 6 else 3600.0
    rows = [ln.rstrip('\n').split('\t') for ln in open(ls)][r0 - 1:r0 - 1 + n]
    need, rec = {r[0] for r in rows}, {}
    for ln in open(rf):
        i = ln.find('"id": "') + 7; k = ln[i:ln.index('"', i)]
        if k in need: rec[k] = json.loads(ln)
    f = {x: open(os.path.join(od, x + '.jsonl'), 'w') for x in ('lift', 'mixed', 'rest', 'state')}
    for r in rows:
        d = rec[r[0]]; lf = r[1]
        if d['lean'][0] != r[4] or d['lean'][2] != r[5] or lf not in d['lifts']: sys.exit('MISMATCH %s' % r)
        T0 = time.time(); X = R.LiftS(dict(d, start=[]), lf, REG, 24)
        q = [([(0, bool(i & 2)), (1, bool(i & 1))], DO0) for i in range(4)]; P, left, cnt = [], [], dict(regions=0, late=0, resist=0, pair=0, pair_failed=0)
        tot = dict(certs=0, ang=0, nodes=0)
        while q:
            path, do = q.pop(0)
            if time.time() - T0 > LS: left.append(dict(path=[[a, bool(h)] for a, h in path], rec=None, lab='time', places=X.places(path))); continue
            e = region(X, path, do); cnt['regions'] += 1
            for k in tot: tot[k] += e['stats'].get(k, 0)
            P += [dict(path=x['path'], kind='v6', rec=x.get('rec'), tree=x['tree']) for x in e['parts']]
            for x in e['open']:
                p = [(int(a), bool(h)) for a, h in x['path']]
                if x['lab'] == 'time': cnt['late'] += 1; q.append((p, max(3, DO0 - 1))); continue
                cnt['resist'] += 1; t = None
                if x['rec']: t, st = pair(x['rec'], X.sgn)
                if t: cnt['pair'] += 1; P.append(dict(path=x['path'], kind='pair', rec=x['rec'], tree=t[0], leaves=t[1])); continue
                cnt['pair_failed'] += 1
                ax = min((a for a in range(3) if sum(1 for b, _ in p if b == a) < X.v2[a]), key=lambda a: sum(1 for b, _ in p if b == a), default=2)
                q += [(p + [(ax, h)], 2) for h in (False, True)]
        ks = sorted(tuple((int(a), bool(h)) for a, h in x['path']) for x in P + left); vol = sum((F(1, 2 ** len(k)) for k in ks), F(0)); pf = all(b[:len(a)] != a for a, b in zip(ks, ks[1:]))
        whole = vol == 1 and pf; np_ = sum(x['kind'] == 'pair' for x in P); secs = round(time.time() - T0, 1); P.sort(key=lambda x: [(int(a), bool(h)) for a, h in x['path']])
        base = dict(cert_id=r[0], lift=lf, module=d['lean'][0], ns=d['lean'][1], cert=d['lean'][2], claims=d.get('claims'), chart='factored_mix1', W=X.W)
        res = 'BAD COVER' if not whole else 'open' if left else 'mixed' if np_ else 'v6'
        if res == 'v6':
            f['lift'].write(json.dumps(dict(base, ok=True, why=None, parts=[dict(path=x['path'], rec=x['rec'], tree=x['tree']) for x in P], n=len(P), stats=dict(tot, maxdep=max(len(k) for k in ks)), al=True, region=None, secs=secs, places=len(X.X), unit=r[0], open=[],
                                            covered='1', prefix_free=True)) + '\n')
        elif res == 'mixed':
            f['mixed'].write(json.dumps(dict(base, parts=P, covered=1, prefix_free=True, n_v6=len(P) - np_, n_pair=np_, secs=secs)) + '\n')
        else:
            f['rest'].write(json.dumps(dict(base, parts=P, open=left, covered=str(vol), prefix_free=pf, result=res, secs=secs)) + '\n')
        f['state'].write(json.dumps(dict(cert_id=r[0], lift=lf, result=res, pieces=len(P), pair=np_, open=len(left), covered=str(vol), secs=secs, **{'c_' + k: v for k, v in cnt.items()}, certs=tot['certs'], blocks=tot['ang'])) + '\n')
        print(r[0], lf, res, 'pieces', len(P), 'pair', np_, 'open', len(left), 'covered', vol, cnt, tot, 'secs', secs, flush=True)
        for g in f.values(): g.flush()
    print('FULL lifts', len(rows), flush=True)


if __name__ == '__main__':
    main()
