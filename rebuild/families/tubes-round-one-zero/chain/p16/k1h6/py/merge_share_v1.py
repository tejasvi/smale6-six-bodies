import collections, glob, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import law_check_v4 as LC
out = sys.argv[1]; os.makedirs(out, exist_ok=True); key = lambda p: tuple((int(a), bool(h)) for a, h in p); G = collections.OrderedDict()
for t in sys.argv[2:]:
    for f in ('lift', 'mixed', 'dz', 'own', 'half', 'rest'):
        p = os.path.join(t, f + '.jsonl')
        for l in (open(p) if os.path.exists(p) else ()): d = json.loads(l); G.setdefault((d['cert_id'], d['lift']), []).append((t, d))
fh = {x: open(os.path.join(out, x + '.jsonl'), 'w') for x in ('lift', 'mixed', 'dz', 'own', 'half', 'rest', 'state')}; cnt = collections.Counter(); badc = []
for (c, lf), L in G.items():
    P, O, diff, secs = {}, {}, 0, 0.0
    for t, d in L:
        secs += float(d.get('secs') or 0)
        for x in d['parts']:
            x = dict(x, kind=x.get('kind', 'v6')); k = key(x['path'])
            if k in P: diff += P[k].get('tree') != x.get('tree')
            else: P[k] = x
        for x in d.get('open') or []:
            if x.get('lab') != 'other share': O[key(x['path'])] = dict(path=x['path'], rec=None, lab=x.get('lab'))
    for k in [k for k in O if k in P]: del O[k]
    nlaw = 0
    for k, x in list(P.items()):
        if any(s.startswith('.dz') and not LC.leaf(s)[0] for s in x.get('leaves') or []): O[k] = dict(path=x['path'], rec=None, lab='law'); del P[k]; nlaw += 1
    ks = sorted(list(P) + list(O)); vol = sum((F(1, 2 ** len(k)) for k in ks), F(0)); pf = all(b[:len(a)] != a for a, b in zip(ks, ks[1:])); d = L[0][1]
    base = {x: d.get(x) for x in ('cert_id', 'lift', 'module', 'ns', 'cert', 'claims', 'chart', 'W')}; Q = [P[k] for k in sorted(P)]; np_ = sum(x['kind'] != 'v6' for x in Q); nz = sum(x['kind'] == 'dz' for x in Q); no = sum(x['kind'] == 'pairO' or 1 in x.get('own', []) for x in Q); nh = sum(x['kind'] == 'half' for x in Q)
    res = 'BAD COVER' if vol != 1 or not pf else 'open' if O else 'half' if nh else 'own' if no else 'dz' if nz else 'mixed' if np_ else 'v6'; cnt[res] += 1; secs = round(secs, 1)
    if res == 'BAD COVER': badc.append((c, lf, len(L), str(float(vol)), pf))
    if res == 'v6': fh['lift'].write(json.dumps(dict(base, ok=True, why=None, parts=[dict(path=x['path'], rec=x['rec'], tree=x['tree']) for x in Q], n=len(Q), stats=dict(maxdep=max(len(k) for k in ks)), al=True, region=None, secs=secs, unit=c, open=[], covered='1', prefix_free=True)) + '\n')
    elif res == 'dz': fh['dz'].write(json.dumps(dict(base, parts=Q, covered=1, prefix_free=True, n_v6=len(Q) - np_, n_dz=nz, n_pair=np_ - nz, form='every sign choice (z)', secs=secs)) + '\n')
    elif res == 'mixed': fh['mixed'].write(json.dumps(dict(base, parts=Q, covered=1, prefix_free=True, n_v6=len(Q) - np_, n_pair=np_, secs=secs)) + '\n')
    elif res in ('own', 'half'): fh[res].write(json.dumps(dict(base, parts=Q, covered=1, prefix_free=True, n_v6=len(Q) - np_, n_pair=np_, n_own_only=no, n_half=nh, form='own orientation only (zO)' if no and not nh else 'zeta /= 1 closed' + (' (own orientation only)' if no else '') + ', zeta = 1 open on half_open', half_open=[x['path'] for x in Q if x['kind'] == 'half'], secs=secs)) + '\n')
    else: fh['rest'].write(json.dumps(dict(base, parts=Q, open=[O[k] for k in sorted(O)], covered=str(vol), prefix_free=pf, result=res, secs=secs)) + '\n')
    fh['state'].write(json.dumps(dict(cert_id=c, lift=lf, result=res, pieces=len(Q), pair=np_ - nz, dz=nz, own_only=no, half=nh, open=len(O), covered=str(vol), secs=secs, shares=len(L), same_path_other_tree=diff, law_opened=nlaw)) + '\n')
print('lifts', len(G), dict(cnt), 'bad cover', badc[:5])
