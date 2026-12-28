import json, sys
from fractions import Fraction as F
L = {}
for fn in sys.argv[2:]:
    for ln in open(fn):
        d = json.loads(ln); u = d.get('unit') or d['cert_id'].split('#')[0]
        L.setdefault((u, d['lift']), []).append(d)
key = lambda x: tuple((int(a), bool(h)) for a, h in x['path'])
n = c = bad = 0
with open(sys.argv[1], 'x') as g:
    for (u, lf), ds in sorted(L.items()):
        cl = {}; op = {}
        for d in ds:
            for x in d['parts']: cl[key(x)] = x
            for x in d.get('open') or []: op[key(x)] = x
        op = {k: x for k, x in op.items() if not any(q[:len(k)] == k for q in cl) and not any(q != k and q[:len(k)] == k for q in op)}
        ks = sorted(list(cl) + list(op)); pf = all(b[:len(a)] != a for a, b in zip(ks, ks[1:]))
        vol = sum((F(1, 2 ** len(k)) for k in ks), F(0)); stop = [d['why'] for d in ds if d.get('why') and not d['why'].startswith('left open')]
        whole = pf and vol == 1
        ok = whole and not op and not stop
        n += 1; c += ok; bad += (not whole and not stop)
        d0 = ds[0]; st = {}
        for d in ds:
            for k, v in d['stats'].items(): st[k] = max(st.get(k, 0), v) if k == 'maxdep' else st.get(k, 0) + v
        g.write(json.dumps(dict(ok=ok, why=None if ok else ('; '.join(stop)[:300] or ('left open %d' % len(op) if whole else 'PIECES DO NOT COVER THE BOX, volume %s, prefix free %s' % (vol, pf))), parts=[cl[k] for k in sorted(cl)],
                                n=len(cl), stats=st, W=d0['W'], al=d0['al'], region=d0.get('region'), secs=round(sum(d['secs'] for d in ds), 1), places=d0['places'], cert_id=u, lift=lf, module=d0['module'], ns=d0['ns'], cert=d0['cert'],
                                claims=d0.get('claims'), chart=d0['chart'], unit=u, open=[op[k] for k in sorted(op)], covered=str(vol), prefix_free=pf)) + '\n')
print('lifts', n, 'closed', c, 'cover check failed without a stop', bad)
