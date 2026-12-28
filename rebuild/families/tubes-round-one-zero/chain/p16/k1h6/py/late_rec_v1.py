import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import k1_tree_v9p as P
L = P.L; k, n = [int(x) for x in (sys.argv[4] if len(sys.argv) > 4 else '0/1').split('/')]
rows = [ln.rstrip('\n').split('\t') for i, ln in enumerate(open(sys.argv[1])) if i % n == k]
need = {r[0] for r in rows}; rec = {}
for ln in open(sys.argv[2]):
    i = ln.find('"id": "') + 7; c = ln[i:ln.index('"', i)]
    if c in need: rec[c] = json.loads(ln)
par = {}; m = 0
with open(sys.argv[3], 'x') as g:
    for cid, lf, mod, cert, pth in rows:
        if cid not in rec: print('NORECORD', cid); continue
        if cid not in par:
            R = dict(rec[cid], cls='mix1'); R['centre'] = L.centre(R); par[cid] = (R, L.TV.Parent(R))
        R, pr = par[cid]; p = [(int(a), bool(h)) for a, h in json.loads(pth)]; nm = ''.join('%d%s' % (a, '+' if h else '-') for a, h in p)
        nd = pr.node(p); r = nd.get('record')
        if r is not None and not nd.get('contB'): r = None
        elif r is None and nd.get('parB'):
            try: r = P.relax(pr, p)
            except Exception: r = None
        if r is None: print('NOFRESH', cid, lf, nm); continue
        g.write(json.dumps(dict(id='%s#%s' % (cid, nm), lift=lf, chart='factored_mix1', cls='mix1', orders=R['orders'], kit=R['kit'], box=r['box'], seed=r['seed'], radii=r['radii'])) + '\n'); m += 1
print('records', m, 'of', len(rows))
