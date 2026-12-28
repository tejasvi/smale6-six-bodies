import gzip, json, sys
ixf, pf, r0, n, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
FD = '@ROOT@/p21/more/e0w/'
want = [ln.rstrip('\n').split('\t')[:3] for ln in open(pf)][r0 - 1:r0 - 1 + n]
ix = {}
for ln in open(ixf):
    c = ln.rstrip('\n').split('\t')
    for lf in c[3]:
        ix[c[2], lf] = c
need = {}
for cid, lf, _ in want:
    c = ix[cid, lf]; need.setdefault(c[0], set()).add(int(c[1]))
rec = {}
for f, ls in need.items():
    for k, ln in enumerate(gzip.open(FD + f + '.jsonl.gz', 'rt')):
        if k in ls:
            rec[f, k] = json.loads(ln)
            if sum(1 for q in rec if q[0] == f) == len(ls):
                break
nm = lambda p: p['path'].replace(',', '_').replace('+', 'p').replace('-', 'm') or 'root'
with open(out, 'x') as g:
    for cid, lf, path in want:
        c = ix[cid, lf]; d = rec[c[0], int(c[1])]
        hit = [(i, p) for i, p in enumerate(d['parts']) if nm(p) == path]
        if len(hit) != 1 or d['cert_id'] != cid or lf not in d['lifts_open']:
            sys.exit('no single part %s %s %s' % (cid, lf, path))
        i, p = hit[0]; fa = p['fac']
        g.write(json.dumps(dict(id='%s#%s' % (cid, path), chart='factored_mix1', lean=[d['module'], d['module'].replace('MixTMCensus', 'MixTMCert', 1), d['cert']], claims=['tube'],
                                orders=fa['orders'], kit=fa['kit'], seed=fa['seed'], radii=fa['radii'], box=fa['box'], lifts=[lf], unit=cid, part=i, nparts=len(d['parts']))) + '\n')
