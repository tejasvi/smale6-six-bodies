import collections, gzip, json, sys
import law_check_v4 as C
R = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]; by = collections.defaultdict(dict)
for r in R: by[r[0]][(r[1], r[2])] = r
n = 0
with gzip.open(sys.argv[2], 'wt') as w:
    for f in by:
        for l in (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)):
            d = json.loads(l); k = (d['cert_id'], d['lift'])
            if k not in by[f]: continue
            nz, bad = C.lift(d); B = {i for i, _, _ in bad}; assert len(bad) == int(by[f][k][4]) and B
            weak = lambda i, p: i in B or p['kind'] in ('pairO', 'half') or 1 in p.get('own', []) or 1 in p.get('half', [])
            o = [dict(path=p['path'], rec=None, lab='time', was='law' if i in B else p['kind']) for i, p in enumerate(d['parts']) if weak(i, p)]; P = [p for i, p in enumerate(d['parts']) if not weak(i, p)]
            q = {x: d[x] for x in ('cert_id', 'lift', 'module', 'ns', 'cert', 'claims', 'chart', 'W')}; z = dict(q, parts=P, open=o, covered='1', prefix_free=True, result='refused leaves', secs=d['secs']); assert not C.lift(z)[1] and len(P) + len(o) == len(d['parts'])
            w.write(json.dumps(z) + '\n'); n += 1; print(k[0], k[1], 'kept', len(P), 'open', len(o))
print('lines', n, 'of', len(R))
