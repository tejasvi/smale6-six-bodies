import json, sys
ls, r0, n, rf, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
rows = [ln.rstrip('\n').split('\t') for ln in open(ls)][r0 - 1:r0 - 1 + n]
need, rec = {r[0] for r in rows}, {}
for ln in open(rf):
    i = ln.find('"id": "') + 7; k = ln[i:ln.index('"', i)]
    if k in need: rec[k] = json.loads(ln)
with open(out, 'x') as g:
    for r in rows:
        d = rec[r[0]]
        if d['lean'][0] != r[4] or d['lean'][2] != r[5] or r[1] not in d['lifts']: sys.exit('MISMATCH %s' % r)
        for i in range(4):
            st = [[0, bool(i & 2)], [1, bool(i & 1)]]
            g.write(json.dumps(dict(d, id='%s#%s' % (r[0], '_'.join('%d%s' % (a, 'p' if h else 'm') for a, h in st)), unit=r[0], lifts=[r[1]], start=st, part=i, nparts=4)) + '\n')
