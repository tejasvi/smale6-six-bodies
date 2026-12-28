import json, sys
rows = [ln.rstrip('\n').split('\t') for ln in open(sys.argv[1])][int(sys.argv[2]) - 1:int(sys.argv[2]) - 1 + int(sys.argv[3])]
need = {r[0] for r in rows}; rec = {}
for ln in open(sys.argv[4]):
    i = ln.find('"id": "') + 7; c = ln[i:ln.index('"', i)]
    if c in need: rec[c] = json.loads(ln)
with open(sys.argv[5], 'x') as g:
    for cid, lf, mod, cert, pth in rows:
        d = rec[cid]; p = json.loads(pth)
        if d['lean'][0] != mod or d['lean'][2] != cert or lf not in d['lifts']: sys.exit('MISMATCH %s' % cid)
        g.write(json.dumps(dict(d, id='%s#%s' % (cid, ''.join('%d%s' % (int(a), '+' if h else '-') for a, h in p)), unit=cid, lifts=[lf], start=p)) + '\n')
