pass
import os, re, sys
d, cell, nrec = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 200; src = d + '/src'; pk = src + '/PKU5'; whole = '%s/leafsrc/C%sRec_whole.lean' % (src, cell); one = '%s/C%sRec.lean' % (pk, cell)
if not os.path.exists(whole): os.replace(one, whole)
L = open(whole).read().split('\n'); i = 0
while not L[i].startswith('section'): i += 1
head = L[:i]; imp = [l for l in head if l.startswith('import ')]; rest = [l for l in head if not l.startswith('import ')]; blocks, prints, cur = [], [], None
for l in L[i:]:
    if l == 'section': cur = [l]; continue
    if l.startswith('#print axioms'): prints.append(l); continue
    if cur is None:
        assert not l.strip(), l[:120]; continue
    cur.append(l)
    if l == 'end': blocks.append(cur); cur = None
assert cur is None
pmap = dict(l.rstrip('\n').split('\t') for l in open('%s/C%s_PACKMAP.tsv' % (src, cell))); facts, recs, order = {}, {}, []
for b in blocks:
    ns = next(l for l in b if l.startswith('namespace ')).split()[1]
    if ns.startswith('PKU5.'): lf = ns[:-1]; assert ns.endswith('F') and lf in pmap, ns; facts[lf] = b; order.append(lf)
    else: lf = 'PKU5.' + ns.split('.')[-2]; assert lf in pmap, ns; recs.setdefault(lf, []).append(b)
assert set(recs) <= set(facts); parts, n = [[]], 0
for lf in order:
    k = len(recs.get(lf, []))
    if parts[-1] and n + k > nrec: parts.append([]); n = 0
    parts[-1].append(lf); n += k
names, where = [], {}
for j, p in enumerate(parts, 1):
    nm = 'C%sRec%s' % (cell, '' if j == 1 else j); names.append('PKU5.' + nm); S = set(p); packs = []
    for lf in p:
        if pmap[lf] not in packs: packs.append(pmap[lf])
        where[lf[5:]] = 'PKU5.' + nm
    im = [l for l in imp if not re.fullmatch(r'import PKU5\.C%sP\d+' % cell, l)] + ['import ' + q for q in packs]; T = im + rest + ['/-! part %d of %d of the collecting module of cell %s (py/c5p5_recsplit_v1.py) -/' % (j, len(parts), cell), '']
    for lf in p: T += facts[lf] + ['']
    for lf in p:
        for b in recs.get(lf, []): T += b + ['']
    for l in prints:
        q = l.split()[2]; lf = q[:-len('F.dep_facts')] if q.startswith('PKU5.') else 'PKU5.' + q.split('.')[-3]
        if lf in S: T.append(l)
    open('%s/%s.lean' % (pk, nm), 'w').write('\n'.join(T) + '\n')
R = [l.rstrip('\n').split('\t') for l in open('%s/C%s_ROWS.tsv' % (src, cell))]; h = R[0]; a, b = h.index('module'), h.index('facts_module'); t = h.index('tag')
for r in R[1:]: r[a] = r[b] = where[r[t]]
open('%s/C%s_ROWS.tsv' % (src, cell), 'w').write('\n'.join('\t'.join(r) for r in R) + '\n'); open('%s/C%s_RMODS.txt' % (src, cell), 'w').write('\n'.join(names) + '\n'); print('SPLIT cell %s: %d leaves, %d records -> %d parts' % (cell, len(order), sum(len(v) for v in recs.values()), len(parts)))
