import collections, re, sys
src, tag, np_, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
L = open(src).read().split('\n')
h = next(i for i, l in enumerate(L) if l.strip() == 'noncomputable section')
e = next(i for i in range(h + 1, len(L)) if L[i].strip() == 'end')
ns = 'MMS.' + tag
head, body, foot = L[:h + 1], L[h + 1:e], L[e:]
assert ('namespace ' + ns) in head, 'namespace'
START = re.compile(r'^(?:@\[[^\]]*\] )?(?:noncomputable def|theorem|def|lemma|abbrev|instance) ([^\s:(\[{]+)')
D, cur, doc = [], None, []
indoc = False
for l in body:
    if indoc:
        doc.append(l)
        if '-/' in l: indoc = False
        continue
    if l.startswith('/-'):
        doc.append(l); indoc = '-/' not in l; cur = None; continue
    m = START.match(l)
    if m:
        cur = [m.group(1), doc + [l]]; doc = []; D.append(cur); continue
    if not l.strip():
        if doc: doc.append(l)
        continue
    if cur is None or not l.startswith(' '): raise SystemExit('SPLIT_BAD line not understood: ' + l[:120])
    cur[1].append(l)
if doc and any(x.strip() for x in doc): raise SystemExit('SPLIT_BAD comment at the end')
names = {d[0]: i for i, d in enumerate(D)}
if len(names) != len(D): raise SystemExit('SPLIT_BAD double name')
TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
use = [sorted({names[t] for x in d[1] for t in TOK.findall(re.sub(r'(?:MMU|MMX|MmGroup1|MmGlue1|MmMid2|MmGrp|MmDisc1|MmDisc2)\.[^\s()⟨⟩,\[\]]*', ' ', x)) if t in names and names[t] != i}) for i, d in enumerate(D)]
for i, u in enumerate(use):
    if any(j > i for j in u): raise SystemExit('SPLIT_BAD %s uses a later name' % D[i][0])

st = {int(m.group(1)): i for i, d in enumerate(D) for m in [re.match(r'S(\d+)$', d[0])] if m}
par = {}
for k, i in st.items():
    p = [int(re.match(r'S(\d+)$', D[j][0]).group(1)) for a in [i] + [x for x in use[i] if re.match(r'S\d+a$', D[x][0])] for j in use[a] if re.match(r'S(\d+)$', D[j][0])]
    p = sorted(set(p) - {k});
    if len(p) > 1: raise SystemExit('SPLIT_BAD state %d with parents %s' % (k, p))
    par[k] = p[0] if p else None
def size(k):
    i = names.get('K%d' % k, names.get('K%s' % par[k]))
    return D[i][1][-1].count(',') + 1 if i is not None else 1
cost = {k: 1. + .5 * size(k) for k in st}
tot = sum(cost.values()); tgt = tot / np_
acc = dict(cost); cut = {}
for k in sorted(st, reverse=True):
    if par[k] is not None and acc[k] >= tgt: cut[k] = True
    elif par[k] is not None: acc[par[k]] += acc[k]
order = sorted(cut); mod = {None: 0}; mp = [None]
mof = {}
for k in sorted(st):
    if k in cut: mp.append(None); mof[k] = len(mp) - 1
    else: mof[k] = mof[par[k]] if par[k] is not None else 0
for k in cut: mp[mof[k]] = mof[par[k]]
def up(m):
    r = [m]
    while mp[r[-1]] is not None: r.append(mp[r[-1]])
    return r
def lca(a, b):
    A = up(a); B = set(up(b)); return next(x for x in A if x in B)
fix = {}
for i, d in enumerate(D):
    m = re.match(r'(?:S|c|K|A|U|closed)(\d+)a?$', d[0])
    if m and int(m.group(1)) in mof: fix[i] = mof[int(m.group(1))]
where = [None] * len(D); users = collections.defaultdict(list)
for i in range(len(D) - 1, -1, -1):
    if i in fix: where[i] = fix[i]
    else:
        w = None
        for j in users[i]: w = where[j] if w is None else lca(w, where[j])
        where[i] = 0 if w is None else w
    for j in use[i]: users[j].append(i)
for i in range(len(D)):
    for j in use[i]:
        if where[j] not in up(where[i]): raise SystemExit('SPLIT_BAD %s in module %d is not above %s in module %d' % (D[j][0], where[j], D[i][0], where[i]))
imp = [l for l in head if l.startswith('import ')]; rest = [l for l in head if not l.startswith('import ')]
rest = [re.sub(r'^namespace .*', 'namespace %s.y' % ns, l) for l in rest]
cnt = collections.Counter(mof.values()); cs = collections.Counter()
for k in st: cs[mof[k]] += cost[k]
with open('%s/ytree_%s.txt' % (out, tag), 'w') as f:
    for m in range(len(mp)):
        nm = 'MMU_%s_Y%d' % (tag, m)
        T = imp + (['import MMU_%s_Y%d' % (tag, mp[m])] if mp[m] is not None else []) + rest + ['']
        for i, d in enumerate(D):
            if where[i] == m: T += d[1] + ['']
        T += ['end', '', 'end %s.y' % ns, '']
        open('%s/%s.lean' % (out, nm), 'w').write('\n'.join(T))
        f.write('%s %s %d %.0f\n' % (nm, 'MMU_%s_Y%d' % (tag, mp[m]) if mp[m] is not None else '-', cnt[m], cs[m]))
M = imp + ['import MMU_%s_Y%d' % (tag, m) for m in range(len(mp))] + [l for l in head if not l.startswith('import ')] + ['open y', '']
nl = 0
for i, d in enumerate(D):
    if re.match(r'U\d+$', d[0]): M += d[1] + ['']
    if re.match(r'closed\d+$', d[0]):
        t = '\n'.join(d[1]); a = t.index('theorem '); s = t[a:]
        dep = 0; c = None; q = None
        for x, ch in enumerate(s):
            if ch in '([{⟨': dep += 1
            elif ch in ')]}⟩': dep -= 1
            elif dep == 0 and c is None and s[x:x + 3] == ' : ': c = x
            elif dep == 0 and c is not None and s[x:x + 4] == ' := ': q = x; break
        if q is None: raise SystemExit('SPLIT_BAD statement of ' + d[0])
        b = ' '.join(v for g in re.findall(r'\(([^():]+) :', s[:c]) for v in g.split())
        M += (t[:a] + s[:q] + ' := y.%s%s' % (d[0], ' ' + b if b else '')).split('\n') + ['']; nl += 1
open('%s/MMS_%s.split.lean' % (out, tag), 'w').write('\n'.join(M + foot))
dep = max(len(up(m)) for m in range(len(mp)))
print('SPLIT_OK %s: %d declarations, %d states, %d leaves, %d modules, depth %d, largest piece %.0f of %.0f' % (tag, len(D), len(st), nl, len(mp), dep, max(cs.values()), tot))
