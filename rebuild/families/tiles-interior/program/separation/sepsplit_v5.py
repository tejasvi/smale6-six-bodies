import collections, os, re, sys
src, tag, np_, out = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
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
def nl_(n):
    m = re.match(r'TS(\w+)$', n); i = names.get('MV' + m.group(1)) if m else None
    return max(1, sum(x.count('[⟨') for x in D[i][1])) if i is not None else 10
def lst(k):
    i = names.get('K%d' % k)
    return re.findall(r'TS\w+', D[i][1][-1]) if i is not None else []
cost = {}
for k in st:
    K = lst(k); P = lst(par[k]) if par[k] is not None else []
    if K:
        nw = [x for x in K if x not in P]; a_ = sum(nl_(x) for x in nw); b_ = sum(nl_(x) for x in K if x in P)
        cost[k] = .15 + .0005 * a_ * (a_ + b_)
    else: cost[k] = .08 + .0003 * sum(nl_(x) for x in P)
kid = collections.defaultdict(list)
for k in sorted(st): kid[par[k]].append(k)
W = {}
for k in sorted(st, reverse=True): W[k] = cost[k] + sum(W[c] for c in kid[k])
bk = [i for i, d in enumerate(D) if not (re.match(r'(?:S|c|K|A|U|closed)(\d+)a?$', d[0]) and int(re.match(r'\D+(\d+)', d[0]).group(1)) in st)]
bset = set(bk); comp = {i: i for i in bk}
def root(i):
    while comp[i] != i: comp[i] = comp[comp[i]]; i = comp[i]
    return i
for i in bk:
    for j in use[i]:
        if j in bset: comp[root(i)] = root(j)
        else: raise SystemExit('SPLIT_BAD block %s uses state name %s' % (D[i][0], D[j][0]))
bcost = collections.Counter()
for i in bk:
    if re.match(r'TS\w+_ok$', D[i][0]): bcost[root(i)] += .05 + .01 * nl_(D[i][0][:-3])
    else: bcost[root(i)] += .005
tot = sum(cost.values()) + sum(bcost.values())
if np_[0] == 'a' and 1.7 * tot < 300: raise SystemExit('SPLIT_NO small, about %.0f s' % (1.7 * tot))
if np_[0] == 'a': np_ = max(2, min(5 * int(np_[1:]), int(1.7 * tot / 120)))
np_ = int(np_); tgt = tot / np_
for r_ in bcost: bcost[r_] *= 3.2
heavy = {k for k in st if W[k] >= tgt}
mof = {}; nm = 0; cs = collections.Counter()
acc = {}
for k in sorted(heavy, reverse=True): acc[k] = cost[k] + sum(acc[c] for c in kid[k] if c in heavy and acc[c] < tgt)
for k in sorted(heavy):
    if par[k] is None or par[k] not in heavy or acc[k] >= tgt: mof[k] = nm; nm += 1
    else: mof[k] = mof[par[k]]
    cs[mof[k]] += cost[k]
def fill(k, m):
    S = [k]
    while S: x = S.pop(); mof[x] = m; cs[m] += cost[x]; S += kid[x]
cur = None
for r in [None] + sorted(heavy):
    for c in kid[r]:
        if c in heavy: continue
        if cur is None or cs[cur] + W[c] > 1.15 * tgt: cur = nm; nm += 1
        fill(c, cur)
where = [None] * len(D); users = collections.defaultdict(set)
for i, d in enumerate(D):
    if i not in bset: where[i] = mof[int(re.match(r'\D+(\d+)', d[0]).group(1))]
for i in range(len(D)):
    for j in use[i]:
        if j in bset and i not in bset: users[root(j)].add(where[i])
NODE = re.compile(r'MMU\.(\w+?)\.n(\d+)\b')
hi = [l.split()[1] for l in head if l.startswith('import ')]; tm = [x for x in hi if re.match(r'MMU_\w+_T\d+$', x)]; own = {}; few = os.environ.get('SEPIMP', '') != 'all' and bool(tm)
for n_, x in enumerate(tm):
    if not few: break
    try: t_ = open('%s/%s.lean' % (out, x)).read()
    except OSError: few = False; break
    for y_ in re.findall(r'^namespace MMU\.(\w+)\.n(\d+)$', t_, re.M): own.setdefault(y_, n_)
tmu = [sorted({own.get(y_, -1) for x in d[1] for y_ in NODE.findall(x)}) for d in D] if few else None
if few and any(u and u[0] < 0 for u in tmu): few = False
cur = None; bags = 0; memb = collections.defaultdict(list)
for i in bk: memb[root(i)].append(i)
btm = {r: sorted({x for i in memb[r] for x in tmu[i]}) for r in memb} if few else {}; bt = set(); BT = int(os.environ.get('SEPBT', max(4, len(tm) // 12)))
for r in sorted(memb, key=(lambda r: (len(users[r]) != 1, btm[r][:1], r)) if few else None):
    if len(users[r]) == 1: w = next(iter(users[r]))
    else:
        if cur is None or cs[cur] + bcost[r] > tgt / 2 or (few and bt and len(bt | set(btm[r])) > BT): cur = nm; nm += 1; bags += 1; bt = set()
        w = cur
        if few: bt |= set(btm[r])
    cs[w] += bcost[r]
    for i in memb[r]: where[i] = w
need = collections.defaultdict(set)
for i in range(len(D)):
    for j in use[i]:
        if where[j] != where[i]: need[where[i]].add(where[j])
lev = {}
def level(m, stack=()):
    if m in stack: raise SystemExit('SPLIT_BAD circle of modules')
    if m not in lev: lev[m] = 1 + max([level(x, stack + (m,)) for x in need[m]] or [0])
    return lev[m]
for m in range(nm): level(m)
path = {}
def longest(m):
    if m not in path: path[m] = cs[m] + 8 + max([longest(x) for x in need[m]] or [0])
    return path[m]
mp = list(range(nm))
imp = [l for l in head if l.startswith('import ')]; rest = [l for l in head if not l.startswith('import ')]
rest = [re.sub(r'^namespace .*', 'namespace %s.y' % ns, l) for l in rest]
cnt = collections.Counter(mof.values())
def closing(d):
    t = '\n'.join(d[1]); a = t.index('theorem '); s = t[a:]
    dep = 0; c = None; q = None
    for x, ch in enumerate(s):
        if ch in '([{⟨': dep += 1
        elif ch in ')]}⟩': dep -= 1
        elif dep == 0 and c is None and s[x:x + 3] == ' : ': c = x
        elif dep == 0 and c is not None and s[x:x + 4] == ' := ': q = x; break
    if q is None: raise SystemExit('SPLIT_BAD statement of ' + d[0])
    b = ' '.join(v for g in re.findall(r'\(([^():]+) :', s[:c]) for v in g.split())
    return t[:a], s[:q], b
leaves = [i for i, d in enumerate(D) if re.match(r'closed\d+$', d[0])]; CH = int(os.environ.get('SEPCH', 4000)); LIM = int(os.environ.get('SEPLIM', 6000)); big = len(leaves) > LIM; chunks = []
if big:
    q_ = sorted(leaves, key=lambda i: (where[i], i)); k_ = -(-len(q_) // CH); chunks = [q_[len(q_) * j // k_:len(q_) * (j + 1) // k_] for j in range(k_)]
tms, nti = set(tm), []
inmod = collections.defaultdict(list)
for i in range(len(D)): inmod[where[i]].append(i)
with open('%s/ytree_%s.txt' % (out, tag), 'w') as f:
    for m in range(len(mp)):
        mn = 'MMU_%s_Y%d' % (tag, m)
        imp_ = imp
        if few:
            w_ = {tm[x] for i in inmod[m] for x in tmu[i]}; imp_ = [l for l in imp if l.split()[1] not in tms or l.split()[1] in w_]; nti.append(len(w_))
        T = imp_ + ['import MMU_%s_Y%d' % (tag, x) for x in sorted(need[m])] + rest + ['']
        for i in inmod[m]: T += D[i][1] + ['']
        T += ['end', '', 'end %s.y' % ns, '']
        open('%s/%s.lean' % (out, mn), 'w').write('\n'.join(T))
        f.write('%s %s %d %.1f\n' % (mn, ','.join('MMU_%s_Y%d' % (tag, x) for x in sorted(need[m])) or '-', cnt[m], cs[m]))
    for j, c_ in enumerate(chunks):
        mn = 'MMU_%s_Y%d' % (tag, len(mp) + j); nd = ['MMU_%s_Y%d' % (tag, x) for x in sorted({where[i] for i in c_})]
        T = [l for l in imp if not few or l.split()[1] not in tms] + ['import ' + x for x in nd] + [l for l in head if not l.startswith('import ')] + ['open y', '']; nu = 0
        for i in sorted(x for y_ in c_ for x in (y_, names['U' + D[y_][0][6:]])):
            if D[i][0][0] == 'U': T += D[i][1] + ['']; nu += 1
            else: g_, s_, b_ = closing(D[i]); T += (g_ + s_ + ' := y.%s%s' % (D[i][0], ' ' + b_ if b_ else '')).split('\n') + ['']
        if nu != len(c_): raise SystemExit('SPLIT_BAD definitions in a closing piece')
        T += ['end', '', 'end ' + ns, '']
        open('%s/%s.lean' % (out, mn), 'w').write('\n'.join(T))
        f.write('%s %s %d %.1f\n' % (mn, ','.join(nd), len(c_), 5 + .012 * len(c_)))
nl = 0
if big:
    if {D[i][0][1:] for i in range(len(D)) if re.match(r'U\d+$', D[i][0])} != {D[i][0][6:] for i in leaves}: raise SystemExit('SPLIT_BAD definitions U and theorems closed do not fit')
    M = imp + ['import MMU_%s_Y%d' % (tag, len(mp) + j) for j in range(len(chunks))] + [l for l in head if not l.startswith('import ')] + ['', '/- INDEX. The %d theorems of this part are stated and proved in the modules MMU_%s_Y%d to Y%d (namespace %s, same names and statements as in the one-module form):' % (len(leaves), tag, len(mp), len(mp) + len(chunks) - 1, ns)]
    for i in leaves:
        x_ = ' '.join(closing(D[i])[1].split())
        if '-/' in x_ or '/-' in x_ or not x_.startswith('theorem closed'): raise SystemExit('SPLIT_BAD statement in the index')
        M.append(x_); nl += 1
    M += ['-/', '']
else:
    M = imp + ['import MMU_%s_Y%d' % (tag, m) for m in range(len(mp))] + [l for l in head if not l.startswith('import ')] + ['open y', '']
    for i, d in enumerate(D):
        if re.match(r'U\d+$', d[0]): M += d[1] + ['']
        if re.match(r'closed\d+$', d[0]): g_, s_, b_ = closing(d); M += (g_ + s_ + ' := y.%s%s' % (d[0], ' ' + b_ if b_ else '')).split('\n') + ['']; nl += 1
open('%s/MMS_%s.split.lean' % (out, tag), 'w').write('\n'.join(M + foot))
dep = max(lev.values())
if few: print('SPLIT_IMPORTS %s: %d tile modules, a piece imports %.1f of them itself on average, at most %d' % (tag, len(tm), sum(nti) / max(1, len(nti)), max(nti or [0])))
print('SPLIT_OK %s: %d declarations, %d states (%d in the trunk), %d leaves, %d modules (%d of blocks), depth %d, largest piece %.0f of %.0f s, longest way %.0f s' % (tag, len(D), len(st), len(heavy), nl, len(mp) + len(chunks), bags, dep, max(cs.values()), tot, max(longest(m) for m in range(len(mp)))) + (', closing module in %d pieces' % len(chunks) if big else ''))
